"""Exact small checks for split.tex. Python 3.10+ with no third-party packages."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def add(*pairs):
    return tuple(sum(parts) for parts in zip(*pairs))


def certify(points, tours, halves, split, norm2, radicand, price):
    """All weights are doubled, represented as a + b sqrt(radicand)."""
    sites = set(points)
    cuts = [frozenset(c) for c, _ in halves]
    assert len(cuts) == len(set(cuts))
    assert all(set(t) & split and set(t) - split for t in tours)
    assert not set.intersection(*map(set, tours))
    for a, b in combinations(cuts + [split], 2):
        assert not (a & b and a - b and b - a and sites - (a | b))
    for c, (a, b) in halves:
        assert 0 < len(c) < len(sites) and b >= 0
        assert a > 0 or b * b * radicand > a * a

    def load(u, v):
        return add(*(weight for c, weight in halves if (u in c) != (v in c)))

    def slack(u, v):
        a, b = load(u, v)
        # Squared length minus squared load, times four.
        return 4 * norm2(u, v) - a * a - b * b * radicand, -2 * a * b

    def nonneg(a, b):
        if b < 0:
            return a >= 0 and a * a >= radicand * b * b
        return a >= 0 or a * a <= radicand * b * b

    assert all(nonneg(*slack(u, v)) for u, v in combinations(sites, 2))
    for t in tours:
        assert len(t) == len(set(t))
        edges = list(zip(t, t[1:] + t[:1]))
        assert all(slack(u, v) == (0, 0) for u, v in edges)
        # Every tour crosses every cut separating its vertices at least twice.
        for c, _ in halves:
            assert sum((u in c) != (v in c) for u, v in edges) == 2 * int(
                bool(set(t) & c and set(t) - c)
            )
        assert add(*(w for c, w in halves if set(t) & c and set(t) - c)) == price
        assert add(*(load(u, v) for u, v in edges)) == add(price, price)
    n = len(points)
    print(
        f"{n} sites, {n * (n - 1) // 2} edge constraints, {len(cuts)} dual cuts, {len(tours)} matching cycles"
    )


def triangles():
    # Coordinates in a unit basis at 60 degrees.
    grid = {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)}
    centers = {(F(1, 3) + a, F(1, 3) + b) for a, b in ((0, 0), (1, 0), (0, 1))}
    tours = [
        [(x, y), (x + 1, y + 0), (x + F(1, 3), y + F(1, 3)), (x, y + 1)]
        for x, y in ((0, 0), (1, 0), (0, 1))
    ]
    weights = [({u}, (1, 0)) for u in grid] + [({u}, (-1, F(2, 3))) for u in centers]

    def norm2(u, v):
        a, b = (x - y for x, y in zip(u, v))
        return a * a + a * b + b * b

    assert all(len(set(t) & set(s)) == 1 for t, s in combinations(tours, 2))
    certify(grid | centers, tours, weights, grid, norm2, 3, (2, F(2, 3)))


def strips(m, h, w):
    start = [j * (1 + w) for j in range(m)]
    grid = {(x + a, y) for x in start for y in range(h + 1) for a in range(2)}
    centers = {(x + F(1, 2), y + F(1, 2)) for x in start for y in range(h)}
    sites = grid | centers
    tours = []
    for y in range(h):
        for mask in range(1 << m):
            paths = [[], []]
            for j, x in enumerate(start):
                for i, path in enumerate(paths):
                    path.append((x, y + i))
                    if (mask >> j) & 1 == i:
                        path.append((x + F(1, 2), y + F(1, 2)))
                    path.append((x + 1, y + i))
            tours.append(paths[0] + paths[1][::-1])
    weights = [({u}, (1, 0)) for u in grid] + [({u}, (-1, 1)) for u in centers]
    prefixes = [{u for u in sites if u[0] < x} for x in start[1:]]
    weights += [(a, (2 * (w - 1), 0)) for a in prefixes]

    def norm2(u, v):
        return sum((a - b) ** 2 for a, b in zip(u, v))

    certify(
        sites, tours, weights, prefixes[0], norm2, 2, (3 * m + 2 * (m - 1) * (w - 1), m)
    )


def splits():
    # Three intersecting supports on six vertices. Check all 31 unoriented splits.
    def valid(n, labels):
        return [a for a in range(2, 1 << n, 2) if all(a & s and s & ~a for s in labels)]

    labels = [0b001011, 0b010110, 0b100101]
    assert 0b111000 in valid(6, labels)
    assert not valid(3, [3, 5, 6])
    print(
        f"Six-site example has {len(valid(6, labels))} common splits. The triangle of pairs has none."
    )


def restrictions():
    # U sees x,y ; y,z ; x,z. V sees x ; y ; z. Each label occurs three times.
    p = [F(1, 2), F(2, 3), F(3, 4)]
    words = [[0] * 9, [1] * 9, [0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, 1, 1, 0, 1, 0, 0]]
    errors = [F(1), F(1, 2), F(-1, 2), F(1, 2)]
    coords = [0, 1, 1, 2, 0, 2, 0, 1, 2]
    b = 1
    avg = damage = mass = F(0)
    for mask in range(64):
        prob = F(1)
        for i in range(6):
            prob *= p[i // 2] if (mask >> i) & 1 else 1 - p[i // 2]
        mass += prob
        avg += prob * (
            (mask & 3).bit_count()
            * ((mask >> 2) & 3).bit_count()
            * ((mask >> 4) & 3).bit_count()
        )
        for word, e in zip(words, errors):
            used = {2 * i + x for i, x in zip(coords, word)}
            if all((mask >> j) & 1 for j in used) and (len(used) > 3 or abs(e) >= 1):
                damage += prob
    assert mass == 1 and avg == 8 * p[0] * p[1] * p[2]
    bound = avg * sum(e * e for e in errors) / 8 * max(1, 4**b * max(p))
    assert damage <= bound < avg
    print(
        f"64 unequal-probability restrictions, mean size {avg}, mean damaged count {damage} <= {bound}"
    )


def independent(vectors):
    basis = {}
    for idx, x in enumerate(vectors):
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                yield idx
                break
            x ^= basis[i]


def quotient(r):
    # Images of the four basis vectors modulo the line generated by r, in three coordinates.
    pivot = r.bit_length() - 1
    out = []
    for j in range(4):
        v = (1 << j) ^ (r if j == pivot else 0)
        out.append((v & ((1 << pivot) - 1)) | ((v >> (pivot + 1)) << pivot))
    return out


def nested():
    # U sites (x,y),(y,z),(x,z). Quotient first two, then their union.
    # Compute the loss on the union. The last site can only restore independence.
    checks = 0
    minimum = 8
    for a, b in product(range(1, 16), repeat=2):
        A, B = quotient(a), quotient(b)
        cols = [
            sum(B[2 * y + z] << (3 * i) for i in range(3) if (A[2 * x + y] >> i) & 1)
            for x, y, z in product(range(2), repeat=3)
        ]
        before = len(list(independent(cols)))
        assert before >= 8 - 2 - 2
        for r in range(1, 512):
            pivot = r & -r
            after = len(list(independent(v ^ r if v & pivot else v for v in cols)))
            assert after >= before - 1 and after >= 8 - 2 - 2 - 1
            minimum = min(minimum, after)
            checks += 1
    print(
        f"Nested binary quotient triples {checks}, minimum surviving rank {minimum} (bound 3)"
    )


def rank(M):
    A = [[F(x) for x in row] for row in M]
    i = 0
    for j in range(len(A[0]) if A else 0):
        pivot = next((k for k in range(i, len(A)) if A[k][j]), None)
        if pivot is None:
            continue
        A[i], A[pivot] = A[pivot], A[i]
        for k in range(i + 1, len(A)):
            c = A[k][j] / A[i][j]
            if c:
                A[k] = [x - c * y for x, y in zip(A[k], A[i])]
        i += 1
    return i


def completion(rng, n, drop):
    rows = [rng.randrange(1 << n) for _ in range(n - drop)] + [1 << i for i in range(n)]
    basis = list(independent(rows))
    keep = sum(i < n - drop for i in basis)
    assert len(basis) == n
    return [[(rows[i] >> j) & 1 for j in range(n)] for i in basis], keep


def minor():
    rng = Random(271828)
    n = 8
    tight = 0
    for trial in range(256):
        X, k = completion(rng, n, trial % 4)
        Y, kept_y = completion(rng, n, (trial // 4) % 4)
        u = [F(rng.choice([1, 2, 3, 5, 7]), 4) for _ in range(n)]
        A = [
            [
                sum(a * b * c for a, b, c in zip(x, y, u))
                - 2 * rng.randrange(-10000, 10001)
                for y in Y
            ]
            for x in X
        ]
        assert rank(A) == n
        errors = trial % 3
        for _ in range(errors):
            r, s = ([rng.randrange(-2, 3) for _ in range(n)] for _ in range(2))
            A = [
                [val + F(r[i] * s[j], 4) for j, val in enumerate(row)]
                for i, row in enumerate(A)
            ]
        lower = k + kept_y - n - errors
        actual = rank([row[:kept_y] for row in A[:k]])
        assert actual >= lower
        tight += actual == lower
    # Negative control. A diagonal coefficient equal to 2 can be canceled by G=2.
    assert rank([[2 - 2, 0], [0, 1]]) == 1
    print(
        f"256 dyadic minor checks with dense even perturbations, {tight} tight. Boundary control loses rank."
    )


def sharp():
    # Four sites with registers xy,yz | xz,xy. No site knows xyz.
    # U's first site and V's first site each take two words, the split takes three.
    words = [
        (2 * x + y, 2 * y + z, 2 * x + z, 2 * x + y)
        for x, y, z in product(range(2), repeat=3)
    ]
    miss = (1, 2, 0, 1)
    assert miss in words
    rows = list(product(range(4), repeat=4))

    def G(w):
        a, b, c, d = w
        return 2**13 * (b - 2 * c + d + 1) if a == 0 else 0

    def E(w):
        return int(w == miss)

    def terms(w):
        a, b, c, d = w
        t = int(w in words) - E(w)
        return (t * int(a == 0) - G(w), t * int(c == 3), t * int(a != 0 and c != 3))

    assert all(sum(terms(w)) + E(w) + G(w) == int(w in words) for w in rows)
    ranks = []
    for i, left in enumerate(((0,), (2,), (0, 1))):
        right = tuple(j for j in range(4) if j not in left)
        M = [[0] * (4 ** len(right)) for _ in range(4 ** len(left))]
        for w in rows:

            def index(js):
                return sum(w[j] * 4**a for a, j in enumerate(js))

            M[index(left)][index(right)] = terms(w)[i]
        ranks.append(rank(M))
    assert ranks == [1, 1, 3]
    rho = sum(F(r, d) for r, d in zip(ranks, (4, 4, 8)))
    assert rho == 1 - F(sum(E(w) ** 2 for w in rows), 8) == F(7, 8)
    print(
        f"Sharp four-site decomposition with G divisible by 8192, ranks {ranks}, rho = {rho}"
    )


def block_tour(sites):
    # Splice unit cycles along a spanning tree of adjacent 2-by-2 blocks.
    cells = {(x // 2, y // 2) for x, y in sites}
    assert len(sites) == 4 * len(cells)
    edges = set()
    for a, b in cells:
        cycle = [(2 * a + i, 2 * b + j) for i, j in [(0, 0), (1, 0), (1, 1), (0, 1)]]
        edges.update(frozenset(e) for e in zip(cycle, cycle[1:] + cycle[:1]))
    start = min(cells)
    seen = {start}
    queue = [start]
    for a, b in queue:
        for dx, dy in [(0, 1), (1, 0), (0, -1), (-1, 0)]:
            other = (a + dx, b + dy)
            if other not in cells or other in seen:
                continue
            seen.add(other)
            queue.append(other)
            near = [
                (2 * a + int(dx > 0) + j * abs(dy), 2 * b + int(dy > 0) + j * abs(dx))
                for j in range(2)
            ]
            far = [(i + dx, j + dy) for i, j in near]
            edges.remove(frozenset(near))
            edges.remove(frozenset(far))
            edges.update(frozenset(e) for e in zip(near, far))
    assert seen == cells
    adj = {v: set() for v in sites}
    for u, v in edges:
        assert sum((a - b) ** 2 for a, b in zip(u, v)) == 1
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(N) == 2 for N in adj.values())
    tour = [min(sites)]
    prev = None
    while True:
        u = tour[-1]
        v = min(adj[u] - {prev})
        if v == tour[0]:
            break
        prev = u
        tour.append(v)
    assert len(tour) == len(sites) and set(tour) == sites
    return tour


def hull_length(sites, m):
    def side(points):
        chain = []
        for x, y in points:
            while len(chain) > 1:
                a, b = chain[-2]
                c, d = chain[-1]
                if (c - a) * (y - b) > (d - b) * (x - a):
                    break
                chain.pop()
            chain.append((x, y))
        return chain[:-1]

    p = sorted(sites)
    hull = side(p) + side(reversed(p))
    rational = radical = 0
    for u, v in zip(hull, hull[1:] + hull[:1]):
        a, b = [abs(x - y) for x, y in zip(u, v)]
        if a * b:
            assert a * a + b * b == 5 * m * m
            radical += m
        else:
            rational += a + b
    return rational, radical


def blocks(m):
    from math import sqrt

    assert m % 2 == 0 and m >= 2
    A = set(product(range(m), range(2 * m)))
    B = set(product(range(m, 2 * m), range(2 * m)))
    C = set(product(range(2 * m), range(2 * m, 3 * m)))
    labels = [A | B, A | C, B | C]
    assert not set.intersection(*labels)
    assert all(len(u & v) == 2 * m * m for u, v in combinations(labels, 2))
    assert all({(x + y) % 2 for x, y in support} == {0, 1} for support in labels)
    assert all(len(block_tour(support)) == 4 * m * m for support in labels)
    # All distinct sites have integer coordinates, so singleton weights 1/2 are feasible.
    assert add(*(hull_length(s, m) for s in labels)) == (22 * m - 12, 2 * m)
    print(
        f"m={m}, {6 * m * m} sites, three unit-edge tours of {4 * m * m} sites each. "
        f"Cost {6 * m * m}, hull {(11 + sqrt(5)) * m - 6:.6f} per triple."
    )


if __name__ == "__main__":
    triangles()
    strips(3, 3, F(2))
    strips(4, 5, F(3, 2))
    splits()
    restrictions()
    nested()
    minor()
    sharp()
    for m in (2, 4, 10, 32):
        blocks(m)
