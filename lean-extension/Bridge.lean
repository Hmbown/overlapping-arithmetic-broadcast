import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The matrix step of the two-sided reduction for overlapping labels.
The ring can be the valuation ring over two. The matrix Y already
includes the transpose of the right map. -/
namespace ArithmeticBroadcast.Bridge
open Matrix IsLocalRing
variable {R K ι μ : Type} [CommRing R] [IsLocalRing R] [Field K]
  [Fintype ι] [DecidableEq ι]

/-- An integral matrix invertible after reduction is invertible over the local ring. -/
theorem unit_of_reduction (X : Matrix ι ι R)
    (hx : ((residue R).mapMatrix X).det ≠ 0) : IsUnit X := by
  rw [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det]
  exact hx

/-- The weights u need not be integral. They only need integral reciprocals v.
No size bound on the entries of the perturbation G is required. -/
theorem full_rank (f : R →+* K) (X Y G : Matrix ι ι R) (u : ι → K) (v : ι → R)
    (hx : ((residue R).mapMatrix X).det ≠ 0)
    (hy : ((residue R).mapMatrix Y).det ≠ 0)
    (hg : ∀ i j, G i j ∈ maximalIdeal R) (hu : ∀ i, f (v i) * u i = 1) :
    (f.mapMatrix X * diagonal u * f.mapMatrix Y - f.mapMatrix G).rank = Fintype.card ι := by
  have hg0 : (residue R).mapMatrix G = 0 := by
    ext i j
    exact (residue_eq_zero_iff _).mpr (hg i j)
  obtain ⟨U, hU⟩ := unit_of_reduction X hx
  let B : Matrix ι ι R := diagonal v * (↑U⁻¹ : Matrix ι ι R)
  have hb : B * X = diagonal v := by
    unfold B
    rw [← hU, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hdiag : f.mapMatrix (diagonal v) * diagonal u = 1 := by
    have he : f.mapMatrix (diagonal v) = diagonal (fun i => f (v i)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [he, diagonal_mul_diagonal]
    simp [hu]
  have hunit : IsUnit (Y - B * G) := by
    apply unit_of_reduction
    rw [map_sub, map_mul, hg0, Matrix.mul_zero, sub_zero]
    exact hy
  have hprod :
      f.mapMatrix B * (f.mapMatrix X * diagonal u * f.mapMatrix Y - f.mapMatrix G) =
        f.mapMatrix (Y - B * G) := by
    rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, hb, hdiag,
      Matrix.one_mul, map_sub, map_mul _ B G]
  apply le_antisymm (rank_le_card_width _)
  have h := rank_mul_le_right (f.mapMatrix B)
    (f.mapMatrix X * diagonal u * f.mapMatrix Y - f.mapMatrix G)
  rw [hprod, rank_of_isUnit _ (hunit.map f.mapMatrix)] at h
  exact h

#print axioms full_rank

section Rank
variable [Fintype μ]

omit [DecidableEq ι] [Fintype μ] in
theorem rank_add_le (A B : Matrix μ ι K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [rank, rank, rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Deleting a set of columns costs at most the cardinality of that set. -/
theorem drop_columns (M : Matrix μ ι K) (s : Finset ι) :
    M.rank ≤ (M.submatrix id (Subtype.val : ↥s → ι)).rank + sᶜ.card := by
  let A := M.submatrix id (Subtype.val : ↥s → ι)
  let B := M.submatrix id (Subtype.val : ↥(sᶜ) → ι)
  have h : Submodule.span K (Set.range M.col) ≤
      Submodule.span K (Set.range A.col) ⊔ Submodule.span K (Set.range B.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ s
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨⟨j, Finset.mem_compl.mpr hj⟩, rfl⟩)
  calc
    M.rank ≤ A.rank + B.rank := by
      rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
      exact (Submodule.finrank_mono h).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    _ ≤ A.rank + sᶜ.card := Nat.add_le_add_left
      ((rank_le_card_width B).trans_eq (Fintype.card_coe _)) _

theorem drop_rows_columns (M : Matrix ι ι K) (s t : Finset ι) :
    M.rank ≤ (M.submatrix (Subtype.val : ↥s → ι) (Subtype.val : ↥t → ι)).rank +
      sᶜ.card + tᶜ.card := by
  let N := M.submatrix id (Subtype.val : ↥t → ι)
  have h := drop_columns Nᵀ s
  rw [rank_transpose, ← rank_transpose (Nᵀ.submatrix id _)] at h
  exact (drop_columns M t).trans (Nat.add_le_add_right h _)
end Rank

omit [DecidableEq ι] in
/-- A sum of s outer products has rank at most s. In particular each
surviving error entry contributes at most one after arbitrary linear maps. -/

theorem outer_sum_le {α : Type} (s : Finset α) (a b : α → ι → K) :
    (∑ i ∈ s, vecMulVec (a i) (b i)).rank ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_comm]
    exact (rank_add_le _ _).trans (Nat.add_le_add (rank_vecMulVec_le _ _) ih)

/-- The local matrix inequality after completing the two quotient maps.
Keep row indices s and column indices t. The sparse error is represented by
one outer product for each of its original entries, indexed by bad. -/
theorem bridge_bound {α : Type} (f : R →+* K) (X Y G : Matrix ι ι R)
    (u : ι → K) (v : ι → R)
    (hx : ((residue R).mapMatrix X).det ≠ 0)
    (hy : ((residue R).mapMatrix Y).det ≠ 0)
    (hg : ∀ i j, G i j ∈ maximalIdeal R) (hu : ∀ i, f (v i) * u i = 1)
    (Z : Matrix ι ι K) (bad : Finset α) (a b : α → ι → K)
    (hz : f.mapMatrix X * diagonal u * f.mapMatrix Y - f.mapMatrix G =
      Z + ∑ i ∈ bad, vecMulVec (a i) (b i)) (s t : Finset ι) :
    Fintype.card ι ≤ (Z.submatrix (Subtype.val : ↥s → ι) (Subtype.val : ↥t → ι)).rank +
      sᶜ.card + tᶜ.card + bad.card := by
  rw [← full_rank f X Y G u v hx hy hg hu, hz]
  exact (rank_add_le _ _).trans (Nat.add_le_add (drop_rows_columns Z s t) (outer_sum_le bad a b))

#print axioms bridge_bound

/-- The full rectangular statement. The weighted target is represented by
the two inclusions L, H and the diagonal u. P, Q complete the two quotient
maps to square minors on the consistent words. The sparse error E is given
in the original bases and may have arbitrary entries on bad. -/
theorem rectangular_bound {ν : Type} [Fintype μ] [Fintype ν]
    (f : R →+* K) (L : Matrix μ ι R) (H : Matrix ι ν R)
    (P : Matrix ι μ R) (Q : Matrix ν ι R) (G : Matrix μ ν R)
    (u : ι → K) (v : ι → R)
    (hx : ((residue R).mapMatrix (P * L)).det ≠ 0)
    (hy : ((residue R).mapMatrix (H * Q)).det ≠ 0)
    (hg : ∀ i j, G i j ∈ maximalIdeal R) (hu : ∀ i, f (v i) * u i = 1)
    (Z E : Matrix μ ν K) (bad : Finset (μ × ν))
    (he : ∀ i j, E i j ≠ 0 → (i, j) ∈ bad)
    (hz : L.map f * diagonal u * H.map f - G.map f = Z + E)
    (s t : Finset ι) :
    Fintype.card ι ≤ ((P.map f * Z * Q.map f).submatrix
      (Subtype.val : ↥s → ι) (Subtype.val : ↥t → ι)).rank + sᶜ.card + tᶜ.card + bad.card := by
  classical
  let a (p : μ × ν) (i : μ) := if p.1 = i then E p.1 p.2 else 0
  let b (p : μ × ν) (j : ν) := if p.2 = j then (1 : K) else 0
  have hE : E = ∑ p ∈ bad, vecMulVec (a p) (b p) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [vecMulVec_apply, a, b]
    · rintro ⟨i', j'⟩ _ h
      by_cases hi : i' = i
      · have hj : j' ≠ j := fun hj => h (Prod.ext hi hj)
        simp [vecMulVec_apply, b, hj]
      · simp [vecMulVec_apply, a, hi]
    · intro h
      simp [vecMulVec_apply, a, b, not_ne_iff.mp (mt (he i j) h)]
  have hg' (i j) : (P * G * Q) i j ∈ maximalIdeal R := by
    rw [Matrix.mul_apply]
    refine (maximalIdeal R).sum_mem fun k _ => Ideal.mul_mem_right _ _ ?_
    rw [Matrix.mul_apply]
    exact (maximalIdeal R).sum_mem fun l _ => Ideal.mul_mem_left _ _ (hg l k)
  refine bridge_bound f (P * L) (H * Q) (P * G * Q) u v hx hy hg' hu _
    bad (fun p => P.map f *ᵥ a p) (fun p => b p ᵥ* Q.map f) ?_ s t
  have h := congrArg (fun M => P.map f * M * Q.map f) hz
  change _ = P.map f * (Z + E) * Q.map f at h
  rw [hE, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul] at h
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.mul_assoc]
  exact h

#print axioms rectangular_bound
end ArithmeticBroadcast.Bridge
