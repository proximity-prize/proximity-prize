import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Scalar

/-- Split a matrix into selected rows and columns. A zero outside both
selections lets the matrix factor through their disjoint union. -/
theorem rank_le_cover
    {F R C : Type*} [CommSemiring F] [StrongRankCondition F] [Fintype R] [Fintype C]
    (A : Matrix R C F) (rows : Finset R) (cols : Finset C)
    (zeroOutside : ∀ i j, i ∉ rows → j ∉ cols → A i j = 0) :
    A.rank ≤ rows.card + cols.card := by
  classical
  let I := {i // i ∈ rows} ⊕ {j // j ∈ cols}
  let S : Matrix R I F := Matrix.of (fun i =>
    Sum.elim (fun r : {i // i ∈ rows} => if r.val = i then 1 else 0)
      (fun c : {j // j ∈ cols} => if i ∈ rows then 0 else A i c.val))
  let T : Matrix I C F := Matrix.of (fun ix j => ix.elim
    (fun r : {i // i ∈ rows} => A r.val j)
    (fun c : {j // j ∈ cols} => if c.val = j then 1 else 0))
  have factor : S * T = A := by
    ext i j
    simp only [Matrix.mul_apply, I, Fintype.sum_sum_type, S, T, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr]
    by_cases hi : i ∈ rows
    · rw [Fintype.sum_eq_single (⟨i, hi⟩ : {i // i ∈ rows})]
      · simp [hi]
      · intro r hr
        simp [show r.val ≠ i from fun h => hr (Subtype.ext h)]
    · have left_zero :
          (∑ r : {i // i ∈ rows}, (if r.val = i then (1 : F) else 0) * A r.val j) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        simp [show r.val ≠ i from fun h => hi (h ▸ r.property)]
      rw [left_zero, zero_add]
      by_cases hj : j ∈ cols
      · rw [Fintype.sum_eq_single (⟨j, hj⟩ : {j // j ∈ cols})]
        · simp [hi]
        · intro c hc
          simp [show c.val ≠ j from fun h => hc (Subtype.ext h)]
      · rw [zeroOutside i j hi hj]
        apply Finset.sum_eq_zero
        intro c _
        simp [show c.val ≠ j from fun h => hj (h ▸ c.property)]
  calc
    A.rank = (S * T).rank := by rw [factor]
    _ ≤ S.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card I := Matrix.rank_le_card_width _
    _ = rows.card + cols.card := by
      simp only [I, Fintype.card_sum, Fintype.card_coe]

end ProximityPrize.Scalar
