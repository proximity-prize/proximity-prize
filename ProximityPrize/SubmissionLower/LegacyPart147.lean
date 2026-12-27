-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart144
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section ZMerged_Fast063
set_option autoImplicit true
section
namespace K1_14_5
open K1_14 Finset
open scoped BigOperators
theorem shape_sum_flip {M : Type} [AddCommMonoid M]
    (s : Shape) (f : ℕ → ℕ → M) :
    (∑ q ∈ range (s.B+1), ∑ j ∈ range (min q s.J+1), f q j) =
      ∑ j ∈ range (s.J+1), ∑ q ∈ Ico j (s.B+1), f q j := by
  calc
    _ = ∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1),
        if j ≤ q then f q j else 0 := by
      apply sum_congr rfl
      intro q _
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_range, mem_filter, Nat.lt_succ_iff, le_min_iff]
      tauto
    _ = ∑ j ∈ range (s.J+1), ∑ q ∈ range (s.B+1),
        if j ≤ q then f q j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      congr 1
      ext q
      simp only [mem_filter, mem_range, mem_Ico]
      tauto
end K1_14_5
end
section
namespace K1_14_4
open K1_14 Finset
def gradeWidth (k B W j : ℕ) : ℕ :=
  min (B + 1) ((W + j) / k + 1) - j
end K1_14_4
end
end ZMerged_Fast063
end
