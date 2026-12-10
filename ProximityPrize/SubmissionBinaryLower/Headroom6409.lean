import ProximityPrize.SubmissionBinaryLower.Headroom

namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402DimensionBudget

theorem first_6409_surplus_exact :
    sourceSize 1048575 20750631 3 1 192 - (2097152 : ℤ) * localSize 7 3 1 192 = 1848299 := by
  unfold sourceSize localSize
  rw [fmE_eq, fmG_eq, fmR_eq, fmL_eq]
  decide +kernel

theorem first_6409_surplus :
    (2097152 : ℤ) * localSize 7 3 1 192 < sourceSize 1048575 20750631 3 1 192 := by
  have h := first_6409_surplus_exact
  omega

theorem first_6409 {K I : Type*} [Field K] [CharP K 2] [Fintype I]
    (n : Fintype.card I = 2097152) (x : I ↪ K) (y : I → K[X])
    (hy : ∀ i, (y i).natDegree ≤ 1) :
    ∃ Q : ContactPoly (Polynomial K), Q ≠ 0 ∧ contactDeriv Q = 0 ∧ Q.natDegree ≤ 3 ∧
      wdeg 1048575 Q ≤ 20750631 ∧ wYZ 1 Q ≤ 192 ∧
      ∀ (z : K) (P : K[X]) (S : Finset I), P.natDegree ≤ 1048575 → 1482188 ≤ S.card →
        (∀ i ∈ S, P.eval (x i) = (y i).eval z) → evalContact (evalZContact Q z) P = 0 := by
  exact mixed_first x y hy 1048575 20750631 7 3 1482188 192
    (by decide) (by decide) (by decide) (by decide) (by rw [n]; exact first_6409_surplus)

end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
