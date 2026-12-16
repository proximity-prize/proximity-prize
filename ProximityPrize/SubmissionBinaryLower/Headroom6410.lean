import ProximityPrize.SubmissionBinaryLower.Headroom

namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402DimensionBudget

theorem first_6410_surplus :
    (2097152 : ℤ) * localSize 7 3 1 342 < sourceSize 1048575 20706853 3 1 342 := by
  unfold sourceSize localSize
  rw [fmE_eq, fmG_eq, fmR_eq, fmL_eq]
  decide +kernel

theorem first_6410 {K I : Type*} [Field K] [CharP K 2] [Fintype I]
    (n : Fintype.card I = 2097152) (x : I ↪ K) (y : I → K[X])
    (hy : ∀ i, (y i).natDegree ≤ 1) :
    ∃ Q : ContactPoly (Polynomial K), Q ≠ 0 ∧ contactDeriv Q = 0 ∧ Q.natDegree ≤ 3 ∧
      wdeg 1048575 Q ≤ 20706853 ∧ wYZ 1 Q ≤ 342 ∧
      ∀ (z : K) (P : K[X]) (S : Finset I), P.natDegree ≤ 1048575 → 1479061 ≤ S.card →
        (∀ i ∈ S, P.eval (x i) = (y i).eval z) → evalContact (evalZContact Q z) P = 0 := by
  exact mixed_first x y hy 1048575 20706853 7 3 1479061 342
    (by decide) (by decide) (by decide) (by decide) (by rw [n]; exact first_6410_surplus)

end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
