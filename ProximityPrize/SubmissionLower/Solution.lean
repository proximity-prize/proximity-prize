import ProximityPrize.SubmissionLower.Finish14Window
import ProximityPrize.SubmissionLower.Band78A1_Count
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Joint6987Closing

/-!
The low and middle interval proofs are from gunjoh001's Apache-2.0
69.87 validation 5f282a0b-5551-473b-87a5-6b7df15cfcbe (30f6cea9).
The parent history also credits the 69.86 submission
a8a6ea55-1fa8-4b32-9d1a-2dc4e66ec68a (d64add32).
The independently developed amplitude-aware anchor reserve and
available-divisor terminal count come from commit 34355799.
-/

set_option autoImplicit false

namespace ProximityPrize.Benchmark
open Koala6978.Closing

theorem candidate : ProtocolClaim 6987 751 2384 := by
  apply protocol_of_small_pole
  intro u deleted M Γ F lo small
  by_cases low : M.overhead ≤ 2413
  · have price := Koala6979.Finish14.through2415 u deleted M Γ F lo low
    exact price.trans ((by decide :
      274386548220733012 ≤ smallPoleBudget 1).trans (smallPoleBudget_mono (by omega)))
  by_cases middle : M.overhead ≤ 2559
  · have lowerMiddle : 2414 ≤ M.overhead := by omega
    have price := Koala6978.Band78A1.count_window M Γ F lowerMiddle middle
    exact price.trans ((by decide :
      274776400000000000 ≤ smallPoleBudget 2414).trans (smallPoleBudget_mono (by omega)))
  have overhead : M.overhead = (M.E.natDegree : ℤ) - M.factor.natDegree -
      Koala6978Front.amplitudeDegree M.A₀ M.A₁ := rfl
  have lowerLast : 2560 ≤ M.overhead := by omega
  have upperLast : M.overhead ≤ 2934 := by omega
  have price := Koala6980.Link08.continuation u deleted M Γ F lowerLast upperLast
  exact price.trans ((by decide :
    274775000000000000 ≤ smallPoleBudget 2560).trans (smallPoleBudget_mono (by omega)))

end ProximityPrize.Benchmark

#print axioms ProximityPrize.Benchmark.candidate
