import ProximityPrize.SubmissionLower.ScopedHighTailBudget7040
import ProximityPrize.SubmissionLower.ProjectionTable7039
import ProximityPrize.SubmissionLower.ScaledRange7039P1
import ProximityPrize.SubmissionLower.ScaledRange7039P2
import ProximityPrize.SubmissionLower.ScaledRange7039P3
import ProximityPrize.SubmissionLower.ScaledRange7039P4

set_option autoImplicit false

namespace Koala7039

open Projection

theorem high_tail_projections : HighTailProjections where
  twoSmall := @projected2901_4
  twoWide := @projected2901_6
  twoLarge := @projected2901_7
  twoEarlyEight := @projected2901_8
  twoLateEight := @projected3001_8
  threeShort := @Cases.projected2901_8
  threeEarlyNine := @Cases.projected2901_9
  threeLateNine := @Cases.projected3001_9
  threeLong := @Cases.projected3201_11

#print axioms high_tail_projections

end Koala7039
