-- SpotPlans
import ProximityPrize.SubmissionLower.Test963Slateord7_15
import ProximityPrize.SubmissionLower.Test963Slateord7_13

namespace Aster71.Bevel.Spot
def PlanD (b u r : ℕ) := ∃ a w z p l d c, Swell.Spot.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c
end Aster71.Bevel.Spot
