-- SpotPlans
import ProximityPrize.SubmissionLower.Slateord7_13
set_option linter.all false
set_option Elab.async false

namespace Aster71.Bevel.Spot
def PlanD (b u r : ℕ) := ∃ a w z p l d c, Swell.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c
end Aster71.Bevel.Spot
