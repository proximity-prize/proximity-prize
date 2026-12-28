import ProximityPrize.SubmissionLower.GapRoll
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Aster71.Bevel
open Swell Finset

def JPlan (r χ : ℕ) := ∃ a w z p l d c,
  Tilt.Coverage 16 6 a w z p 2 r l d c χ (16*131071) (22*178344+1) 0 6 ∧ Affine.CardD (Affine.lane χ) 16 6 a w z p r l d c

abbrev Joint16Plan := JPlan 3
abbrev Joint16PlanTwo := JPlan 2

end Aster71.Bevel
end
