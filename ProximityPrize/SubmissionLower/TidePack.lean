import ProximityPrize.SubmissionLower.Slateord8_12
set_option Elab.async false
set_option linter.all false

namespace Aster71.Bevel.Tilt
def Tidal (b u r χ : ℕ) := ∃ a w z p l d c, Swell.Tilt.CardD b u a w z p r l d c ∧
  MapReady b u a w z p 2 r l d c χ
end Aster71.Bevel.Tilt

