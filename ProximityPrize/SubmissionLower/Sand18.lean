import ProximityPrize.SubmissionLower.MoveB15
import ProximityPrize.SubmissionLower.MoveB16
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Sand18
open Contact
def prices : List (ℕ × ℕ × ℕ) := [(15,6,54600),(16,6,54600)]
theorem settled : Settled18 prices :=
  naa1 MarkMove18.bound_15_6 (
    naa1 MarkMove18.bound_16_6 (nae2))
end Aster71.Swell.Sand18
