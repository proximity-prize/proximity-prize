import ProximityPrize.SubmissionLower.MoveB17
import ProximityPrize.SubmissionLower.MoveB18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Coral18
open Contact
def prices : List (ℕ × ℕ × ℕ) := [(17,6,54600),(18,6,54600)]
theorem settled : Settled18 prices :=
  naa1 MarkMove18.bound_17_6 (
    naa1 MarkMove18.bound_18_6 (nae2))
end Aster71.Swell.Coral18
