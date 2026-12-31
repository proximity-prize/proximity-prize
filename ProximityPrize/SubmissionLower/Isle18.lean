import ProximityPrize.SubmissionLower.MoveB14
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Isle18
open Contact
def prices : List (ℕ × ℕ × ℕ) := [(14,6,54600)]
theorem settled : Settled18 prices :=
  naa1 MarkMove18.bound_14_6 (nae2)
end Aster71.Swell.Isle18
