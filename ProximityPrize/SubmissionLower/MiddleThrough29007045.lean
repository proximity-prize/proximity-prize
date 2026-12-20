import ProximityPrize.SubmissionLower.MiddleThrough27507045
import ProximityPrize.SubmissionLower.MiddleHighW17Full7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Closing (WindowBound)

theorem middle_122_2900_7045 : WindowBound 122 2900 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases early : M.overhead ≤ 2750
  · exact middle_122_2750_7045 u d M Γ F hlo early
  exact middle_2751_2900_7045 u d M Γ F (by omega) hhi

#print axioms middle_122_2900_7045

end Koala7039
