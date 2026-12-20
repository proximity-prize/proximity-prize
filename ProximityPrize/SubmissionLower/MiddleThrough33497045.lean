import ProximityPrize.SubmissionLower.MiddleThrough29007045
import ProximityPrize.SubmissionLower.MiddleUpperThrough32007045
import ProximityPrize.SubmissionLower.MiddleW21Full7045
import ProximityPrize.SubmissionLower.MiddleW22Full7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Closing

theorem middle_122_3349_7045 : WindowBound 122 3349 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases hPrefix : M.overhead ≤ 2900
  · exact middle_122_2900_7045 u d M Γ F hlo hPrefix
  by_cases hThrough3200 : M.overhead ≤ 3200
  · exact middle_2901_3200_7045 u d M Γ F (by omega) hThrough3200
  by_cases hThrough3280 : M.overhead ≤ 3280
  · exact middle_3201_3280_7045 u d M Γ F (by omega) hThrough3280
  exact middle_3281_3349_7045 u d M Γ F (by omega) hhi

#print axioms middle_122_3349_7045

end Koala7039
