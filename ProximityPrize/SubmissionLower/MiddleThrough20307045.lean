import ProximityPrize.SubmissionLower.MiddleEarlyFull17607045
import ProximityPrize.SubmissionLower.MiddlePencilWindowFull7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Closing (WindowBound)

theorem middle_122_2030_7045 : WindowBound 122 2030 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases early : M.overhead ≤ 1760
  · exact middle_122_1760_7045 u d M Γ F hlo early
  exact middle_1761_2030_7045 u d M Γ F (by omega) hhi

#print axioms middle_122_2030_7045

end Koala7039
