import ProximityPrize.SubmissionLower.MiddleThrough20307045
import ProximityPrize.SubmissionLower.MiddleW14Full7045
import ProximityPrize.SubmissionLower.W15MiddleFull7045
import ProximityPrize.SubmissionLower.MiddleHighW16Full7045

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.Closing (WindowBound)

theorem middle_122_2750_7045 : WindowBound 122 2750 272878210606244935 := by
  intro u d M Γ F hlo hhi
  by_cases first : M.overhead ≤ 2030
  · exact middle_122_2030_7045 u d M Γ F hlo first
  by_cases second : M.overhead ≤ 2340
  · exact middle_2031_2340_7045 u d M Γ F (by omega) second
  by_cases third : M.overhead ≤ 2600
  · exact middle_2341_2600_7045 u d M Γ F (by omega) third
  exact middle_2601_2750_7045 u d M Γ F (by omega) hhi

#print axioms middle_122_2750_7045

end Koala7039
