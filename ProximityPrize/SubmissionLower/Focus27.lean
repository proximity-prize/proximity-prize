import ProximityPrize.SubmissionLower.Focus27High
import ProximityPrize.SubmissionLower.Port80_03

/-! Signed upper window for the Koala 69.80 reduction. The argument in
Focus27High keeps the original marks and uses their actual signed overhead. -/

set_option autoImplicit false
namespace Koala6980.Focus27
open Part03 (WindowBound)

/-- The agreement change in the terminal row does not change the model. -/
theorem profile :
    Part03.agreement = 179633 ∧ Part03.t = 82511 ∧ Part03.heightCap = 33949 ∧
    Rise09.Part31.hits + 20 = Part03.agreement ∧
    Rise09.Part31.degreeCap = 131071 + 33599 ∧
    Rise09.Part31.terminal.m * Rise09.Part31.hits = Koala6979.Part46.top := by
  decide +kernel

theorem upper_tight : WindowBound 2734 33599 231539364085623242 :=
  Rise09.upper_tight

theorem upper : WindowBound 2734 33599 233309551063208219 :=
  Rise09.upper

#print axioms profile
#print axioms upper_tight
#print axioms upper
end Koala6980.Focus27
