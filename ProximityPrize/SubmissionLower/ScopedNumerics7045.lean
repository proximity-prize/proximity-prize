import ProximityPrize.SubmissionLower.MiddleNumerics7045
import ProximityPrize.SubmissionLower.SuffixSchedule7045

set_option autoImplicit false

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7014.Bezout4Cap

abbrev scopedReadyNumerics7045 (W : WindowCert) (s : Stage) : Prop :=
  ready7045 W s ∧ Chamber4 (rowClass4 s.r).1

abbrev scopedFeasibleNumerics7045 (W : WindowCert) (e : Reserve) (fee : ℕ) : Prop :=
  ∃ ss, (∀ s ∈ ss, scopedReadyNumerics7045 W s) ∧ scopedListOK W e W.skI.A ss ∧
    checks (xPlan W) e ∧ scopedPayTotal W e ss + fee ≤ middleCap

end Koala7039
