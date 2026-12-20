import ProximityPrize.SubmissionLower.FirstFractionalMiddle7040
import ProximityPrize.SubmissionLower.LowFractionalSchedules7040
import ProximityPrize.SubmissionLower.MidLowRatedQuote7040
import ProximityPrize.SubmissionLower.UpperLowRatedQuote7040

set_option Elab.async false
set_option autoImplicit false

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7000.Cascade26A
open Koala7000.Closing (WindowBound)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

private theorem middle_scope {W : WindowCert} (lo : 876 ≤ W.lo) (hi : W.hi ≤ 1480)
    (support : rowEightSupport W ≤ 3309790)
    (rank : (W.ones 8).w / ((W.ones 8).g + 1) ≤ 8)
    (layer : (W.ones 8).u / ((W.ones 8).g + 1) ≤ 3) : ScopedLow W where
  separated := hi.trans (by decide)
  covers _ hml hmh hH hr hh :=
    Koala7000.Anchor25QCert.MidLow7040.quote_within (lo.trans hml) (hmh.trans hi)
      (hH.trans support) (hr.trans rank) (hh.trans layer)

private theorem upper_scope {W : WindowCert} (lo : 1481 ≤ W.lo) (hi : W.hi ≤ 2030)
    (support : rowEightSupport W ≤ 4434613)
    (rank : (W.ones 8).w / ((W.ones 8).g + 1) ≤ 10)
    (layer : (W.ones 8).u / ((W.ones 8).g + 1) ≤ 4) : ScopedLow W where
  separated := hi.trans (by decide)
  covers _ hml hmh hH hr hh :=
    Koala7000.Anchor25QCert.UpperLow7040.quote_within (lo.trans hml) (hmh.trans hi)
      (hH.trans support) (hr.trans rank) (hh.trans layer)

theorem low_fractional_middle (isolated : IsolatedJet22JSpec7014) :
    WindowBound 349 2030 middleCap := by
  have fourth : WindowBound 876 1180 middleCap :=
    low_fractional_window (W := win704004) isolated
      (middle_scope (by decide) (by decide) (by unfold rowEightSupport; decide +kernel)
        (by decide) (by decide)) (by decide) w4_window_dimensions w4_sizes w4_schedule
  have fifth : WindowBound 1181 1480 middleCap :=
    low_fractional_window (W := win704005) isolated
      (middle_scope (by decide) (by decide) (by unfold rowEightSupport; decide +kernel)
        (by decide) (by decide)) (by decide) w5_window_dimensions w5_sizes w5_schedule
  have sixth : WindowBound 1481 1760 middleCap :=
    low_fractional_window (W := win704006) isolated
      (upper_scope (by decide) (by decide) (by unfold rowEightSupport; decide +kernel)
        (by decide) (by decide)) (by decide) w6_window_dimensions w6_sizes w6_schedule
  have seventh : WindowBound 1761 2030 middleCap :=
    low_fractional_window (W := win704007) isolated
      (upper_scope (by decide) (by decide) (by unfold rowEightSupport; decide +kernel)
        (by decide) (by decide)) (by decide) w7_window_dimensions w7_sizes w7_schedule
  intro u del M Γ F hlo hhi
  by_cases ht : M.overhead ≤ 875
  · exact early_fractional_middle isolated u del M Γ F hlo ht
  have h876 : 876 ≤ M.overhead := by omega
  by_cases ht : M.overhead ≤ 1180
  · exact fourth u del M Γ F h876 ht
  have h1181 : 1181 ≤ M.overhead := by omega
  by_cases ht : M.overhead ≤ 1480
  · exact fifth u del M Γ F h1181 ht
  have h1481 : 1481 ≤ M.overhead := by omega
  by_cases ht : M.overhead ≤ 1760
  · exact sixth u del M Γ F h1481 ht
  have h1761 : 1761 ≤ M.overhead := by omega
  exact seventh u del M Γ F h1761 hhi

#print axioms low_fractional_middle

end Koala7039
