import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.RelayWindow66
import ProximityPrize.SubmissionLower.BookFullRangeCount7054
import ProximityPrize.SubmissionLower.Prices7034

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
namespace Koala7054
open Columns.Range
open Koala7000.Closing (MiddleWindow3215 low_window_260 junction_window_446)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

theorem dispatch7066 (bands : Works 447 3737 270118005630602946)
    (jet : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ F hlo hhi
  change (216:ℤ) ≤ P1.ModelAt.overhead M at hlo
  change (P1.ModelAt.overhead M) ≤ (4527:ℤ) at hhi
  by_cases ha : P1.ModelAt.overhead M ≤ 260
  · exact (low_window_260 u D M Γ F ((by decide : (1:ℤ) ≤ 216).trans hlo) ha).trans (by decide)
  by_cases hb : P1.ModelAt.overhead M ≤ 446
  · have hstart : (261 : ℤ) ≤ P1.ModelAt.overhead M := by omega
    exact (junction_window_446 u D M Γ F hstart hb).trans (by decide)
  by_cases hc : P1.ModelAt.overhead M ≤ 3737
  · exact bands.run F jet ⟨hlo, hc.trans (by decide), by omega, by omega⟩
  exact (Koala7034.last_bound M F (by omega) (hhi.trans (by decide))).trans (by decide)

end Koala7054

#print axioms Koala7054.dispatch7066
