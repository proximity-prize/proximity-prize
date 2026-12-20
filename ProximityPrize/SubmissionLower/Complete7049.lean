import ProximityPrize.SubmissionLower.ViaBanks7049
import ProximityPrize.SubmissionLower.VerifiedBooks7049
import ProximityPrize.SubmissionLower.Additional7049
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Prices7034
import ProximityPrize.SubmissionLower.Panel7049B391
import ProximityPrize.SubmissionLower.Panel7049B501
import ProximityPrize.SubmissionLower.Panel7049B651
import ProximityPrize.SubmissionLower.Panel7049B876
import ProximityPrize.SubmissionLower.Panel7049B1181
import ProximityPrize.SubmissionLower.Panel7049B1481
import ProximityPrize.SubmissionLower.Panel7049B1761
import ProximityPrize.SubmissionLower.Panel7049B2031
import ProximityPrize.SubmissionLower.Panel7049B2341
import ProximityPrize.SubmissionLower.Panel7049B2601
import ProximityPrize.SubmissionLower.Panel7049B2751
import ProximityPrize.SubmissionLower.Panel7049B2901
import ProximityPrize.SubmissionLower.Panel7049B3001
import ProximityPrize.SubmissionLower.Panel7049B3101
import ProximityPrize.SubmissionLower.Panel7049B3201
import ProximityPrize.SubmissionLower.Panel7049B3281
import ProximityPrize.SubmissionLower.Panel7049B3350
import ProximityPrize.SubmissionLower.Panel7049B3430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks

open Koala7000.Closing (MiddleWindow3215)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

private theorem windows (n : ℕ) (hl : 391 ≤ n) (hr : n ≤ 3509) :
    ∃ W : WindowCert, W.lo ≤ n ∧ n ≤ W.hi ∧ windowCheck W ∧ Admissible W ∧ Panel W := by
  have bounds0 : 391 ≤ n := by omega
  by_cases hh0 : n ≤ 500
  · exact ⟨Bank391.W0,bounds0,hh0,Bank391.checked,by decide +kernel,Bank391.panel⟩
  have bounds1 : 501 ≤ n := by omega
  by_cases hh1 : n ≤ 650
  · exact ⟨Bank501.W0,bounds1,hh1,Bank501.checked,by decide +kernel,Bank501.panel⟩
  have bounds2 : 651 ≤ n := by omega
  by_cases hh2 : n ≤ 875
  · exact ⟨Bank651.W0,bounds2,hh2,Bank651.checked,by decide +kernel,Bank651.panel⟩
  have bounds3 : 876 ≤ n := by omega
  by_cases hh3 : n ≤ 1180
  · exact ⟨Bank876.W0,bounds3,hh3,Bank876.checked,by decide +kernel,Bank876.panel⟩
  have bounds4 : 1181 ≤ n := by omega
  by_cases hh4 : n ≤ 1480
  · exact ⟨Bank1181.W0,bounds4,hh4,Bank1181.checked,by decide +kernel,Bank1181.panel⟩
  have bounds5 : 1481 ≤ n := by omega
  by_cases hh5 : n ≤ 1760
  · exact ⟨Bank1481.W0,bounds5,hh5,Bank1481.checked,by decide +kernel,Bank1481.panel⟩
  have bounds6 : 1761 ≤ n := by omega
  by_cases hh6 : n ≤ 2030
  · exact ⟨Bank1761.W0,bounds6,hh6,Bank1761.checked,by decide +kernel,Bank1761.panel⟩
  have bounds7 : 2031 ≤ n := by omega
  by_cases hh7 : n ≤ 2340
  · exact ⟨Bank2031.W0,bounds7,hh7,Bank2031.checked,by decide +kernel,Bank2031.panel⟩
  have bounds8 : 2341 ≤ n := by omega
  by_cases hh8 : n ≤ 2600
  · exact ⟨Bank2341.W0,bounds8,hh8,Bank2341.checked,by decide +kernel,Bank2341.panel⟩
  have bounds9 : 2601 ≤ n := by omega
  by_cases hh9 : n ≤ 2750
  · exact ⟨Bank2601.W0,bounds9,hh9,Bank2601.checked,by decide +kernel,Bank2601.panel⟩
  have bounds10 : 2751 ≤ n := by omega
  by_cases hh10 : n ≤ 2900
  · exact ⟨Bank2751.W0,bounds10,hh10,Bank2751.checked,by decide +kernel,Bank2751.panel⟩
  have bounds11 : 2901 ≤ n := by omega
  by_cases hh11 : n ≤ 3000
  · exact ⟨Bank2901.W0,bounds11,hh11,Bank2901.checked,by decide +kernel,Bank2901.panel⟩
  have bounds12 : 3001 ≤ n := by omega
  by_cases hh12 : n ≤ 3100
  · exact ⟨Bank3001.W0,bounds12,hh12,Bank3001.checked,by decide +kernel,Bank3001.panel⟩
  have bounds13 : 3101 ≤ n := by omega
  by_cases hh13 : n ≤ 3200
  · exact ⟨Bank3101.W0,bounds13,hh13,Bank3101.checked,by decide +kernel,Bank3101.panel⟩
  have bounds14 : 3201 ≤ n := by omega
  by_cases hh14 : n ≤ 3280
  · exact ⟨Bank3201.W0,bounds14,hh14,Bank3201.checked,by decide +kernel,Bank3201.panel⟩
  have bounds15 : 3281 ≤ n := by omega
  by_cases hh15 : n ≤ 3349
  · exact ⟨Bank3281.W0,bounds15,hh15,Bank3281.checked,by decide +kernel,Bank3281.panel⟩
  have bounds16 : 3350 ≤ n := by omega
  by_cases hh16 : n ≤ 3429
  · exact ⟨Bank3350.W0,bounds16,hh16,Bank3350.checked,by decide +kernel,Bank3350.panel⟩
  have bounds17 : 3430 ≤ n := by omega
  exact ⟨Bank3430.W0,bounds17,hr,Bank3430.checked,by decide +kernel,Bank3430.panel⟩

/-- The exceptional factor bounds cover 391 through 3509. The remaining
interval uses the planar argument with contact orders. -/
theorem middle_window (jet : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ hFam hlo hhi
  by_cases hc : M.overhead ≤ 3509
  · obtain ⟨W,hl,hh,hwin,ok,tab⟩ := windows M.overhead.toNat (by omega) (by omega)
    obtain ⟨banks⟩ := middle_banks_of_checks W hwin M hFam hlo hc hl hh
    exact (via_banks banks ok hlo hc jet verified_books Appendix.early Appendix.later tab).trans (by decide)
  have hm : 3510 ≤ M.overhead := by omega
  exact (Koala7034.last_bound M hFam hm hhi).trans (by decide)

end Koala7049
