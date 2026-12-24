import ProximityPrize.SubmissionLower.Range7064R347
import ProximityPrize.SubmissionLower.Range7064R403
import ProximityPrize.SubmissionLower.Range7064R425
import ProximityPrize.SubmissionLower.Range7064R603
import ProximityPrize.SubmissionLower.Range7064R915
import ProximityPrize.SubmissionLower.Range7064R1167
import ProximityPrize.SubmissionLower.Range7064R1201
import ProximityPrize.SubmissionLower.Range7064R1501
import ProximityPrize.SubmissionLower.Range7064R1801
import ProximityPrize.SubmissionLower.Range7064R2101
import ProximityPrize.SubmissionLower.Range7064R2401
import ProximityPrize.SubmissionLower.Range7064R2701
import ProximityPrize.SubmissionLower.Range7064R3001
import ProximityPrize.SubmissionLower.Range7064R3301
import ProximityPrize.SubmissionLower.Range7064R3601
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Prices7034

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Koala7054
open Koala7000.Closing (MiddleWindow3215 low_window_346)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Columns.Range Columns.Rise

theorem middle_window (jet : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ F hlo hhi
  change (216:ℤ) ≤ P1.ModelAt.overhead M at hlo
  change (P1.ModelAt.overhead M) ≤ (4527:ℤ) at hhi
  by_cases ha : P1.ModelAt.overhead M ≤ 346
  · exact (low_window_346 u D M Γ F ((by decide : (1:ℤ) ≤ 216).trans hlo) ha).trans (by decide)
  by_cases hc : P1.ModelAt.overhead M ≤ 3719
  · suffices Γ.card ≤ 270444635826093711 from this.trans (by decide)
    have hc' : P1.ModelAt.overhead M ≤ 3809 := hc.trans (by decide)
    by_cases h402 : (P1.ModelAt.overhead M).toNat ≤ 402
    · exact range7064_347.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h424 : (P1.ModelAt.overhead M).toNat ≤ 424
    · exact range7064_403.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h602 : (P1.ModelAt.overhead M).toNat ≤ 602
    · exact range7064_425.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h914 : (P1.ModelAt.overhead M).toNat ≤ 914
    · exact range7064_603.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1166 : (P1.ModelAt.overhead M).toNat ≤ 1166
    · exact range7064_915.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1200 : (P1.ModelAt.overhead M).toNat ≤ 1200
    · exact range7064_1167.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1500 : (P1.ModelAt.overhead M).toNat ≤ 1500
    · exact range7064_1201.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1800 : (P1.ModelAt.overhead M).toNat ≤ 1800
    · exact range7064_1501.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2100 : (P1.ModelAt.overhead M).toNat ≤ 2100
    · exact range7064_1801.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2400 : (P1.ModelAt.overhead M).toNat ≤ 2400
    · exact range7064_2101.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2700 : (P1.ModelAt.overhead M).toNat ≤ 2700
    · exact range7064_2401.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3000 : (P1.ModelAt.overhead M).toNat ≤ 3000
    · exact range7064_2701.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3300 : (P1.ModelAt.overhead M).toNat ≤ 3300
    · exact range7064_3001.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3600 : (P1.ModelAt.overhead M).toNat ≤ 3600
    · exact range7064_3301.run F jet ⟨hlo,hc',by omega,by omega⟩
    exact range7064_3601.run F jet ⟨hlo,hc',by omega,by omega⟩
  exact (Koala7034.last_bound M F (by omega) (hhi.trans (by decide))).trans (by decide)

end Koala7054

#print axioms Koala7054.middle_window
