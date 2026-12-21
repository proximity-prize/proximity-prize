import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Prices7034
import ProximityPrize.SubmissionLower.Interval7054R391
import ProximityPrize.SubmissionLower.Interval7054R500
import ProximityPrize.SubmissionLower.Interval7054R650
import ProximityPrize.SubmissionLower.Interval7054R900
import ProximityPrize.SubmissionLower.Interval7054R1200
import ProximityPrize.SubmissionLower.Interval7054R1600
import ProximityPrize.SubmissionLower.Interval7054R1800
import ProximityPrize.SubmissionLower.Interval7054R2000
import ProximityPrize.SubmissionLower.Interval7054R2400
import ProximityPrize.SubmissionLower.Interval7054R2800
import ProximityPrize.SubmissionLower.Interval7054R3100
import ProximityPrize.SubmissionLower.Interval7054R3390

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Koala7054
open Koala7000.Closing (MiddleWindow3215)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)

/-- Rectangular interpolation through overhead 3619, then the planar contact bound. -/
theorem middle_window (jet : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ F hlo hhi
  change (391:ℤ) ≤ P1.ModelAt.overhead M at hlo
  change P1.ModelAt.overhead M ≤ (4248:ℤ) at hhi
  by_cases hc : (P1.ModelAt.overhead M) ≤ 3619
  · suffices Γ.card ≤ 269280000000000000 from this.trans (by decide)
    by_cases h499 : (P1.ModelAt.overhead M).toNat ≤ 499
    · exact Cert391.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h649 : (P1.ModelAt.overhead M).toNat ≤ 649
    · exact Cert500.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h899 : (P1.ModelAt.overhead M).toNat ≤ 899
    · exact Cert650.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h1199 : (P1.ModelAt.overhead M).toNat ≤ 1199
    · exact Cert900.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h1599 : (P1.ModelAt.overhead M).toNat ≤ 1599
    · exact Cert1200.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h1799 : (P1.ModelAt.overhead M).toNat ≤ 1799
    · exact Cert1600.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h1999 : (P1.ModelAt.overhead M).toNat ≤ 1999
    · exact Cert1800.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h2399 : (P1.ModelAt.overhead M).toNat ≤ 2399
    · exact Cert2000.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h2799 : (P1.ModelAt.overhead M).toNat ≤ 2799
    · exact Cert2400.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h3099 : (P1.ModelAt.overhead M).toNat ≤ 3099
    · exact Cert2800.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    by_cases h3389 : (P1.ModelAt.overhead M).toNat ≤ 3389
    · exact Cert3100.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩
    exact Cert3390.readyInterval.run F jet ⟨hlo,hc,by omega,by omega⟩

  exact (Koala7034.last_bound M F (by omega) hhi).trans (by decide)

end Koala7054
