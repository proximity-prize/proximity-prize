import ProximityPrize.SubmissionLower.Range7063R361
import ProximityPrize.SubmissionLower.Range7063R408
import ProximityPrize.SubmissionLower.Range7063R522
import ProximityPrize.SubmissionLower.Range7063R659
import ProximityPrize.SubmissionLower.Range7063R804
import ProximityPrize.SubmissionLower.Range7063R1010
import ProximityPrize.SubmissionLower.Range7063R1228
import ProximityPrize.SubmissionLower.Range7063R1450
import ProximityPrize.SubmissionLower.Range7063R1800
import ProximityPrize.SubmissionLower.Range7063R2150
import ProximityPrize.SubmissionLower.Range7063R2300
import ProximityPrize.SubmissionLower.Range7063R2616
import ProximityPrize.SubmissionLower.Band7063R2925to2934UltraOpt
import ProximityPrize.SubmissionLower.Band7063R2935to2949UltraClip
import ProximityPrize.SubmissionLower.Band7063R2950to2956UltraWide
import ProximityPrize.SubmissionLower.Band7063R2957to2968UltraFull
import ProximityPrize.SubmissionLower.Band7063R2969to2974UltraSemi
import ProximityPrize.SubmissionLower.Band7063R2975to2999UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3000to3024UltraFrac
import ProximityPrize.SubmissionLower.Band7063R3025to3049UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3050to3074UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3075to3099UltraWide
import ProximityPrize.SubmissionLower.Band7063R3100to3124
import ProximityPrize.SubmissionLower.Range7063R3125
import ProximityPrize.SubmissionLower.Band7063R3475to3499UltraTight
import ProximityPrize.SubmissionLower.Band7063R3500to3524UltraClip
import ProximityPrize.SubmissionLower.Band7063R3525to3535UltraFull
import ProximityPrize.SubmissionLower.Band7063R3536to3549UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3550to3562UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3563to3574UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3575to3587UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3588to3599UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3600to3612UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3613to3624UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3625to3629UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3630to3634UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3635to3639UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3640to3644UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3645to3649UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3650to3666UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3667to3675UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3676to3684UltraSemi
import ProximityPrize.SubmissionLower.Band7063R3685to3699UltraSemi
import ProximityPrize.SubmissionLower.MasterBridge7000
import ProximityPrize.SubmissionLower.Finish14Window7000
import ProximityPrize.SubmissionLower.Prices7034
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace Koala7054
open Koala7000.Closing (MiddleWindow3215 low_window_360)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Columns.Range Columns.Rise

theorem middle_window (jet : IsolatedJet22JSpec7014) : MiddleWindow3215 := by
  intro u D M Γ F hlo hhi
  change (216:ℤ) ≤ P1.ModelAt.overhead M at hlo
  change (P1.ModelAt.overhead M) ≤ (4527:ℤ) at hhi
  by_cases ha : P1.ModelAt.overhead M ≤ 360
  · exact (low_window_360 u D M Γ F ((by decide : (1:ℤ) ≤ 216).trans hlo) ha).trans (by decide)
  by_cases hc : P1.ModelAt.overhead M ≤ 3699
  · suffices Γ.card ≤ 271049453323771183 from this.trans (by decide)
    have hc' : P1.ModelAt.overhead M ≤ 3809 := hc.trans (by decide)
    by_cases h407 : (P1.ModelAt.overhead M).toNat ≤ 407
    · exact range361.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h521 : (P1.ModelAt.overhead M).toNat ≤ 521
    · exact range408.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h658 : (P1.ModelAt.overhead M).toNat ≤ 658
    · exact range522.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h803 : (P1.ModelAt.overhead M).toNat ≤ 803
    · exact range659.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1009 : (P1.ModelAt.overhead M).toNat ≤ 1009
    · exact range804.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1227 : (P1.ModelAt.overhead M).toNat ≤ 1227
    · exact range1010.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1449 : (P1.ModelAt.overhead M).toNat ≤ 1449
    · exact range1228.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h1799 : (P1.ModelAt.overhead M).toNat ≤ 1799
    · exact range1450.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2149 : (P1.ModelAt.overhead M).toNat ≤ 2149
    · exact range1800.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2299 : (P1.ModelAt.overhead M).toNat ≤ 2299
    · exact range2150.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2615 : (P1.ModelAt.overhead M).toNat ≤ 2615
    · exact range2300.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2924 : (P1.ModelAt.overhead M).toNat ≤ 2924
    · exact range2616.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2934 : (P1.ModelAt.overhead M).toNat ≤ 2934
    · exact Scan2925to2934.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2949 : (P1.ModelAt.overhead M).toNat ≤ 2949
    · exact Scan2935to2949.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2956 : (P1.ModelAt.overhead M).toNat ≤ 2956
    · exact Scan2950to2956.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2968 : (P1.ModelAt.overhead M).toNat ≤ 2968
    · exact Scan2957to2968.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2974 : (P1.ModelAt.overhead M).toNat ≤ 2974
    · exact Scan2969to2974.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h2999 : (P1.ModelAt.overhead M).toNat ≤ 2999
    · exact Scan2975to2999.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3024 : (P1.ModelAt.overhead M).toNat ≤ 3024
    · exact Scan3000to3024.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3049 : (P1.ModelAt.overhead M).toNat ≤ 3049
    · exact Scan3025to3049.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3074 : (P1.ModelAt.overhead M).toNat ≤ 3074
    · exact Scan3050to3074.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3099 : (P1.ModelAt.overhead M).toNat ≤ 3099
    · exact Scan3075to3099.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3124 : (P1.ModelAt.overhead M).toNat ≤ 3124
    · exact Scan3100to3124.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3474 : (P1.ModelAt.overhead M).toNat ≤ 3474
    · exact range3125.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3499 : (P1.ModelAt.overhead M).toNat ≤ 3499
    · exact Scan3475to3499.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3524 : (P1.ModelAt.overhead M).toNat ≤ 3524
    · exact Scan3500to3524.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3535 : (P1.ModelAt.overhead M).toNat ≤ 3535
    · exact Scan3525to3535.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3549 : (P1.ModelAt.overhead M).toNat ≤ 3549
    · exact Scan3536to3549.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3562 : (P1.ModelAt.overhead M).toNat ≤ 3562
    · exact Scan3550to3562.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3574 : (P1.ModelAt.overhead M).toNat ≤ 3574
    · exact Scan3563to3574.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3587 : (P1.ModelAt.overhead M).toNat ≤ 3587
    · exact Scan3575to3587.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3599 : (P1.ModelAt.overhead M).toNat ≤ 3599
    · exact Scan3588to3599.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3612 : (P1.ModelAt.overhead M).toNat ≤ 3612
    · exact Scan3600to3612.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3624 : (P1.ModelAt.overhead M).toNat ≤ 3624
    · exact Scan3613to3624.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3629 : (P1.ModelAt.overhead M).toNat ≤ 3629
    · exact Scan3625to3629.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3634 : (P1.ModelAt.overhead M).toNat ≤ 3634
    · exact Scan3630to3634.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3639 : (P1.ModelAt.overhead M).toNat ≤ 3639
    · exact Scan3635to3639.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3644 : (P1.ModelAt.overhead M).toNat ≤ 3644
    · exact Scan3640to3644.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3649 : (P1.ModelAt.overhead M).toNat ≤ 3649
    · exact Scan3645to3649.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3666 : (P1.ModelAt.overhead M).toNat ≤ 3666
    · exact Scan3650to3666.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3675 : (P1.ModelAt.overhead M).toNat ≤ 3675
    · exact Scan3667to3675.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    by_cases h3684 : (P1.ModelAt.overhead M).toNat ≤ 3684
    · exact Scan3676to3684.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
    exact Scan3685to3699.cert.run F jet ⟨hlo,hc',by omega,by omega⟩
  exact (Koala7034.last_bound M F (by omega) (hhi.trans (by decide))).trans (by decide)

end Koala7054

#print axioms Koala7054.middle_window
