import ProximityPrize.SubmissionLower.Ledger88Base
import ProximityPrize.SubmissionLower.State88_11
import ProximityPrize.SubmissionLower.Quota88_132_44

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip bank)
open Part41.Slices88 (test88 shrink88)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (dot Packing)
open Pass86 (floorV floorL floorX tilted)
open Proof08 (Certified LowCertified pref)
private theorem line11_5:Settled 5 11:=
  ⟨by decide,Route.packing (by decide) (by decide) (by decide)
    _ _ (raise_pack Packs.packQ132_44 200365600813044320) (by unfold Available85; decide)
    250 80 3 (by decide +kernel) (by decide) (by decide) (by decide)⟩

private theorem line11_6:Settled 6 11:=
  ⟨by decide,Route.direct (by decide) 6 11 113711436686899441 ⟨92,34,10⟩
    Proof08.book11_6_cert 63 36 16 (by decide +kernel) (by decide)⟩

private theorem line11_7:Settled 7 11:=
  ⟨by decide,Route.direct (by decide) 6 11 113711436686899441 ⟨92,34,10⟩
    Proof08.book11_6_cert 63 42 13 (by decide +kernel) (by decide)⟩

private theorem line11_8:Settled 8 11:=
  ⟨by decide,Route.direct (by decide) 8 11 75884730812450611 ⟨89,29,8⟩
    Proof08.book11_8_cert 63 28 20 (by decide +kernel) (by decide)⟩

private theorem line11_9:Settled 9 11:=
  ⟨by decide,Route.direct (by decide) 8 11 75884730812450611 ⟨89,29,8⟩
    Proof08.book11_8_cert 63 32 17 (by decide +kernel) (by decide)⟩

private theorem line11_10:Settled 10 11:=
  ⟨by decide,Route.direct (by decide) 8 11 75884730812450611 ⟨89,29,8⟩
    Proof08.book11_8_cert 100 36 14 (by decide +kernel) (by decide)⟩

private theorem line11_11:Settled 11 11:=
  ⟨by decide,Route.direct (by decide) 8 11 75884730812450611 ⟨89,29,8⟩
    Proof08.book11_8_cert 100 42 12 (by decide +kernel) (by decide)⟩

private theorem line11_12:Settled 12 11:=
  ⟨by decide,Route.direct (by decide) 12 11 43587544944486752 ⟨56,27,8⟩
    Proof08.book11_12_cert 63 14 53 (by decide +kernel) (by decide)⟩

private theorem line11_13:Settled 13 11:=
  ⟨by decide,Route.direct (by decide) 12 11 43587544944486752 ⟨56,27,8⟩
    Proof08.book11_12_cert 63 20 36 (by decide +kernel) (by decide)⟩

private theorem line11_14:Settled 14 11:=
  ⟨by decide,Route.direct (by decide) 12 11 43587544944486752 ⟨56,27,8⟩
    Proof08.book11_12_cert 100 24 28 (by decide +kernel) (by decide)⟩

private theorem line11_15:Settled 15 11:=
  ⟨by decide,Route.direct (by decide) 15 11 29654059087434732 ⟨66,22,6⟩
    Proof08.book11_15_cert 63 28 22 (by decide +kernel) (by decide)⟩

private theorem line11_16:Settled 16 11:=
  ⟨by decide,Route.direct (by decide) 16 11 15666342827704559 ⟨55,18,4⟩
    Proof08.book11_16_cert 63 16 44 (by decide +kernel) (by decide)⟩

private theorem line11_17:Settled 17 11:=
  ⟨by decide,Route.direct (by decide) 16 11 15666342827704559 ⟨55,18,4⟩
    Proof08.book11_16_cert 63 20 35 (by decide +kernel) (by decide)⟩

private theorem line11_18:Settled 18 11:=
  ⟨by decide,Route.exhausted (by decide) 1069 (by rw [Proof07.Prefix.prefix_eq]; decide +kernel) (by unfold Proof07.Stop; decide)⟩

theorem bill11 {b:ℕ} (h₁:11 ≤ 3*b) (h₂:b ≤ lastB 11):Settled b 11:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 18:=h₂
  interval_cases b
  · exact wideP 4 11 (by unfold Budget88; decide)
  · exact line11_5
  · exact line11_6
  · exact line11_7
  · exact line11_8
  · exact line11_9
  · exact line11_10
  · exact line11_11
  · exact line11_12
  · exact line11_13
  · exact line11_14
  · exact line11_15
  · exact line11_16
  · exact line11_17
  · exact line11_18

end
end Koala6979.Solve12
