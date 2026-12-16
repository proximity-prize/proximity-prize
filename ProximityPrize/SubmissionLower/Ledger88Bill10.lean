import ProximityPrize.SubmissionLower.Ledger88Base
import ProximityPrize.SubmissionLower.State88_10
import ProximityPrize.SubmissionLower.Quota88_132_48

set_option autoImplicit false
-- Elaborate synchronously: async bodies here block on kernel checks, holding a thread each.
set_option Elab.async false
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
private theorem line10_5:Settled 5 10:=
  ⟨by decide,Route.packing (by decide) (by decide) (by decide)
    _ _ (raise_pack Packs.packQ132_48 10100023142883494) (by unfold Available85; decide)
    250 80 9 (by decide +kernel) (by decide) (by decide) (by decide)⟩

private theorem line10_6:Settled 6 10:=
  ⟨by decide,Route.direct (by decide) 6 10 124675819233484200 ⟨94,35,10⟩
    Proof08.book10_6_cert 63 16 56 (by decide +kernel) (by decide)⟩

private theorem line10_7:Settled 7 10:=
  ⟨by decide,Route.direct (by decide) 6 10 124675819233484200 ⟨94,35,10⟩
    Proof08.book10_6_cert 100 20 43 (by decide +kernel) (by decide)⟩

private theorem line10_8:Settled 8 10:=
  ⟨by decide,Route.direct (by decide) 6 10 124675819233484200 ⟨94,35,10⟩
    Proof08.book10_6_cert 63 28 32 (by decide +kernel) (by decide)⟩

private theorem line10_9:Settled 9 10:=
  ⟨by decide,Route.direct (by decide) 6 10 124675819233484200 ⟨94,35,10⟩
    Proof08.book10_6_cert 100 32 27 (by decide +kernel) (by decide)⟩

private theorem line10_10:Settled 10 10:=
  ⟨by decide,Route.direct (by decide) 6 10 124675819233484200 ⟨94,35,10⟩
    Proof08.book10_6_cert 100 36 24 (by decide +kernel) (by decide)⟩

private theorem line10_11:Settled 11 10:=
  ⟨by decide,Route.direct (by decide) 11 10 86238049002980475 ⟨72,33,10⟩
    Proof08.book10_11_cert 32 16 58 (by decide +kernel) (by decide)⟩

private theorem line10_12:Settled 12 10:=
  ⟨by decide,Route.direct (by decide) 11 10 86238049002980475 ⟨72,33,10⟩
    Proof08.book10_11_cert 63 20 45 (by decide +kernel) (by decide)⟩

private theorem line10_13:Settled 13 10:=
  ⟨by decide,Route.direct (by decide) 11 10 86238049002980475 ⟨72,33,10⟩
    Proof08.book10_11_cert 63 28 32 (by decide +kernel) (by decide)⟩

private theorem line10_14:Settled 14 10:=
  ⟨by decide,Route.direct (by decide) 11 10 86238049002980475 ⟨72,33,10⟩
    Proof08.book10_11_cert 100 32 27 (by decide +kernel) (by decide)⟩

private theorem line10_15:Settled 15 10:=
  ⟨by decide,Route.direct (by decide) 15 10 59909955357867521 ⟨60,31,9⟩
    Proof08.book10_15_cert 63 20 45 (by decide +kernel) (by decide)⟩

private theorem line10_16:Settled 16 10:=
  ⟨by decide,Route.direct (by decide) 15 10 59909955357867521 ⟨60,31,9⟩
    Proof08.book10_15_cert 63 28 32 (by decide +kernel) (by decide)⟩

private theorem line10_17:Settled 17 10:=
  ⟨by decide,Route.direct (by decide) 15 10 59909955357867521 ⟨60,31,9⟩
    Proof08.book10_15_cert 100 32 27 (by decide +kernel) (by decide)⟩

private theorem line10_18:Settled 18 10:=
  ⟨by decide,Route.direct (by decide) 18 10 38355120197398913 ⟨51,27,8⟩
    Proof08.book10_18_cert 63 20 45 (by decide +kernel) (by decide)⟩

private theorem line10_19:Settled 19 10:=
  ⟨by decide,Route.direct (by decide) 18 10 38355120197398913 ⟨51,27,8⟩
    Proof08.book10_18_cert 63 28 32 (by decide +kernel) (by decide)⟩

private theorem line10_20:Settled 20 10:=
  ⟨by decide,Route.direct (by decide) 20 10 24707629121392976 ⟨56,22,5⟩
    Proof08.book10_20_cert 63 24 38 (by decide +kernel) (by decide)⟩

private theorem line10_21:Settled 21 10:=
  ⟨by decide,Route.direct (by decide) 20 10 24707629121392976 ⟨56,22,5⟩
    Proof08.book10_20_cert 63 32 28 (by decide +kernel) (by decide)⟩

private theorem line10_22:Settled 22 10:=
  ⟨by decide,Route.direct (by decide) 22 10 14272708828582935 ⟨59,17,4⟩
    Proof08.book10_22_cert 32 24 39 (by decide +kernel) (by decide)⟩

private theorem line10_23:Settled 23 10:=
  ⟨by decide,Route.exhausted (by decide) 1158 (by rw [Proof07.Prefix.prefix_eq]; decide +kernel) (by unfold Proof07.Stop; decide)⟩

theorem bill10 {b:ℕ} (h₁:10 ≤ 3*b) (h₂:b ≤ lastB 10):Settled b 10:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 23:=h₂
  interval_cases b
  · exact wideP 4 10 (by unfold Budget88; decide)
  · exact line10_5
  · exact line10_6
  · exact line10_7
  · exact line10_8
  · exact line10_9
  · exact line10_10
  · exact line10_11
  · exact line10_12
  · exact line10_13
  · exact line10_14
  · exact line10_15
  · exact line10_16
  · exact line10_17
  · exact line10_18
  · exact line10_19
  · exact line10_20
  · exact line10_21
  · exact line10_22
  · exact line10_23

end
end Koala6979.Solve12
