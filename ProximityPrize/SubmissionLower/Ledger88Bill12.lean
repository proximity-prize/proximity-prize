import ProximityPrize.SubmissionLower.Ledger88Base
import ProximityPrize.SubmissionLower.State88_12
import ProximityPrize.SubmissionLower.Quota88_125_42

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
private theorem line12_5:Settled 5 12:=
  ⟨by decide,Route.packing (by decide) (by decide) (by decide)
    _ _ (raise_pack Packs.packQ125_42 365383180728094214) (by unfold Available85; decide)
    200 120 8 (by decide +kernel) (by decide) (by decide) (by decide)⟩

private theorem line12_6:Settled 6 12:=
  ⟨by decide,Route.direct (by decide) 6 12 43807491453880775 ⟨107,21,6⟩
    Proof08.book12_6_cert 63 36 31 (by decide +kernel) (by decide)⟩

private theorem line12_7:Settled 7 12:=
  ⟨by decide,Route.direct (by decide) 6 12 43807491453880775 ⟨107,21,6⟩
    Proof08.book12_6_cert 63 42 27 (by decide +kernel) (by decide)⟩

private theorem line12_8:Settled 8 12:=
  ⟨by decide,Route.direct (by decide) 6 12 43807491453880775 ⟨107,21,6⟩
    Proof08.book12_6_cert 100 42 26 (by decide +kernel) (by decide)⟩

private theorem line12_9:Settled 9 12:=
  ⟨by decide,Route.exhausted (by decide) 993 (by rw [Proof07.Prefix.prefix_eq]; decide +kernel) (by unfold Proof07.Stop; decide)⟩

private theorem line12_10:Settled 10 12:=
  ⟨by decide,Route.exhausted (by decide) 993 (by rw [Proof07.Prefix.prefix_eq]; decide +kernel) (by unfold Proof07.Stop; decide)⟩

theorem bill12 {b:ℕ} (h₁:12 ≤ 3*b) (h₂:b ≤ lastB 12):Settled b 12:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 10:=h₂
  interval_cases b
  · exact wideP 4 12 (by unfold Budget88; decide)
  · exact line12_5
  · exact line12_6
  · exact line12_7
  · exact line12_8
  · exact line12_9
  · exact line12_10

end
end Koala6979.Solve12
