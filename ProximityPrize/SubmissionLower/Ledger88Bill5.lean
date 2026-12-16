import ProximityPrize.SubmissionLower.Ledger88Base
import ProximityPrize.SubmissionLower.State88_5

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
private theorem line5_30:Settled 30 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 100 36 28 (by decide +kernel) (by decide)⟩

private theorem line5_31:Settled 31 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 32 48 21 (by decide +kernel) (by decide)⟩

private theorem line5_32:Settled 32 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 63 56 17 (by decide +kernel) (by decide)⟩

private theorem line5_33:Settled 33 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 150 56 15 (by decide +kernel) (by decide)⟩

private theorem line5_34:Settled 34 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 63 65 14 (by decide +kernel) (by decide)⟩

private theorem line5_35:Settled 35 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 150 65 12 (by decide +kernel) (by decide)⟩

private theorem line5_36:Settled 36 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 100 80 10 (by decide +kernel) (by decide)⟩

private theorem line5_37:Settled 37 5:=
  ⟨by decide,Route.direct (by decide) 30 5 211661265264679318 ⟨76,49,15⟩
    Proof08.book5_30_cert 150 80 9 (by decide +kernel) (by decide)⟩

private theorem line5_38:Settled 38 5:=
  ⟨by decide,Route.direct (by decide) 38 5 210525428391569106 ⟨144,37,11⟩
    Proof08.book5_38_cert 63 56 14 (by decide +kernel) (by decide)⟩

theorem bill5 {b:ℕ} (h₁:5 ≤ 3*b) (h₂:b ≤ lastB 5):Settled b 5:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 38:=h₂
  interval_cases b
  · exact wideP 2 5 (by unfold Budget88; decide)
  · exact wideP 3 5 (by unfold Budget88; decide)
  · exact wideP 4 5 (by unfold Budget88; decide)
  · exact wideP 5 5 (by unfold Budget88; decide)
  · exact wideP 6 5 (by unfold Budget88; decide)
  · exact wideP 7 5 (by unfold Budget88; decide)
  · exact wideP 8 5 (by unfold Budget88; decide)
  · exact wideP 9 5 (by unfold Budget88; decide)
  · exact wideP 10 5 (by unfold Budget88; decide)
  · exact wideP 11 5 (by unfold Budget88; decide)
  · exact wideP 12 5 (by unfold Budget88; decide)
  · exact wideP 13 5 (by unfold Budget88; decide)
  · exact wideP 14 5 (by unfold Budget88; decide)
  · exact wideP 15 5 (by unfold Budget88; decide)
  · exact wideP 16 5 (by unfold Budget88; decide)
  · exact wideP 17 5 (by unfold Budget88; decide)
  · exact wideP 18 5 (by unfold Budget88; decide)
  · exact wideP 19 5 (by unfold Budget88; decide)
  · exact wideP 20 5 (by unfold Budget88; decide)
  · exact wideP 21 5 (by unfold Budget88; decide)
  · exact wideP 22 5 (by unfold Budget88; decide)
  · exact wideP 23 5 (by unfold Budget88; decide)
  · exact wideP 24 5 (by unfold Budget88; decide)
  · exact wideP 25 5 (by unfold Budget88; decide)
  · exact wideP 26 5 (by unfold Budget88; decide)
  · exact wideP 27 5 (by unfold Budget88; decide)
  · exact wideP 28 5 (by unfold Budget88; decide)
  · exact wideP 29 5 (by unfold Budget88; decide)
  · exact line5_30
  · exact line5_31
  · exact line5_32
  · exact line5_33
  · exact line5_34
  · exact line5_35
  · exact line5_36
  · exact line5_37
  · exact line5_38

end
end Koala6979.Solve12
