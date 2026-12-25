import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail8_20 : Page .std 20 8 7000 3027 31500 77 88111496506969234 := by
  refine run_page (i:=312) (x:=1014325) (xs:=[
    ⟨342,1016726⟩,
    ⟨435,1043817⟩,
    ⟨588,1116917⟩,
    ⟨804,1244559⟩,
    ⟨1081,1429637⟩,
    ⟨1419,1676073⟩,
    ⟨1820,2015964⟩,
    ⟨2281,2441339⟩,
    ⟨2804,2924417⟩,
    ⟨3389,3465058⟩,
    ⟨4036,4063186⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_20blk0 : Coverage 20 8 7000 3027 31500 77 88111496506969234 2621420 4996069 :=
  agree (xs:=[
    ⟨6739,90,3113280,91168138675331⟩,
    ⟨6806,86,3396009,95703091038140⟩,
    ⟨6885,84,3642866,99737114801485⟩,
    ⟨6910,80,3880170,103510900584578⟩,
    ⟨6991,79,4109926,107287136306563⟩,
    ⟨7044,77,4337764,110984446575735⟩,
    ⟨7135,77,4545934,114478723710125⟩,
    ⟨7211,77,4719790,117444918880958⟩,
    ⟨7272,77,4859332,119845208728435⟩,
    ⟨7320,77,4969136,121745845779643⟩,
    ⟨7332,77,4996068,122222608714825⟩]) sail8_20 (by decide +kernel)
theorem sail8_20Plan : ModePlan .std 20 8 :=
  assemble sail8_20 sail8_20blk0
end Aster71.Swell
end
