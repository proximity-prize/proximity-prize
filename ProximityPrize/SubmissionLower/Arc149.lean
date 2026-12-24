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
theorem sail8_14 : Page 14 8 5404 2106 16000 60 19411594926664605 := by
  refine run_page (i:=197) (x:=636769) (xs:=[
    ⟨360,696588⟩,
    ⟨523,794931⟩,
    ⟨686,906910⟩,
    ⟨849,1027586⟩,
    ⟨1012,1154598⟩,
    ⟨1176,1287232⟩,
    ⟨1339,1422893⟩,
    ⟨1502,1575838⟩,
    ⟨1665,1728846⟩,
    ⟨1828,1881897⟩,
    ⟨1992,2035920⟩,
    ⟨2155,2189026⟩,
    ⟨2318,2342151⟩,
    ⟨2481,2495290⟩,
    ⟨2644,2648440⟩,
    ⟨2808,2802539⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_14blk0 : Coverage 14 8 5404 2106 16000 60 19411594926664605 1834994 3643364 :=
  agree (xs:=[
    ⟨4911,72,2281265,22415887690845⟩,
    ⟨4928,68,2460228,23167843887437⟩,
    ⟨4970,67,2607330,23816739186573⟩,
    ⟨5004,66,2737514,24389194855556⟩,
    ⟨5015,64,2853404,24892947497014⟩,
    ⟨5057,64,2968717,25401562923039⟩,
    ⟨5059,62,3070132,25844365882189⟩,
    ⟨5095,62,3172109,26293577478211⟩,
    ⟨5112,61,3272969,26734424822351⟩,
    ⟨5125,60,3365433,27142452856251⟩,
    ⟨5158,60,3461977,27565993799424⟩,
    ⟨5190,60,3555596,27981128048378⟩,
    ⟨5220,60,3643363,28373956609577⟩]) sail8_14 (by decide +kernel)
theorem sail8_14blk13 : Coverage 14 8 5404 2106 16000 60 19411594926664605 3643364 3926121 :=
  agree (xs:=[
    ⟨5247,60,3722353,28729430269220⟩,
    ⟨5270,60,3789642,29033662224658⟩,
    ⟨5290,60,3848153,29299261204853⟩,
    ⟨5307,60,3897888,29525779356270⟩,
    ⟨5321,60,3938846,29712842294465⟩]) sail8_14 (by decide +kernel)
theorem sailPlan8_14 : Plan 14 8 :=
  assemble sail8_14 (Coverage.join sail8_14blk0 sail8_14blk13)
end Aster71.Swell
end
