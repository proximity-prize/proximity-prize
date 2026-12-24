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
theorem sail7_18 : Page 18 7 6485 2839 24000 67 52947077068744862 := by
  refine run_page (i:=263) (x:=852197) (xs:=[
    ⟨453,917432⟩,
    ⟨644,1028391⟩,
    ⟨834,1154846⟩,
    ⟨1025,1292167⟩,
    ⟨1215,1436254⟩,
    ⟨1406,1586927⟩,
    ⟨1596,1764761⟩,
    ⟨1787,1943802⟩,
    ⟨1978,2122958⟩,
    ⟨2168,2301254⟩,
    ⟨2359,2480546⟩,
    ⟨2549,2658941⟩,
    ⟨2740,2838309⟩,
    ⟨2930,3016763⟩,
    ⟨3121,3196176⟩,
    ⟨3312,3375606⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_18blk0 : Coverage 18 7 6485 2839 24000 67 52947077068744862 2359278 4461501 :=
  agree (xs:=[
    ⟨6298,97,2772532,61043328871490⟩,
    ⟨6342,92,3008573,63869783497040⟩,
    ⟨6363,87,3224795,66471197655847⟩,
    ⟨6428,85,3435775,69086002113539⟩,
    ⟨6486,83,3641929,71639733909735⟩,
    ⟨6516,80,3844667,74126483881014⟩,
    ⟨6562,78,4047114,76624992480792⟩,
    ⟨6604,76,4250806,79138382674201⟩,
    ⟨6613,73,4446762,81557862375823⟩,
    ⟨6554,67,4688465,84281042981352⟩]) sail7_18 (by decide +kernel)
theorem sailPlan7_18 : Plan 18 7 :=
  assemble sail7_18 sail7_18blk0
end Aster71.Swell
end
