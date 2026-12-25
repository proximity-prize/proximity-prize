import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail6_16 : Page 16 6 18676 8400 82945 232 2850882123315894653 := by
  refine run_page (i:=618) (x:=2027806) (xs:=[
    ⟨632,2028087⟩,
    ⟨673,2032004⟩,
    ⟨740,2046016⟩,
    ⟨835,2076807⟩,
    ⟨956,2127719⟩,
    ⟨1105,2201590⟩,
    ⟨1281,2299062⟩,
    ⟨1483,2420264⟩,
    ⟨1713,2567183⟩,
    ⟨1970,2740102⟩,
    ⟨2253,2939180⟩,
    ⟨2564,3166636⟩,
    ⟨2902,3422447⟩,
    ⟨3267,3707101⟩,
    ⟨3658,4020083⟩,
    ⟨4077,4363117⟩,
    ⟨4523,4735387⟩,
    ⟨4996,5136758⟩,
    ⟨5496,5572895⟩,
    ⟨6023,6064793⟩,
    ⟨6577,6581958⟩,
    ⟨7158,7124381⟩,
    ⟨7766,7692055⟩,
    ⟨8400,8284039⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail6_16blk0 : Coverage 16 6 18676 8400 82945 232 2850882123315894653 2097136 3925263 :=
  agree (xs:=[
    ⟨17732,319,2196473,3647241174502603⟩,
    ⟨18050,322,2351292,3790963180203215⟩,
    ⟨18199,312,2512861,3936869565289803⟩,
    ⟨18349,303,2676694,4085304987773918⟩,
    ⟨18488,294,2843870,4236655972144205⟩,
    ⟨18634,286,3015226,4392116595669029⟩,
    ⟨18788,279,3189922,4551091524910862⟩,
    ⟨18916,271,3369098,4713454096711560⟩,
    ⟨19075,265,3552811,4880828560627919⟩,
    ⟨19208,258,3741735,5052356610621521⟩,
    ⟨19341,252,3925262,5219370888121019⟩]) sail6_16 (by decide +kernel)

theorem sailPlan6_16 : Plan 16 6 :=
  assemble sail6_16 sail6_16blk0

end Aster71.Swell
end
