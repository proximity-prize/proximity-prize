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
theorem sail6_15 : Page 15 6 8376 3700 31000 118 91364654593160753 := by
  refine run_page (i:=196) (x:=621160) (xs:=[
    ⟨214,622419⟩,
    ⟨268,636559⟩,
    ⟨357,675310⟩,
    ⟨483,743622⟩,
    ⟨643,841816⟩,
    ⟨840,973852⟩,
    ⟨1072,1140317⟩,
    ⟨1341,1343702⟩,
    ⟨1645,1582691⟩,
    ⟨1984,1856833⟩,
    ⟨2360,2167115⟩,
    ⟨2771,2511218⟩,
    ⟨3218,2892060⟩,
    ⟨3700,3312815⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_15blk0 : Coverage 15 6 8376 3700 31000 118 91364654593160753 1966065 3747241 :=
  agree (xs:=[
    ⟨8026,148,2209826,142712178465481⟩,
    ⟨8102,143,2382378,148719459474628⟩,
    ⟨8175,139,2544843,154418893185792⟩,
    ⟨8240,135,2706368,160072215841336⟩,
    ⟨8299,131,2869572,165775892243971⟩,
    ⟨8351,127,3033218,171499877447298⟩,
    ⟨8416,124,3199941,177363023851562⟩,
    ⟨8476,121,3367550,183261159504067⟩,
    ⟨8532,118,3537612,189238987292253⟩,
    ⟨8643,118,3704056,195249431409156⟩,
    ⟨8672,118,3747240,196837445351970⟩]) sail6_15 (by decide +kernel)
theorem sailPlan6_15 : Plan 15 6 :=
  assemble sail6_15 sail6_15blk0
end Aster71.Swell
end
