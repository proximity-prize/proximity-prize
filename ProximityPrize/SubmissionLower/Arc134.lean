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
theorem sail8_7 : Page 7 8 5404 1940 16000 60 11190500092721626 := by
  refine run_page (i:=130) (x:=408394) (xs:=[
    ⟨143,409399⟩,
    ⟨181,419798⟩,
    ⟨243,447413⟩,
    ⟨331,495878⟩,
    ⟨444,566258⟩,
    ⟨582,660102⟩,
    ⟨744,777891⟩,
    ⟨932,921659⟩,
    ⟨1145,1090684⟩,
    ⟨1384,1285422⟩,
    ⟨1647,1507583⟩,
    ⟨1935,1758956⟩,
    ⟨2248,2032167⟩,
    ⟨2586,2327211⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_7blk0 : Coverage 7 8 5404 1940 16000 60 11190500092721626 917497 2592882 :=
  agree (xs:=[
    ⟨4611,75,1471631,16231479072945⟩,
    ⟨4664,72,1663608,16891598425578⟩,
    ⟨4704,70,1812334,17408177594506⟩,
    ⟨4729,68,1930891,17821662187792⟩,
    ⟨4757,67,2033458,18182119501462⟩,
    ⟨4793,67,2127926,18517926066709⟩,
    ⟨4811,66,2208332,18801247681722⟩,
    ⟨4826,65,2283064,19063216213610⟩,
    ⟨4839,64,2354605,19313454449598⟩,
    ⟨4863,64,2420491,19546804603013⟩,
    ⟨4885,64,2480886,19762117533740⟩,
    ⟨4891,63,2537118,19958803390275⟩,
    ⟨4911,63,2592881,20156382773335⟩]) sail8_7 (by decide +kernel)
theorem sail8_7blk13 : Coverage 7 8 5404 1940 16000 60 11190500092721626 2592882 2676601 :=
  agree (xs:=[
    ⟨4914,62,2643287,20333962981598⟩,
    ⟨4926,62,2676600,20454114841282⟩]) sail8_7 (by decide +kernel)
theorem sailPlan8_7 : Plan 7 8 :=
  assemble sail8_7 (Coverage.join sail8_7blk0 sail8_7blk13)
end Aster71.Swell
end
