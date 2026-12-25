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
theorem sail7_15 : Page 15 7 6485 2630 24000 67 33421664734059008 := by
  refine run_page (i:=188) (x:=585395) (xs:=[
    ⟨203,586372⟩,
    ⟨247,596872⟩,
    ⟨321,627179⟩,
    ⟨424,680801⟩,
    ⟨556,759262⟩,
    ⟨717,864151⟩,
    ⟨908,997713⟩,
    ⟨1129,1161085⟩,
    ⟨1379,1353934⟩,
    ⟨1658,1576103⟩,
    ⟨1966,1843941⟩,
    ⟨2304,2138886⟩,
    ⟨2672,2460052⟩,
    ⟨3068,2805684⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_15blk0 : Coverage 15 7 6485 2630 24000 67 33421664734059008 1966065 3854984 :=
  agree (xs:=[
    ⟨6058,97,2330258,47505006791272⟩,
    ⟨6082,92,2504137,49197150856723⟩,
    ⟨6130,90,2654336,50713281124139⟩,
    ⟨6167,88,2789231,52074576436035⟩,
    ⟨6214,87,2916769,53373297443606⟩,
    ⟨6258,86,3041085,54632595949106⟩,
    ⟨6281,84,3162038,55846639695059⟩,
    ⟨6300,82,3280221,57035113014815⟩,
    ⟨6355,82,3398464,58242508615763⟩,
    ⟨6370,80,3516591,59426473317986⟩,
    ⟨6401,79,3630286,60584749728738⟩,
    ⟨6430,78,3742342,61717217891388⟩,
    ⟨6458,77,3854983,62858336002292⟩]) sail7_15 (by decide +kernel)
theorem sail7_15blk13 : Coverage 15 7 6485 2630 24000 67 33421664734059008 3854984 3925681 :=
  agree (xs:=[
    ⟨6489,77,3925680,63584310105558⟩]) sail7_15 (by decide +kernel)
theorem sailPlan7_15 : Plan 15 7 :=
  assemble sail7_15 (Coverage.join sail7_15blk0 sail7_15blk13)
end Aster71.Swell
end
