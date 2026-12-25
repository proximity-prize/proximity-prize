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
theorem sail7_16 : Page 16 7 6485 2695 24000 67 37104831174320657 := by
  refine run_page (i:=196) (x:=610353) (xs:=[
    ⟨212,611366⟩,
    ⟨257,622008⟩,
    ⟨332,652442⟩,
    ⟨437,706722⟩,
    ⟨573,787163⟩,
    ⟨738,894235⟩,
    ⟨933,1030100⟩,
    ⟨1159,1196617⟩,
    ⟨1415,1393541⟩,
    ⟨1701,1623666⟩,
    ⟨2016,1898464⟩,
    ⟨2362,2200375⟩,
    ⟨2738,2528512⟩,
    ⟨3144,2882863⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_16blk0 : Coverage 16 7 6485 2695 24000 67 37104831174320657 2097136 4104121 :=
  agree (xs:=[
    ⟨6146,97,2491828,51693124140834⟩,
    ⟨6160,91,2684581,53675699386773⟩,
    ⟨6217,89,2858303,55548287920418⟩,
    ⟨6265,87,3021672,57308863990668⟩,
    ⟨6305,85,3176041,58970633924680⟩,
    ⟨6339,83,3325014,60572897432801⟩,
    ⟨6368,81,3470374,62136379743443⟩,
    ⟨6434,81,3613997,63707670100295⟩,
    ⟨6457,79,3756832,65239159768406⟩,
    ⟨6499,78,3899854,66788153665778⟩,
    ⟨6516,76,4041775,68307470727124⟩,
    ⟨6543,76,4104120,68991585480389⟩]) sail7_16 (by decide +kernel)
theorem sailPlan7_16 : Plan 16 7 :=
  assemble sail7_16 sail7_16blk0
end Aster71.Swell
end
