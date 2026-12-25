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
theorem sail8_10 : Page 10 8 5404 2000 16000 60 13110125741881815 := by
  refine run_page (i:=136) (x:=426380) (xs:=[
    ⟨149,427348⟩,
    ⟨188,437825⟩,
    ⟨253,466604⟩,
    ⟨343,516010⟩,
    ⟨459,588026⟩,
    ⟨601,684306⟩,
    ⟨769,806165⟩,
    ⟨963,954245⟩,
    ⟨1182,1127762⟩,
    ⟨1427,1327127⟩,
    ⟨1698,1558253⟩,
    ⟨1995,1817476⟩,
    ⟨2318,2099410⟩,
    ⟨2666,2403180⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_10blk0 : Coverage 10 8 5404 2000 16000 60 13110125741881815 1310710 3012493 :=
  agree (xs:=[
    ⟨4758,74,1846869,18609567077573⟩,
    ⟨4788,70,2028984,19269246153134⟩,
    ⟨4818,68,2166751,19790809532459⟩,
    ⟨4853,67,2291156,20265086517007⟩,
    ⟨4880,66,2397968,20674532769242⟩,
    ⟨4901,65,2491795,21032790745971⟩,
    ⟨4919,64,2580273,21369145441238⟩,
    ⟨4949,64,2662630,21687209998340⟩,
    ⟨4962,63,2741219,21986011825867⟩,
    ⟨4989,63,2816499,22275897220141⟩,
    ⟨4997,62,2884616,22536241567410⟩,
    ⟨5020,62,2949761,22787394336311⟩,
    ⟨5025,61,3012492,23026022868447⟩]) sail8_10 (by decide +kernel)
theorem sail8_10blk13 : Coverage 10 8 5404 2000 16000 60 13110125741881815 3012493 3211921 :=
  agree (xs:=[
    ⟨5046,61,3072931,23258996262139⟩,
    ⟨5048,60,3129934,23475165931191⟩,
    ⟨5067,60,3185514,23689137508493⟩,
    ⟨5077,60,3211920,23802092653173⟩]) sail8_10 (by decide +kernel)
theorem sailPlan8_10 : Plan 10 8 :=
  assemble sail8_10 (Coverage.join sail8_10blk0 sail8_10blk13)
end Aster71.Swell
end
