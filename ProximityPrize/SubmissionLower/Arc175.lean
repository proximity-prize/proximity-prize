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
theorem sail9_17 : Page 17 9 5966 2305 16830 35 35282478187019253 := by
  refine run_page (i:=228) (x:=688359) (xs:=[
    ⟨245,689380⟩,
    ⟨294,700391⟩,
    ⟨377,733129⟩,
    ⟨492,791710⟩,
    ⟨640,897637⟩,
    ⟨822,1052173⟩,
    ⟨1036,1236232⟩,
    ⟨1283,1450024⟩,
    ⟨1563,1693194⟩,
    ⟨1876,1965534⟩,
    ⟨2222,2266923⟩,
    ⟨2601,2597284⟩,
    ⟨3013,2956568⟩,
    ⟨3457,3343872⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_17blk0 : Coverage 17 9 5966 2305 16830 35 35282478187019253 2228207 4504437 :=
  agree (xs:=[
    ⟨5493,69,2816586,38380691407571⟩,
    ⟨5514,65,3046936,39778054250514⟩,
    ⟨5564,64,3231802,40961793787006⟩,
    ⟨5585,62,3395383,41988945354121⟩,
    ⟨5618,61,3545887,42946737248274⟩,
    ⟨5646,60,3686700,43842113564034⟩,
    ⟨5669,59,3817336,44675035865088⟩,
    ⟨5711,59,3942244,45478728417231⟩,
    ⟨5729,58,4064304,46252718251471⟩,
    ⟨5743,57,4178267,46977971376888⟩,
    ⟨5779,57,4289023,47690606011658⟩,
    ⟨5790,56,4399536,48390587197852⟩,
    ⟨5798,55,4504436,49058708830583⟩]) sail9_17 (by decide +kernel)
theorem sail9_17blk13 : Coverage 17 9 5966 2305 16830 35 35282478187019253 4504437 4639441 :=
  agree (xs:=[
    ⟨5830,55,4606402,49713422883634⟩,
    ⟨5841,55,4639440,49939719503474⟩]) sail9_17 (by decide +kernel)
theorem sailPlan9_17 : Plan 17 9 :=
  assemble sail9_17 (Coverage.join sail9_17blk0 sail9_17blk13)
end Aster71.Swell
end
