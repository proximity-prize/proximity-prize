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
theorem sail8_16 : Page 16 8 5404 2178 16000 60 22775627047005469 := by
  refine run_page (i:=215) (x:=689053) (xs:=[
    ⟨383,749360⟩,
    ⟨551,849365⟩,
    ⟨719,963551⟩,
    ⟨887,1086742⟩,
    ⟨1055,1216515⟩,
    ⟨1223,1351307⟩,
    ⟨1391,1498768⟩,
    ⟨1559,1656331⟩,
    ⟨1727,1813974⟩,
    ⟨1895,1971674⟩,
    ⟨2063,2129415⟩,
    ⟨2231,2287186⟩,
    ⟨2399,2444981⟩,
    ⟨2567,2602794⟩,
    ⟨2735,2760622⟩,
    ⟨2904,2919401⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_16blk0 : Coverage 16 8 5404 2178 16000 60 22775627047005469 2097136 4153786 :=
  agree (xs:=[
    ⟨5015,72,2539100,25208386677864⟩,
    ⟨5036,68,2743355,26145983779354⟩,
    ⟨5048,65,2902655,26897735464118⟩,
    ⟨5107,65,3062187,27671405574084⟩,
    ⟨5145,64,3214357,28402306930490⟩,
    ⟨5157,62,3351897,29057427488602⟩,
    ⟨5185,61,3487319,29706184214199⟩,
    ⟨5231,61,3619725,30350230506138⟩,
    ⟨5255,60,3750055,30973864254791⟩,
    ⟨5297,60,3872930,31576660153705⟩,
    ⟨5334,60,3981176,32111543020785⟩,
    ⟨5366,60,4074794,32576996781877⟩,
    ⟨5393,60,4153785,32971745742725⟩]) sail8_16 (by decide +kernel)
theorem sail8_16blk13 : Coverage 16 8 5404 2178 16000 60 22775627047005469 4153786 4283041 :=
  agree (xs:=[
    ⟨5415,60,4218147,33294740601611⟩,
    ⟨5433,60,4270808,33559897242360⟩,
    ⟨5447,60,4311766,33767990893629⟩]) sail8_16 (by decide +kernel)
theorem sailPlan8_16 : Plan 16 8 :=
  assemble sail8_16 (Coverage.join sail8_16blk0 sail8_16blk13)
end Aster71.Swell
end
