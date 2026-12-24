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
theorem sail8_6 : Page 6 8 5404 1920 16000 60 11996507126304606 := by
  refine run_page (i:=157) (x:=517141) (xs:=[
    ⟨307,575639⟩,
    ⟨457,669224⟩,
    ⟨607,775079⟩,
    ⟨757,888833⟩,
    ⟨907,1008274⟩,
    ⟨1058,1132772⟩,
    ⟨1208,1259642⟩,
    ⟨1358,1388948⟩,
    ⟨1508,1527258⟩,
    ⟨1658,1668176⟩,
    ⟨1809,1810051⟩,
    ⟨1959,1950997⟩,
    ⟨2109,2091952⟩,
    ⟨2259,2232913⟩,
    ⟨2409,2373880⟩,
    ⟨2560,2515792⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_6blk0 : Coverage 6 8 5404 1920 16000 60 11996507126304606 786426 2386004 :=
  agree (xs:=[
    ⟨4568,76,1351720,15520740356538⟩,
    ⟨4601,71,1530674,16096914689379⟩,
    ⟨4656,71,1666998,16571451989256⟩,
    ⟨4681,69,1779716,16951642122078⟩,
    ⟨4709,68,1878614,17289458189021⟩,
    ⟨4742,68,1963965,17585445638774⟩,
    ⟨4760,67,2040783,17847840480567⟩,
    ⟨4761,65,2106765,18070798577897⟩,
    ⟨4785,65,2171659,18292482275241⟩,
    ⟨4808,65,2233850,18506130496090⟩,
    ⟨4815,64,2288165,18693076115096⟩,
    ⟨4834,64,2340330,18872215375954⟩,
    ⟨4837,63,2386003,19028804040232⟩]) sail8_6 (by decide +kernel)
theorem sail8_6blk13 : Coverage 6 8 5404 1920 16000 60 11996507126304606 2386004 2498441 :=
  agree (xs:=[
    ⟨4838,62,2427461,19172122232138⟩,
    ⟨4868,63,2472445,19325546666466⟩,
    ⟨4842,60,2520306,19479536669306⟩]) sail8_6 (by decide +kernel)
theorem sailPlan8_6 : Plan 6 8 :=
  assemble sail8_6 (Coverage.join sail8_6blk0 sail8_6blk13)
end Aster71.Swell
end
