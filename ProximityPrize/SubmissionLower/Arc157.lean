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
theorem sail8_16 : Page 16 8 5404 2178 16000 60 20002231828441689 := by
  refine run_page (i:=175) (x:=537209) (xs:=[
    ⟨189,538173⟩,
    ⟨231,548368⟩,
    ⟨301,577320⟩,
    ⟨398,628179⟩,
    ⟨524,703642⟩,
    ⟨677,804146⟩,
    ⟨858,931740⟩,
    ⟨1067,1087361⟩,
    ⟨1303,1270521⟩,
    ⟨1568,1487524⟩,
    ⟨1860,1742258⟩,
    ⟨2180,2021481⟩,
    ⟨2529,2326053⟩,
    ⟨2904,2653346⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_16blk0 : Coverage 16 8 5404 2178 16000 60 20002231828441689 2097136 4257346 :=
  agree (xs:=[
    ⟨5038,72,2593967,25491553597589⟩,
    ⟨5064,68,2814326,26502743656562⟩,
    ⟨5084,65,2998476,27368280145717⟩,
    ⟨5129,64,3168870,28188808835392⟩,
    ⟨5167,63,3325073,28941919705240⟩,
    ⟨5201,62,3474904,29662892346380⟩,
    ⟨5231,61,3618057,30350230506138⟩,
    ⟨5259,60,3760053,31031070806783⟩,
    ⟨5304,60,3891689,31677579978077⟩,
    ⟨5344,60,4008699,32256715486792⟩,
    ⟨5378,60,4108157,32752214134197⟩,
    ⟨5406,60,4190064,33162461232612⟩,
    ⟨5429,60,4257345,33500904975116⟩]) sail8_16 (by decide +kernel)
theorem sail8_16blk13 : Coverage 16 8 5404 2178 16000 60 20002231828441689 4257346 4282561 :=
  agree (xs:=[
    ⟨5438,60,4282560,33633903096653⟩]) sail8_16 (by decide +kernel)
theorem sailPlan8_16 : Plan 16 8 :=
  assemble sail8_16 (Coverage.join sail8_16blk0 sail8_16blk13)
end Aster71.Swell
end
