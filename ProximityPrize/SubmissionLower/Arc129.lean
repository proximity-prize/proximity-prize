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
theorem sail8_5 : Page 5 8 5404 1900 16000 60 10063824711445104 := by
  refine run_page (i:=127) (x:=398226) (xs:=[
    ⟨140,399313⟩,
    ⟨177,409596⟩,
    ⟨238,436897⟩,
    ⟨324,484375⟩,
    ⟨434,552966⟩,
    ⟨569,644835⟩,
    ⟨729,761267⟩,
    ⟨913,902094⟩,
    ⟨1122,1068054⟩,
    ⟨1355,1257991⟩,
    ⟨1613,1474545⟩,
    ⟨1895,1720684⟩,
    ⟨2202,1988659⟩,
    ⟨2533,2277594⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_5blk0 : Coverage 5 8 5404 1900 16000 60 10063824711445104 655355 2319721 :=
  agree (xs:=[
    ⟨4535,77,1255457,14928303698111⟩,
    ⟨4581,72,1457133,15554434593589⟩,
    ⟨4622,70,1602556,16035407123060⟩,
    ⟨4660,69,1722994,16436840804072⟩,
    ⟨4689,68,1823648,16772368702467⟩,
    ⟨4713,67,1914142,17071999818870⟩,
    ⟨4732,66,1994020,17337818014384⟩,
    ⟨4760,66,2068592,17587692338902⟩,
    ⟨4785,66,2135174,17812228141256⟩,
    ⟨4795,65,2195280,18011021523652⟩,
    ⟨4803,64,2251744,18197400979842⟩,
    ⟨4809,63,2304396,18372422193436⟩,
    ⟨4788,61,2319720,18418611115350⟩]) sail8_5 (by decide +kernel)
theorem sailPlan8_5 : Plan 5 8 :=
  assemble sail8_5 sail8_5blk0
end Aster71.Swell
end
