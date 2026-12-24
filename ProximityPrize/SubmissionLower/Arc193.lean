import ProximityPrize.SubmissionLower.Arc183
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Bank
open Finset
open scoped Classical
theorem sail5_13 : Page 13 5 10701 4665 70666 157 114285617940311650 := by
  refine run_page (i:=213) (x:=721485) (xs:=[
    ⟨321,752732⟩,
    ⟨429,808929⟩,
    ⟨537,874320⟩,
    ⟨645,945231⟩,
    ⟨753,1020222⟩,
    ⟨861,1098498⟩,
    ⟨969,1179521⟩,
    ⟨1078,1263661⟩,
    ⟨1186,1349038⟩,
    ⟨1294,1436136⟩,
    ⟨1402,1524725⟩,
    ⟨1510,1614608⟩,
    ⟨1618,1705617⟩,
    ⟨1726,1797610⟩,
    ⟨1834,1890466⟩,
    ⟨1943,1984951⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_13blk0 : Coverage 13 5 10701 4665 70666 157 114285617940311650 1703923 3212281 :=
  agree (xs:=[
    ⟨10166,223,1798079,304878339945694⟩,
    ⟨10247,216,1924224,316154801694057⟩,
    ⟨10295,209,2030735,325740021680478⟩,
    ⟨10435,209,2149709,336650410231019⟩,
    ⟨10485,202,2269426,347350193189121⟩,
    ⟨10521,195,2384948,357716063681352⟩,
    ⟨10671,196,2508485,369084897758376⟩,
    ⟨10705,189,2634583,380321451489427⟩,
    ⟨10744,183,2759865,391594792957921⟩,
    ⟨10841,181,2885827,403115655970379⟩,
    ⟨10905,177,3015907,414828526115431⟩,
    ⟨10948,172,3148799,426766906287305⟩,
    ⟨11077,172,3281870,439059896767876⟩]) sail5_13 (by decide +kernel)
theorem sailPlan5_13 : Plan 13 5 :=
  assemble sail5_13 sail5_13blk0
end Aster71.Swell.Bank
end
