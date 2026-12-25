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
theorem sail7_4 : Page .std 4 7 7000 2564 31500 77 25747705487518180 := by
  refine run_page (i:=152) (x:=509633) (xs:=[
    ⟨175,512464⟩,
    ⟨245,538788⟩,
    ⟨363,604170⟩,
    ⟨527,711660⟩,
    ⟨738,865600⟩,
    ⟨996,1068911⟩,
    ⟨1301,1322499⟩,
    ⟨1653,1625778⟩,
    ⟨2052,1984309⟩,
    ⟨2498,2396820⟩,
    ⟨2991,2852819⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_4blk0 : Coverage 4 7 7000 2564 31500 77 25747705487518180 524284 1811462 :=
  agree (xs:=[
    ⟨5788,121,901667,37603711680966⟩,
    ⟨5854,114,1062289,39198250041899⟩,
    ⟨5908,111,1178041,40398908206856⟩,
    ⟨5966,111,1270443,41382033823434⟩,
    ⟨5996,108,1355822,42257313783029⟩,
    ⟨6040,108,1427849,43022665971596⟩,
    ⟨6056,105,1496534,43725379426552⟩,
    ⟨6093,105,1558816,44383397707092⟩,
    ⟨6116,104,1613198,44956313879884⟩,
    ⟨6128,102,1666230,45502389405134⟩,
    ⟨6158,102,1718200,46049034378461⟩,
    ⟨6185,102,1764973,46543661538001⟩,
    ⟨6191,100,1811461,47022316953949⟩]) sail7_4 (by decide +kernel)
theorem sail7_4blk13 : Coverage 4 7 7000 2564 31500 77 25747705487518180 1811462 1962742 :=
  agree (xs:=[
    ⟨6217,100,1857394,47503254497521⟩,
    ⟨6242,100,1901560,47967826276926⟩,
    ⟨6265,100,1942193,48399543723464⟩,
    ⟨6018,77,1962741,48512549885167⟩]) sail7_4 (by decide +kernel)
theorem sail7_4Plan : ModePlan .std 4 7 :=
  assemble sail7_4 (Coverage.join sail7_4blk0 sail7_4blk13)
end Aster71.Swell
end
