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
theorem sail8_17 : Page 17 8 5404 2218 16000 60 22120312296468969 := by
  refine run_page (i:=189) (x:=583045) (xs:=[
    ⟨212,585137⟩,
    ⟨281,606569⟩,
    ⟨395,662030⟩,
    ⟨556,757182⟩,
    ⟨761,893412⟩,
    ⟨1013,1075486⟩,
    ⟨1310,1303473⟩,
    ⟨1654,1592825⟩,
    ⟨2042,1933597⟩,
    ⟨2477,2315764⟩,
    ⟨2957,2737540⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_17blk0 : Coverage 17 8 5404 2218 16000 60 22120312296468969 2228207 4461251 :=
  agree (xs:=[
    ⟨5086,71,2752129,27226464463769⟩,
    ⟨5114,67,2990285,28385071581545⟩,
    ⟨5156,65,3195895,29414615956656⟩,
    ⟨5187,63,3383684,30353612947383⟩,
    ⟨5232,62,3565609,31272134601415⟩,
    ⟨5271,61,3736134,32135489389345⟩,
    ⟨5306,60,3900548,32966853100924⟩,
    ⟨5359,60,4055595,33765479668248⟩,
    ⟨5404,60,4187239,34454266155130⟩,
    ⟨5441,60,4295479,35025338502823⟩,
    ⟨5471,60,4383241,35490959591145⟩,
    ⟨5494,60,4450525,35849478160118⟩,
    ⟨5498,60,4461250,35911964256652⟩]) sail8_17 (by decide +kernel)
theorem sailPlan8_17 : Plan 17 8 :=
  assemble sail8_17 sail8_17blk0
end Aster71.Swell
end
