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
theorem sail6_14 : Page 14 6 9611 4133 46160 128 165189800191315268 := by
  refine run_page (i:=302) (x:=999387) (xs:=[
    ⟨541,1085199⟩,
    ⟨780,1227144⟩,
    ⟨1020,1389385⟩,
    ⟨1259,1563501⟩,
    ⟨1499,1747664⟩,
    ⟨1738,1938218⟩,
    ⟨1978,2135206⟩,
    ⟨2217,2335823⟩,
    ⟨2456,2539995⟩,
    ⟨2696,2747913⟩,
    ⟨2935,2957311⟩,
    ⟨3175,3177860⟩,
    ⟨3414,3402432⟩,
    ⟨3654,3627958⟩,
    ⟨3893,3852554⟩,
    ⟨4133,4078099⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_14blk0 : Coverage 14 6 9611 4133 46160 128 165189800191315268 1834994 3472493 :=
  agree (xs:=[
    ⟨8998,171,1975530,220423128916685⟩,
    ⟨9057,166,2099145,227371533461247⟩,
    ⟨9097,161,2209460,233595100666442⟩,
    ⟨9207,161,2330637,240567903494493⟩,
    ⟨9249,156,2454111,247499878298670⟩,
    ⟨9338,155,2571960,254306932092017⟩,
    ⟨9402,152,2697969,261430385273174⟩,
    ⟨9430,147,2824481,268534990025643⟩,
    ⟨9446,142,2944863,275344780088129⟩,
    ⟨9513,140,3072107,282560956459828⟩,
    ⟨9578,138,3200444,289881401783341⟩,
    ⟨9665,137,3336487,297626146293358⟩,
    ⟨9711,134,3472492,305356123279760⟩]) sail6_14 (by decide +kernel)
theorem sail6_14blk13 : Coverage 14 6 9611 4133 46160 128 165189800191315268 3472493 3569201 :=
  agree (xs:=[
    ⟨9712,129,3609245,313042846250733⟩]) sail6_14 (by decide +kernel)
theorem sailPlan6_14 : Plan 14 6 :=
  assemble sail6_14 (Coverage.join sail6_14blk0 sail6_14blk13)
end Aster71.Swell.Bank
end
