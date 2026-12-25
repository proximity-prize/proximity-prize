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
theorem sail7_3 : Page .std 3 7 7000 2547 31500 77 24511334158223535 := by
  refine run_page (i:=149) (x:=500926) (xs:=[
    ⟨172,503755⟩,
    ⟨242,530272⟩,
    ⟨358,594747⟩,
    ⟨522,702466⟩,
    ⟨732,856021⟩,
    ⟨988,1058135⟩,
    ⟨1291,1310423⟩,
    ⟨1641,1612306⟩,
    ⟨2038,1968552⟩,
    ⟨2481,2378292⟩,
    ⟨2971,2831518⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_3blk0 : Coverage 3 7 7000 2547 31500 77 24511334158223535 393213 1727323 :=
  agree (xs:=[
    ⟨5735,120,830700,36399886780788⟩,
    ⟨5812,116,978148,37894229849168⟩,
    ⟨5867,113,1091221,39040400745535⟩,
    ⟨5907,110,1186293,40003588730870⟩,
    ⟨5957,110,1266667,40842096868467⟩,
    ⟨5980,107,1341167,41592701909065⟩,
    ⟨6020,107,1407252,42279044210405⟩,
    ⟨6040,105,1468364,42901416457775⟩,
    ⟨6065,104,1525283,43485709313417⟩,
    ⟨6096,104,1577963,44031643113580⟩,
    ⟨6107,102,1628578,44545298345322⟩,
    ⟨6136,102,1678816,45061769355570⟩,
    ⟨6164,102,1727322,45563287984931⟩]) sail7_3 (by decide +kernel)
theorem sail7_3blk13 : Coverage 3 7 7000 2547 31500 77 24511334158223535 1727323 1784311 :=
  agree (xs:=[
    ⟨6189,102,1770630,46015829027158⟩,
    ⟨5941,77,1784310,46052122762877⟩]) sail7_3 (by decide +kernel)
theorem sail7_3Plan : ModePlan .std 3 7 :=
  assemble sail7_3 (Coverage.join sail7_3blk0 sail7_3blk13)
end Aster71.Swell
end
