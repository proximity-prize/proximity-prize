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
theorem sail8_14 : Page .std 14 8 7000 2731 31500 77 54433180191504562 := by
  refine run_page (i:=252) (x:=825462) (xs:=[
    ⟨280,828092⟩,
    ⟨364,854638⟩,
    ⟨504,924658⟩,
    ⟨700,1044077⟩,
    ⟨952,1216700⟩,
    ⟨1260,1446308⟩,
    ⟨1624,1735303⟩,
    ⟨2044,2111993⟩,
    ⟨2520,2551931⟩,
    ⟨3052,3043784⟩,
    ⟨3641,3588433⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_14blk0 : Coverage 14 8 7000 2731 31500 77 54433180191504562 1834994 3661998 :=
  agree (xs:=[
    ⟨6371,94,2280737,63312324095428⟩,
    ⟨6408,90,2455620,65399035897293⟩,
    ⟨6452,88,2600080,67175578147946⟩,
    ⟨6486,86,2730672,68778292185243⟩,
    ⟨6512,84,2850616,70251722697191⟩,
    ⟨6551,83,2967959,71702802288043⟩,
    ⟨6584,82,3075231,73037199992716⟩,
    ⟨6615,81,3180767,74339720973122⟩,
    ⟨6623,79,3279313,75554822630718⟩,
    ⟨6667,79,3377450,76778096823320⟩,
    ⟨6691,78,3475009,77981653607764⟩,
    ⟨6733,78,3569871,79169186970499⟩,
    ⟨6753,77,3661997,80311602935599⟩]) sail8_14 (by decide +kernel)
theorem sail8_14blk13 : Coverage 14 8 7000 2731 31500 77 54433180191504562 3661998 3925483 :=
  agree (xs:=[
    ⟨6791,77,3748925,81403119738329⟩,
    ⟨6826,77,3828990,82413746628468⟩,
    ⟨6857,77,3899905,83318303701175⟩,
    ⟨6869,77,3925482,83670223228694⟩]) sail8_14 (by decide +kernel)
theorem sail8_14Plan : ModePlan .std 14 8 :=
  assemble sail8_14 (Coverage.join sail8_14blk0 sail8_14blk13)
end Aster71.Swell
end
