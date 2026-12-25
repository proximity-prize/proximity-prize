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
theorem sail8_17 : Page .std 17 8 7000 2838 31500 77 66559986140417776 := by
  refine run_page (i:=280) (x:=912468) (xs:=[
    ⟨308,914872⟩,
    ⟨395,941005⟩,
    ⟨540,1011587⟩,
    ⟨743,1133087⟩,
    ⟨1003,1308572⟩,
    ⟨1322,1543259⟩,
    ⟨1698,1840601⟩,
    ⟨2133,2242200⟩,
    ⟨2625,2696790⟩,
    ⟨3175,3205188⟩,
    ⟨3784,3768261⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_17blk0 : Coverage 17 8 7000 2838 31500 77 66559986140417776 2228207 4355600 :=
  agree (xs:=[
    ⟨6555,92,2688056,73916419044750⟩,
    ⟨6593,88,2887181,76558599585191⟩,
    ⟨6632,85,3070465,79027064108564⟩,
    ⟨6675,83,3236038,81290547190812⟩,
    ⟨6709,81,3390105,83394968988273⟩,
    ⟨6758,80,3540482,85462725493235⟩,
    ⟨6782,78,3685521,87437910463514⟩,
    ⟨6822,77,3824881,89358852899057⟩,
    ⟨6882,77,3962136,91264844431607⟩,
    ⟨6936,77,4085665,93005020991489⟩,
    ⟨6983,77,4193181,94532897914715⟩,
    ⟨7022,77,4282397,95807999977303⟩,
    ⟨7054,77,4355599,96859092617331⟩]) sail8_17 (by decide +kernel)
theorem sail8_17blk13 : Coverage 17 8 7000 2838 31500 77 66559986140417776 4355600 4460776 :=
  agree (xs:=[
    ⟨7080,77,4415076,97716281282243⟩,
    ⟨7100,77,4460775,98377571317478⟩]) sail8_17 (by decide +kernel)
theorem sail8_17Plan : ModePlan .std 17 8 :=
  assemble sail8_17 (Coverage.join sail8_17blk0 sail8_17blk13)
end Aster71.Swell
end
