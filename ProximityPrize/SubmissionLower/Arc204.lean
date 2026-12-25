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
theorem sail5_18 : Page .std 18 5 9000 4628 58500 108 103900971286460483 := by
  refine run_page (i:=179) (x:=602924) (xs:=[
    ⟨193,603819⟩,
    ⟨236,614767⟩,
    ⟨309,646919⟩,
    ⟨410,703160⟩,
    ⟨540,785415⟩,
    ⟨699,895399⟩,
    ⟨887,1034803⟩,
    ⟨1104,1204788⟩,
    ⟨1349,1404986⟩,
    ⟨1624,1636942⟩,
    ⟨1928,1899434⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail5_18blk0 : Coverage 18 5 9000 4628 58500 108 103900971286460483 2359278 4103914 :=
  agree (xs:=[
    ⟨9516,177,2878016,291705253868379⟩,
    ⟨9562,159,3258420,316683429290371⟩,
    ⟨9710,150,3630339,342353770308851⟩,
    ⟨9756,138,4006888,367750486987472⟩,
    ⟨9134,108,4103913,373442659211335⟩]) sail5_18 (by decide +kernel)
theorem sail5_18Plan : ModePlan .std 18 5 :=
  assemble sail5_18 sail5_18blk0
end Aster71.Swell
end
