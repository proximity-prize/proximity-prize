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
theorem sail7_20 : Page 20 7 6485 3002 24000 67 58287092801465847 := by
  refine run_page (i:=231) (x:=714092) (xs:=[
    ⟨248,715105⟩,
    ⟨298,726380⟩,
    ⟨382,759576⟩,
    ⟨499,819075⟩,
    ⟨649,906661⟩,
    ⟨832,1024055⟩,
    ⟨1049,1173691⟩,
    ⟨1300,1356943⟩,
    ⟨1583,1572910⟩,
    ⟨1900,1847550⟩,
    ⟨2251,2153667⟩,
    ⟨2635,2488670⟩,
    ⟨3052,2852537⟩,
    ⟨3502,3245251⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_20blk0 : Coverage 20 7 6485 3002 24000 67 58287092801465847 2621420 4817881 :=
  agree (xs:=[
    ⟨6503,96,3180143,74587810925796⟩,
    ⟨6527,88,3518375,79171479774453⟩,
    ⟨6596,84,3831026,83612015262105⟩,
    ⟨6647,80,4134903,87914627285534⟩,
    ⟨6734,78,4437293,92270871334533⟩,
    ⟨6788,75,4741105,96591889158996⟩,
    ⟨6821,75,4817880,97735789469520⟩]) sail7_20 (by decide +kernel)
theorem sailPlan7_20 : Plan 20 7 :=
  assemble sail7_20 sail7_20blk0
end Aster71.Swell
end
