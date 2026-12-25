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
theorem sail8_19 : Page 19 8 5404 2310 16000 60 25875648761678146 := by
  refine run_page (i:=194) (x:=593869) (xs:=[
    ⟨209,594790⟩,
    ⟨253,604988⟩,
    ⟨327,634805⟩,
    ⟨430,687973⟩,
    ⟨563,766723⟩,
    ⟨725,872106⟩,
    ⟨916,1005586⟩,
    ⟨1137,1168893⟩,
    ⟨1387,1361681⟩,
    ⟨1667,1599477⟩,
    ⟨1976,1868985⟩,
    ⟨2315,2164745⟩,
    ⟨2683,2485866⟩,
    ⟨3080,2832334⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_19blk0 : Coverage 19 8 5404 2310 16000 60 25875648761678146 2490349 4817881 :=
  agree (xs:=[
    ⟨5206,71,3052473,31303551394637⟩,
    ⟨5243,67,3331909,32815374144236⟩,
    ⟨5276,64,3578469,34172760268284⟩,
    ⟨5318,62,3812535,35478191793871⟩,
    ⟨5374,61,4035963,36740920588891⟩,
    ⟨5425,60,4252090,37963460889433⟩,
    ⟨5489,60,4439306,39056545529657⟩,
    ⟨5542,60,4594344,39970415554342⟩,
    ⟨5584,60,4717204,40700022389824⟩,
    ⟨5615,60,4807887,41243038876524⟩,
    ⟨5619,60,4817880,41313720005582⟩]) sail8_19 (by decide +kernel)
theorem sailPlan8_19 : Plan 19 8 :=
  assemble sail8_19 sail8_19blk0
end Aster71.Swell
end
