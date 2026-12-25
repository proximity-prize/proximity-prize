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
theorem sail7_16 : Page 16 7 6485 2695 24000 67 37806429115735693 := by
  refine run_page (i:=205) (x:=638682) (xs:=[
    ⟨230,641082⟩,
    ⟨303,663826⟩,
    ⟨424,722429⟩,
    ⟨594,822230⟩,
    ⟨813,966684⟩,
    ⟨1080,1158216⟩,
    ⟨1396,1399267⟩,
    ⟨1760,1698432⟩,
    ⟨2173,2061190⟩,
    ⟨2634,2466222⟩,
    ⟨3144,2914377⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_16blk0 : Coverage 16 7 6485 2695 24000 67 37806429115735693 2097136 4104351 :=
  agree (xs:=[
    ⟨6150,97,2499728,51775281048241⟩,
    ⟨6181,92,2696153,53818209423752⟩,
    ⟨6224,89,2872864,55701374804008⟩,
    ⟨6273,87,3038597,57486240333199⟩,
    ⟨6315,85,3197514,59197067663110⟩,
    ⟨6351,83,3351252,60850206994937⟩,
    ⟨6381,81,3499432,62442807139775⟩,
    ⟨6448,81,3645239,64044214697867⟩,
    ⟨6471,79,3788858,65582200743172⟩,
    ⟨6514,78,3934549,67158954548660⟩,
    ⟨6532,76,4079692,68711175442726⟩,
    ⟨6543,76,4104350,68991585480389⟩]) sail7_16 (by decide +kernel)
theorem sailPlan7_16 : Plan 16 7 :=
  assemble sail7_16 sail7_16blk0
end Aster71.Swell
end
