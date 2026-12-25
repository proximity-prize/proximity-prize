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
theorem sail9_5 : Page .std 5 9 7000 2562 31500 62 46110977028614223 := by
  refine run_page (i:=248) (x:=819952) (xs:=[
    ⟨277,822786⟩,
    ⟨366,851971⟩,
    ⟨515,928326⟩,
    ⟨723,1057194⟩,
    ⟨990,1242621⟩,
    ⟨1317,1493271⟩,
    ⟨1703,1849408⟩,
    ⟨2149,2261405⟩,
    ⟨2654,2728176⟩,
    ⟨3219,3250562⟩,
    ⟨3843,3827595⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail9_5blk0 : Coverage 5 9 7000 2562 31500 62 46110977028614223 655355 2498035 :=
  agree (xs:=[
    ⟨5887,93,1374225,50427305122209⟩,
    ⟨5954,87,1607002,52698958846125⟩,
    ⟨6013,84,1789243,54570903550747⟩,
    ⟨6063,82,1940987,56150046387016⟩,
    ⟨6114,81,2076211,57565164652901⟩,
    ⟨6157,80,2197150,58831874422782⟩,
    ⟨6195,79,2309962,60006470456115⟩,
    ⟨6227,78,2412077,61074292937869⟩,
    ⟨6180,72,2498034,61950923646051⟩]) sail9_5 (by decide +kernel)
theorem sail9_5Plan : ModePlan .std 5 9 :=
  assemble sail9_5 sail9_5blk0
end Aster71.Swell
end
