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
theorem sail6_14_LM : Page .u6LinMix 14 6 10000 4178 60000 110 97325598686542124 := by
  refine run_page (i:=198) (x:=663099) (xs:=[
    ⟨213,664063⟩,
    ⟨260,675926⟩,
    ⟨338,709995⟩,
    ⟨448,770898⟩,
    ⟨588,859130⟩,
    ⟨760,977698⟩,
    ⟨963,1127765⟩,
    ⟨1198,1311357⟩,
    ⟨1463,1527412⟩,
    ⟨1760,1777455⟩,
    ⟨2089,2061103⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 5≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_14_LMblk0 : Coverage 14 6 10000 4178 60000 110 97325598686542124 1834994 3568621 :=
  agree (xs:=[
    ⟨9463,174,2122153,252965003505390⟩,
    ⟨9485,164,2277430,262175953621423⟩,
    ⟨9598,163,2414549,270785796871719⟩,
    ⟨9662,159,2547469,278942008297697⟩,
    ⟨9718,155,2678055,286944207698870⟩,
    ⟨9746,150,2801387,294497054269867⟩,
    ⟨9867,151,2924686,302268768758714⟩,
    ⟨9904,147,3049619,309896617252165⟩,
    ⟨9935,143,3174059,317514746340662⟩,
    ⟨9959,139,3296687,325052880580487⟩,
    ⟨10076,140,3421030,332855494741830⟩,
    ⟨10094,136,3545741,340479875089779⟩,
    ⟨9585,110,3568620,341378053946678⟩]) sail6_14_LM (by decide +kernel)
theorem sail6_14_LMPlan : ModePlan .u6LinMix 14 6 :=
  assemble sail6_14_LM sail6_14_LMblk0
end Aster71.Swell
end
