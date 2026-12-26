import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord7_22 : List Node := [⟨136,771898⟩,⟨185,788287⟩,⟨249,816604⟩,⟨323,854376⟩,⟨405,900174⟩,⟨502,958272⟩,⟨553,961719⟩,⟨612,975433⟩,⟨673,997538⟩,⟨738,1027738⟩,⟨805,1064320⟩,⟨875,1107080⟩,⟨963,1165873⟩,⟨1055,1231903⟩,⟨1152,1305351⟩,⟨1270,1398704⟩,⟨1393,1499545⟩,⟨1523,1609079⟩,⟨1639,1709278⟩,⟨2011,2061816⟩,⟨2517,2542739⟩,⟨3383,3367519⟩]
theorem card_ord7_22 : Card 22 7 6032 2900 21112 72 55613720324527530 := by
  have hp : pageMix 22 7 6032 2900 21112 72 100 766460 ns_ord7_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_22_0 : Coverage 22 7 6032 2900 2900 2900 7 7 21112 72 55613720324527530 2883562 5173369 0 7 :=
  agree (xs:=[⟨6146,88,3421306,63432382017973,0⟩,⟨6178,81,3787025,67553417990309,0⟩,⟨6244,77,4134605,71621581441847,0⟩,⟨6319,74,4480274,75697098621935,0⟩,⟨6407,72,4819366,79752879155549,0⟩,⟨6531,72,5122388,83529380242575,0⟩,⟨6632,72,5173368,86667958478714,0⟩]) (by decide +kernel)

theorem plan_ord7_22 : PlanB 22 7 :=
  ⟨6032,2900,21112,72,55613720324527530,card_ord7_22,pass_ord7_22_0⟩
end Aster71.Bevel
