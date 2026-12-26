import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
set_option Elab.async false
private def ns_ord7_23 : List Node := [⟨411,808178⟩,⟨3383,3421562⟩]
theorem card_ord7_23 : Card 23 7 6032 2900 21112 72 59860583848294824 := by
  have hp : pageMix 23 7 6032 2900 21112 72 82 647359 ns_ord7_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_23_0 : Coverage 23 7 6032 2900 2900 2900 7 7 21112 72 59860583848294824 3014633 5351461 0 7 :=
  agree (xs:=[⟨6146,85,3543124,64778381364147,0⟩,⟨6192,79,3914976,69035726989469,0⟩,⟨6253,75,4266693,73151496444523,0⟩,⟨6324,72,4617475,77283974833111,0⟩,⟨6459,72,4947360,81352052230185,0⟩,⟨6572,72,5223485,84830366469888,0⟩,⟨6660,72,5351460,87582236199398,0⟩]) (by decide +kernel)

theorem plan_ord7_23 : PlanB 23 7 :=
  ⟨6032,2900,21112,72,59860583848294824,card_ord7_23,pass_ord7_23_0⟩

private def ns_ord7_22 : List Node := [⟨495,973403⟩,⟨3383,3466614⟩]
theorem card_ord7_22 : Card 22 7 6032 2900 21112 72 61523128713823127 := by
  have hp : pageMix 22 7 6032 2900 21112 72 99 779963 ns_ord7_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_22_0 : Coverage 22 7 6032 2900 2900 2900 7 7 21112 72 61523128713823127 2883562 5173079 0 7 :=
  agree (xs:=[⟨6101,88,3330432,62299919644931,0⟩,⟨6120,81,3660109,66011193629088,0⟩,⟨6200,78,3981537,69810151153529,0⟩,⟨6270,75,4304869,73618775084952,0⟩,⟨6331,72,4632785,77473652530386,0⟩,⟨6459,72,4945564,81324214409557,0⟩,⟨6568,72,5173078,84675329419826,0⟩]) (by decide +kernel)

theorem plan_ord7_22 : PlanB 22 7 :=
  ⟨6032,2900,21112,72,61523128713823127,card_ord7_22,pass_ord7_22_0⟩

private def ns_ord5_18 : List Node := [⟨445,874870⟩,⟨2027,2086610⟩]
theorem card_ord5_18 : Card 18 5 9780 4865 63000 126 146892758452103373 := by
  have hp : pageMix 18 5 9780 4865 63000 126 89 700384 ns_ord5_18=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_18_0 : Coverage 18 5 9780 4865 4865 4865 5 5 63000 126 146892758452103373 2359278 4102787 0 5 :=
  agree (xs:=[⟨10197,190,2777262,368644206677135,0⟩,⟨10193,171,3085130,394415514798848,0⟩,⟨10411,167,3391184,422104855479624,0⟩,⟨10493,157,3701388,449206229952448,0⟩,⟨10569,148,4018806,477039661572696,0⟩,⟨10313,126,4102786,504654883858449,0⟩]) (by decide +kernel)

theorem plan_ord5_18 : PlanB 18 5 :=
  ⟨9780,4865,63000,126,146892758452103373,card_ord5_18,pass_ord5_18_0⟩

private def ns_ord6_20 : List Node := [⟨559,1098619⟩,⟨4306,4353525⟩]
theorem card_ord6_20 : Card 20 6 8662 4306 31000 106 213154716721726540 := by
  have hp : pageMix 20 6 8662 4306 31000 106 112 879795 ns_ord6_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_20_0 : Coverage 20 6 8662 4306 4306 4306 6 6 31000 106 213154716721726540 2621420 4637933 0 6 :=
  agree (xs:=[⟨8819,143,3011595,252865646002728,0⟩,⟨8927,135,3333187,270204462119860,0⟩,⟨9005,127,3653170,287381754814548,0⟩,⟨9103,121,3978451,305045711774251,0⟩,⟨9259,118,4313787,323584155395649,0⟩,⟨9358,113,4637932,342426561633111,0⟩]) (by decide +kernel)

theorem plan_ord6_20 : PlanB 20 6 :=
  ⟨8662,4306,31000,106,213154716721726540,card_ord6_20,pass_ord6_20_0⟩

private def ns_ord5_17 : List Node := [⟨427,840367⟩,⟨1965,2021127⟩]
theorem card_ord5_17 : Card 17 5 9486 4718 63000 126 125753849369138362 := by
  have hp : pageMix 17 5 9486 4718 63000 126 85 672733 ns_ord5_17=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_17_0 : Coverage 17 5 9486 4718 4718 4718 5 5 63000 126 125753849369138362 2228207 3924405 0 5 :=
  agree (xs:=[⟨9772,191,2567714,309500256747389,0⟩,⟨9861,178,2846325,330740820293132,0⟩,⟨9927,166,3124749,352071586993385,0⟩,⟨9995,156,3404052,373686919360439,0⟩,⟨10188,153,3694843,396903129738776,0⟩,⟨10243,144,3924404,420095691999257,0⟩]) (by decide +kernel)

theorem plan_ord5_17 : PlanB 17 5 :=
  ⟨9486,4718,63000,126,125753849369138362,card_ord5_17,pass_ord5_17_0⟩

private def ns_ord6_21 : List Node := [⟨382,751975⟩,⟨2900,2936503⟩]
theorem card_ord6_21 : Card 21 6 5858 2900 20503 70 45324528767196819 := by
  have hp : pageMix 21 6 5858 2900 20503 70 76 602147 ns_ord6_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_21_0 : Coverage 21 6 5858 2900 2900 2900 6 6 20503 70 45324528767196819 2752491 4816315 0 6 :=
  agree (xs:=[⟨6054,96,3199189,54638027620625,0⟩,⟨6082,88,3547129,58401193513759,0⟩,⟨6163,84,3886267,62232020929790,0⟩,⟨6230,80,4228068,66079622857216,0⟩,⟨6285,76,4577581,70001503611133,0⟩,⟨6355,73,4816314,74039862181208,0⟩]) (by decide +kernel)

theorem plan_ord6_21 : PlanB 21 6 :=
  ⟨5858,2900,20503,70,45324528767196819,card_ord6_21,pass_ord6_21_0⟩

private def ns_ord5_19 : List Node := [⟨414,814188⟩,⟨2027,2073997⟩]
theorem card_ord5_19 : Card 19 5 9780 4865 63000 126 146949747962994595 := by
  have hp : pageMix 19 5 9780 4865 63000 126 83 651753 ns_ord5_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_19_0 : Coverage 19 5 9780 4865 4865 4865 5 5 63000 126 146949747962994595 2490349 4281169 0 5 :=
  agree (xs:=[⟨10306,184,2974679,386401385912111,0⟩,⟨10323,166,3318561,415375570146747,0⟩,⟨10427,156,3651111,444570184162819,0⟩,⟨10539,148,3983770,473983803650633,0⟩,⟨10650,141,4281168,503941148206953,0⟩]) (by decide +kernel)

theorem plan_ord5_19 : PlanB 19 5 :=
  ⟨9780,4865,63000,126,146949747962994595,card_ord5_19,pass_ord5_19_0⟩

end Aster71.Bevel
