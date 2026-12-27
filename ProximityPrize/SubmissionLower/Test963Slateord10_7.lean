import ProximityPrize.SubmissionLower.Test963Slateord5_16
import ProximityPrize.SubmissionLower.Test963OrdinaryGrid
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
set_option Elab.async false
private def ns_ord7_23 : List Node := [⟨411,808178⟩,⟨3383,3421562⟩]
theorem card_ord7_23 : Card 23 7 6032 2900 21545 72 59860583848294824 := by
  have hp : pageMix 23 7 6032 2900 21545 72 82 647359 ns_ord7_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_23_0 : Coverage 23 7 6032 2900 2900 2900 7 7 21545 72 59860583848294824 3014633 5351191 0 7 :=
  agree (xs:=[⟨6144,85,3538341,64726441472565,0⟩,⟨6189,79,3907600,68954233516501,0⟩,⟨6250,75,4258920,73065539556180,0⟩,⟨6321,72,4609374,77194348962276,0⟩,⟨6456,72,4939242,81260922676727,0⟩,⟨6569,72,5215354,84737009257430,0⟩,⟨6657,72,5351190,87488002009551,0⟩]) (by decide +kernel)

theorem plan_ord7_23 : PlanB 23 7 :=
  ⟨6032,2900,21545,72,59860583848294824,card_ord7_23,pass_ord7_23_0⟩

private def ns_ord7_22 : List Node := [⟨495,973403⟩,⟨3383,3466614⟩]
theorem card_ord7_22 : Card 22 7 6032 2900 21545 72 61523128713823127 := by
  have hp : pageMix 22 7 6032 2900 21545 72 99 779963 ns_ord7_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_22_0 : Coverage 22 7 6032 2900 2900 2900 7 7 21545 72 61523128713823127 2883562 5172818 0 7 :=
  agree (xs:=[⟨6099,88,3325816,62249810857954,0⟩,⟨6117,81,3652920,65932131633727,0⟩,⟨6219,79,3972851,69755147576258,0⟩,⟨6266,75,4294748,73504130760834,0⟩,⟨6327,72,4622239,77354276210964,0⟩,⟨6455,72,4935003,81203007244178,0⟩,⟨6564,72,5172817,84551226994814,0⟩]) (by decide +kernel)

theorem plan_ord7_22 : PlanB 22 7 :=
  ⟨6032,2900,21545,72,61523128713823127,card_ord7_22,pass_ord7_22_0⟩

private def ns_ord5_18 : List Node := [⟨445,874870⟩,⟨2027,2086610⟩]
theorem card_ord5_18 : Card 18 5 9780 4865 64294 126 146892758452103373 := by
  have hp : pageMix 18 5 9780 4865 64294 126 89 700384 ns_ord5_18=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_18_0 : Coverage 18 5 9780 4865 4865 4865 5 5 64294 126 146892758452103373 2359278 4102580 0 5 :=
  agree (xs:=[⟨10194,190,2773988,368376046193491,0⟩,⟨10294,177,3080247,394887381509238,0⟩,⟨10406,167,3385326,421606709301133,0⟩,⟨10487,157,3694026,448579047092593,0⟩,⟨10562,148,4009797,476272708637705,0⟩,⟨10303,126,4102579,503514310609393,0⟩]) (by decide +kernel)

theorem plan_ord5_18 : PlanB 18 5 :=
  ⟨9780,4865,64294,126,146892758452103373,card_ord5_18,pass_ord5_18_0⟩

private def ns_ord6_20 : List Node := [⟨559,1098619⟩,⟨4306,4353525⟩]
theorem card_ord6_20 : Card 20 6 8662 4306 31647 106 213154716721726540 := by
  have hp : pageMix 20 6 8662 4306 31647 106 112 879795 ns_ord6_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_20_0 : Coverage 20 6 8662 4306 4306 4306 6 6 31647 106 213154716721726540 2621420 4637699 0 6 :=
  agree (xs:=[⟨8816,143,3007337,252654335751949,0⟩,⟨8922,135,3326048,269834510258472,0⟩,⟨8999,127,3644185,286909871291196,0⟩,⟨9186,125,3967508,304964323766073,0⟩,⟨9276,119,4302028,323077168431327,0⟩,⟨9350,113,4637698,341713262333653,0⟩]) (by decide +kernel)

theorem plan_ord6_20 : PlanB 20 6 :=
  ⟨8662,4306,31647,106,213154716721726540,card_ord6_20,pass_ord6_20_0⟩

private def ns_ord5_17 : List Node := [⟨427,840367⟩,⟨1965,2021127⟩]
theorem card_ord5_17 : Card 17 5 9486 4718 64291 126 125753849369138362 := by
  have hp : pageMix 17 5 9486 4718 64291 126 85 672733 ns_ord5_17=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_17_0 : Coverage 17 5 9486 4718 4718 4718 5 5 64291 126 125753849369138362 2228207 3924207 0 5 :=
  agree (xs:=[⟨9768,191,2563549,309186545436132,0⟩,⟨9856,178,2840856,330326874177638,0⟩,⟨9921,166,3117814,351547317810754,0⟩,⟨10065,160,3395308,373505658906745,0⟩,⟨10179,153,3683832,396058462511521,0⟩,⟨10233,144,3924206,419109073055419,0⟩]) (by decide +kernel)

theorem plan_ord5_17 : PlanB 17 5 :=
  ⟨9486,4718,64291,126,125753849369138362,card_ord5_17,pass_ord5_17_0⟩

private def ns_ord6_21 : List Node := [⟨382,751975⟩,⟨2900,2936503⟩]
theorem card_ord6_21 : Card 21 6 5858 2900 20923 70 45324528767196819 := by
  have hp : pageMix 21 6 5858 2900 20923 70 76 602147 ns_ord6_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_21_0 : Coverage 21 6 5858 2900 2900 2900 6 6 20923 70 45324528767196819 2752491 4816072 0 6 :=
  agree (xs:=[⟨6052,96,3194958,54593457752540,0⟩,⟨6079,88,3540510,58330152432061,0⟩,⟨6159,84,3877229,62133830543519,0⟩,⟨6225,80,4216374,65951075367865,0⟩,⟨6279,76,4562956,69840156706831,0⟩,⟨6349,73,4816071,73871302676210,0⟩]) (by decide +kernel)

theorem plan_ord6_21 : PlanB 21 6 :=
  ⟨5858,2900,20923,70,45324528767196819,card_ord6_21,pass_ord6_21_0⟩

private def ns_ord5_19 : List Node := [⟨414,814188⟩,⟨2027,2073997⟩]
theorem card_ord5_19 : Card 19 5 9780 4865 64293 126 146949747962994595 := by
  have hp : pageMix 19 5 9780 4865 64293 126 83 651753 ns_ord5_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_19_0 : Coverage 19 5 9780 4865 4865 4865 5 5 64293 126 146949747962994595 2490349 4280953 0 5 :=
  agree (xs:=[⟨10302,184,2970329,386034772753739,0⟩,⟨10317,166,3311605,414788162473363,0⟩,⟨10419,156,3641434,443744019369344,0⟩,⟨10507,147,3971808,472787652143445,0⟩,⟨10713,144,4280952,503255107708904,0⟩]) (by decide +kernel)

theorem plan_ord5_19 : PlanB 19 5 :=
  ⟨9780,4865,64293,126,146949747962994595,card_ord5_19,pass_ord5_19_0⟩

end Aster71.Bevel
