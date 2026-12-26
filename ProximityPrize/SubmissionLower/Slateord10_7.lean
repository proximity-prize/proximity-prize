import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option linter.all false
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
set_option Elab.async false
private def ns_ord7_23 : List Node := [⟨191,615113⟩,⟨301,645410⟩,⟨411,696789⟩,⟨1401,1471994⟩,⟨2392,2416878⟩,⟨3383,3378457⟩]
theorem card_ord7_23 : Card 23 7 6032 2900 21112 72 54646210319835299 := by
  have hp : pageMix 23 7 6032 2900 21112 72 82 615113 ns_ord7_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_23_0 : Coverage 23 7 6032 2900 2900 2900 7 7 21112 72 54646210319835299 3014633 5351191 0 7 :=
  agree (xs:=[⟨6147,85,3543124,64804358254268,0⟩,⟨6193,79,3914976,69062900196619,0⟩,⟨6254,75,4266693,73180156849998,0⟩,⟨6325,72,4617475,77313857762020,0⟩,⟨6460,72,4947360,81382435956173,0⟩,⟨6573,72,5223485,84861492324126,0⟩,⟨6625,72,5351190,86484668368351,0⟩]) (by decide +kernel)

theorem plan_ord7_23 : PlanB 23 7 :=
  ⟨6032,2900,21112,72,54646210319835299,card_ord7_23,pass_ord7_23_0⟩

private def ns_ord7_22 : List Node := [⟨231,741064⟩,⟨363,777669⟩,⟨495,839297⟩,⟨1457,1568670⟩,⟨2420,2487712⟩,⟨3383,3421414⟩]
theorem card_ord7_22 : Card 22 7 6032 2900 21112 72 55761199915698133 := by
  have hp : pageMix 22 7 6032 2900 21112 72 99 741064 ns_ord7_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_22_0 : Coverage 22 7 6032 2900 2900 2900 7 7 21112 72 55761199915698133 2883562 5172818 0 7 :=
  agree (xs:=[⟨6102,88,3330432,62324981158441,0⟩,⟨6121,81,3660109,66037556388928,0⟩,⟨6201,78,3981537,69837659151196,0⟩,⟨6271,75,4304869,73647445941912,0⟩,⟨6332,72,4632785,77503505829792,0⟩,⟨6460,72,4945564,81354524854261,0⟩,⟨6553,72,5172817,84210214250048,0⟩]) (by decide +kernel)

theorem plan_ord7_22 : PlanB 22 7 :=
  ⟨6032,2900,21112,72,55761199915698133,card_ord7_22,pass_ord7_22_0⟩

private def ns_ord5_18 : List Node := [⟨207,513087⟩,⟨326,563992⟩,⟨445,634150⟩,⟨972,1050134⟩,⟨1499,1526363⟩,⟨2027,2021090⟩]
theorem card_ord5_18 : Card 18 5 9780 4865 63000 126 120525694192019371 := by
  have hp : pageMix 18 5 9780 4865 63000 126 89 496374 ns_ord5_18=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_18_0 : Coverage 18 5 9780 4865 4865 4865 5 5 63000 126 120525694192019371 2359278 4102580 0 5 :=
  agree (xs:=[⟨10198,190,2777262,368733612354343,0⟩,⟨10194,171,3085130,394509870836667,0⟩,⟨10412,167,3391184,422204508508889,0⟩,⟨10494,157,3701388,449311257808739,0⟩,⟨10570,148,4018806,477150216863208,0⟩,⟨10128,126,4102579,483654092670787,0⟩]) (by decide +kernel)

theorem plan_ord5_18 : PlanB 18 5 :=
  ⟨9780,4865,63000,126,120525694192019371,card_ord5_18,pass_ord5_18_0⟩

private def ns_ord6_20 : List Node := [⟨261,835701⟩,⟨410,877390⟩,⟨559,947149⟩,⟨1808,1914934⟩,⟨3057,3086769⟩,⟨4306,4298722⟩]
theorem card_ord6_20 : Card 20 6 8662 4306 31000 106 194193500238076907 := by
  have hp : pageMix 20 6 8662 4306 31000 106 112 835701 ns_ord6_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_20_0 : Coverage 20 6 8662 4306 4306 4306 6 6 31000 106 194193500238076907 2621420 4637699 0 6 :=
  agree (xs:=[⟨8820,143,3011595,252936100604125,0⟩,⟨8928,135,3333187,270278477396863,0⟩,⟨9006,127,3653170,287460428695217,0⟩,⟨9104,121,3978451,305127106929621,0⟩,⟨9260,118,4313787,323669422298626,0⟩,⟨9345,113,4637698,341267646681633,0⟩]) (by decide +kernel)

theorem plan_ord6_20 : PlanB 20 6 :=
  ⟨8662,4306,31000,106,194193500238076907,card_ord6_20,pass_ord6_20_0⟩

private def ns_ord5_17 : List Node := [⟨199,492899⟩,⟨313,541672⟩,⟨427,608846⟩,⟨939,1013371⟩,⟨1452,1477389⟩,⟨1965,1958350⟩]
theorem card_ord5_17 : Card 17 5 9486 4718 63000 126 103193338465372300 := by
  have hp : pageMix 17 5 9486 4718 63000 126 85 476851 ns_ord5_17=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_17_0 : Coverage 17 5 9486 4718 4718 4718 5 5 63000 126 103193338465372300 2228207 3924207 0 5 :=
  agree (xs:=[⟨9773,191,2567714,309578706757813,0⟩,⟨9862,178,2846325,330823634050706,0⟩,⟨9928,166,3124749,352158991698355,0⟩,⟨9996,156,3404052,373777560218466,0⟩,⟨10189,153,3694843,396997014368570,0⟩,⟨10187,144,3924206,414578315505491,0⟩]) (by decide +kernel)

theorem plan_ord5_17 : PlanB 17 5 :=
  ⟨9486,4718,63000,126,103193338465372300,card_ord5_17,pass_ord5_17_0⟩

private def ns_ord6_21 : List Node := [⟨178,572234⟩,⟨280,600375⟩,⟨382,648038⟩,⟨1221,1296068⟩,⟨2060,2084387⟩,⟨2900,2899413⟩]
theorem card_ord6_21 : Card 21 6 5858 2900 20503 70 41268682921599019 := by
  have hp : pageMix 21 6 5858 2900 20503 70 76 572234 ns_ord6_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_21_0 : Coverage 21 6 5858 2900 2900 2900 6 6 20503 70 41268682921599019 2752491 4816072 0 6 :=
  agree (xs:=[⟨6055,96,3199189,54660318628094,0⟩,⟨6083,88,3547129,58424881232593,0⟩,⟨6164,84,3886267,62256577232247,0⟩,⟨6231,80,4228068,66105341989820,0⟩,⟨6286,76,4577581,70028405066008,0⟩,⟨6307,73,4816071,72694112765236,0⟩]) (by decide +kernel)

theorem plan_ord6_21 : PlanB 21 6 :=
  ⟨5858,2900,20503,70,41268682921599019,card_ord6_21,pass_ord6_21_0⟩

private def ns_ord5_19 : List Node := [⟨193,477611⟩,⟨303,524675⟩,⟨414,590084⟩,⟨951,1017957⟩,⟨1489,1507743⟩,⟨2027,2014086⟩]
theorem card_ord5_19 : Card 19 5 9780 4865 63000 126 121755065228993789 := by
  have hp : pageMix 19 5 9780 4865 63000 126 83 461902 ns_ord5_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_19_0 : Coverage 19 5 9780 4865 4865 4865 5 5 63000 126 121755065228993789 2490349 4280953 0 5 :=
  agree (xs:=[⟨10307,184,2974679,386493063681921,0⟩,⟨10324,166,3318561,415473501576215,0⟩,⟨10428,156,3651111,444673490070399,0⟩,⟨10540,148,3983770,474092587359253,0⟩,⟨10618,141,4280952,500284934151813,0⟩]) (by decide +kernel)

theorem plan_ord5_19 : PlanB 19 5 :=
  ⟨9780,4865,63000,126,121755065228993789,card_ord5_19,pass_ord5_19_0⟩

end Aster71.Bevel
