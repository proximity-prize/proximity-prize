import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
set_option Elab.async false
private def ns_ord7_23 : List Node := [⟨414,823217⟩,⟨783,993536⟩,⟨1277,1401168⟩,⟨1585,1682036⟩,⟨3437,3519434⟩]
theorem card_ord7_23 : Card 23 7 6032 2946 21323 72 59391733019297800 := by
  have hp : pageMix 23 7 6032 2946 21323 72 83 659595 ns_ord7_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_23_0 : Coverage 23 7 6032 2946 2946 2946 7 7 21323 72 59391733019297800 3014633 5350891 0 7 :=
  agree (xs:=[⟨6177,86,3564086,67345782969003,0⟩,⟨6230,80,3948302,71933843401151,0⟩,⟨6302,76,4322646,76496706384429,0⟩,⟨6383,73,4695041,81079263146515,0⟩,⟨6500,72,5045874,85538180089322,0⟩,⟨6620,72,5339073,89399319108050,0⟩,⟨6625,72,5350890,89561277516493,0⟩]) (by decide +kernel)

theorem plan_ord7_23 : PlanB 23 7 :=
  ⟨6032,2946,21323,72,59391733019297800,card_ord7_23,pass_ord7_23_0⟩

private def ns_ord7_22 : List Node := [⟨493,980148⟩,⟨846,1123546⟩,⟨1318,1490904⟩,⟨1613,1755771⟩,⟨3383,3509031⟩]
theorem card_ord7_22 : Card 22 7 6032 2900 21112 72 57952161183869104 := by
  have hp : pageMix 22 7 6032 2900 21112 72 99 785530 ns_ord7_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_22_0 : Coverage 22 7 6032 2900 2900 2900 7 7 21112 72 57952161183869104 2883562 5172528 0 7 :=
  agree (xs:=[⟨6100,88,3327144,62274862877934,0⟩,⟨6118,81,3654359,65958481250763,0⟩,⟨6220,79,3974313,69782647294859,0⟩,⟨6266,75,4293933,73504130760834,0⟩,⟨6326,72,4618939,77324441359378,0⟩,⟨6453,72,4929242,81142424453551,0⟩,⟨6553,72,5172527,84210214250048,0⟩]) (by decide +kernel)

theorem plan_ord7_22 : PlanB 22 7 :=
  ⟨6032,2900,21112,72,57952161183869104,card_ord7_22,pass_ord7_22_0⟩

private def ns_ord5_18 : List Node := [⟨443,881172⟩,⟨733,992707⟩,⟨1121,1286542⟩,⟨1509,1628239⟩,⟨2027,2111078⟩]
theorem card_ord5_18 : Card 18 5 9780 4865 63000 126 140464361375051872 := by
  have hp : pageMix 18 5 9780 4865 63000 126 89 705737 ns_ord5_18=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_18_0 : Coverage 18 5 9780 4865 4865 4865 5 5 63000 126 140464361375051872 2359278 4102350 0 5 :=
  agree (xs:=[⟨10184,190,2764126,367482790647507,0⟩,⟨10299,178,3067192,393849560339540,0⟩,⟨10391,167,3368792,420129405838449,0⟩,⟨10469,157,3673052,446721525502656,0⟩,⟨10541,148,3983960,473993498515288,0⟩,⟨10524,143,4102349,484239432646733,0⟩]) (by decide +kernel)

theorem plan_ord5_18 : PlanB 18 5 :=
  ⟨9780,4865,63000,126,140464361375051872,card_ord5_18,pass_ord5_18_0⟩

private def ns_ord6_20 : List Node := [⟨556,1105834⟩,⟨1015,1308807⟩,⟨1627,1804075⟩,⟨2392,2505604⟩,⟨4306,4406754⟩]
theorem card_ord6_20 : Card 20 6 8662 4306 31000 106 200762354249482176 := by
  have hp : pageMix 20 6 8662 4306 31000 106 112 886062 ns_ord6_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_20_0 : Coverage 20 6 8662 4306 4306 4306 6 6 31000 106 200762354249482176 2621420 4637439 0 6 :=
  agree (xs:=[⟨8814,143,3004257,252513506883206,0⟩,⟨8919,135,3321467,269612638790791,0⟩,⟨8994,127,3636524,286521044109149,0⟩,⟨9180,125,3958295,304476145908201,0⟩,⟨9269,119,4290860,322489115973110,0⟩,⟨9343,113,4634964,341089442827432,0⟩,⟨9161,106,4637438,340732090273781,0⟩]) (by decide +kernel)

theorem plan_ord6_20 : PlanB 20 6 :=
  ⟨8662,4306,31000,106,200762354249482176,card_ord6_20,pass_ord6_20_0⟩

private def ns_ord5_17 : List Node := [⟨426,846718⟩,⟨708,956021⟩,⟨1085,1242714⟩,⟨1462,1575425⟩,⟨1965,2044843⟩]
theorem card_ord5_17 : Card 17 5 9486 4718 63000 126 120216302434461600 := by
  have hp : pageMix 17 5 9486 4718 63000 126 85 677874 ns_ord5_17=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_17_0 : Coverage 17 5 9486 4718 4718 4718 5 5 63000 126 120216302434461600 2228207 3923987 0 5 :=
  agree (xs:=[⟨9754,191,2550044,308089674181425,0⟩,⟨9840,178,2824372,329003621646745,0⟩,⟨9902,166,3096938,349889993574223,0⟩,⟨10083,162,3372156,371875592750422,0⟩,⟨10136,152,3657435,393826929100312,0⟩,⟨10165,143,3923986,414479962221483,0⟩]) (by decide +kernel)

theorem plan_ord5_17 : PlanB 17 5 :=
  ⟨9486,4718,63000,126,120216302434461600,card_ord5_17,pass_ord5_17_0⟩

private def ns_ord6_21 : List Node := [⟨381,757269⟩,⟨689,891927⟩,⟨1100,1222894⟩,⟨1614,1695232⟩,⟨2900,2972409⟩]
theorem card_ord6_21 : Card 21 6 5858 2900 20503 70 42684616337676608 := by
  have hp : pageMix 21 6 5858 2900 20503 70 76 606437 ns_ord6_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_21_0 : Coverage 21 6 5858 2900 2900 2900 6 6 20503 70 42684616337676608 2752491 4815802 0 6 :=
  agree (xs:=[⟨6051,96,3192505,54571178892492,0⟩,⟨6078,88,3537833,58306479432180,0⟩,⟨6157,84,3872318,62084756257142,0⟩,⟨6223,80,4211211,65899678875914,0⟩,⟨6277,76,4557518,69786397995554,0⟩,⟨6280,72,4815801,72666143278236,0⟩]) (by decide +kernel)

theorem plan_ord6_21 : PlanB 21 6 :=
  ⟨5858,2900,20503,70,42684616337676608,card_ord6_21,pass_ord6_21_0⟩

private def ns_ord5_19 : List Node := [⟨412,819875⟩,⟨609,881083⟩,⟨873,1059414⟩,⟨1367,1481415⟩,⟨2027,2098445⟩]
theorem card_ord5_19 : Card 19 5 9780 4865 63000 126 140001340630771872 := by
  have hp : pageMix 19 5 9780 4865 63000 126 83 656733 ns_ord5_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_19_0 : Coverage 19 5 9780 4865 4865 4865 5 5 63000 126 140001340630771872 2490349 4280713 0 5 :=
  agree (xs:=[⟨10292,184,2960141,385118925437144,0⟩,⟨10321,167,3295254,413516510501932,0⟩,⟨10421,157,3619695,441990089246667,0⟩,⟨10599,152,3947039,471375130445511,0⟩,⟨10716,145,4280712,500973428807190,0⟩]) (by decide +kernel)

theorem plan_ord5_19 : PlanB 19 5 :=
  ⟨9780,4865,63000,126,140001340630771872,card_ord5_19,pass_ord5_19_0⟩

end Aster71.Bevel
