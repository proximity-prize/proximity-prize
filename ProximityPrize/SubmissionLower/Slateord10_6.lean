import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
set_option Elab.async false
private def ns_ord9_27 : List Node := [⟨474,1341277⟩,⟨872,1713950⟩,⟨1137,1807578⟩,⟨2026,2527911⟩,⟨3105,3539929⟩,⟨4350,4741087⟩]
theorem card_ord9_27 : Card 27 9 6090 2900 17661 44 106653597209129304 := by
  have hp : pageMix 27 9 6090 2900 17661 44 137 1107255 ns_ord9_27=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord9_27_0 : Coverage 27 9 6090 2900 2900 2900 9 9 17661 44 106653597209129304 3538917 6421753 0 9 :=
  agree (xs:=[⟨6116,70,4126606,79397835795469,0⟩,⟨6151,65,4537409,84119875426695,0⟩,⟨6241,63,4931531,88865803579219,0⟩,⟨6261,59,5322914,93433162636544,0⟩,⟨6329,57,5717232,98156523834983,0⟩,⟨6390,55,6117417,102946984835518,0⟩,⟨6481,54,6421752,107889129475568,0⟩]) (by decide +kernel)

theorem plan_ord9_27 : PlanB 27 9 :=
  ⟨6090,2900,17661,44,106653597209129304,card_ord9_27,pass_ord9_27_0⟩

private def ns_ord9_26 : List Node := [⟨472,1306174⟩,⟨839,1650272⟩,⟨1135,1765171⟩,⟨2025,2501569⟩,⟨3104,3517820⟩,⟨4350,4721812⟩]
theorem card_ord9_26 : Card 26 9 6090 2900 17661 44 103442644690238610 := by
  have hp : pageMix 26 9 6090 2900 17661 44 135 1070152 ns_ord9_26=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord9_26_0 : Coverage 26 9 6090 2900 2900 2900 9 9 17661 44 103442644690238610 3407846 6243371 0 9 :=
  agree (xs:=[⟨6075,71,3965236,77439394191123,0⟩,⟨6107,66,4349877,81869553500164,0⟩,⟨6195,64,4726677,86400703999796,0⟩,⟨6274,62,5101918,90910034496933,0⟩,⟨6315,59,5481273,95390430939544,0⟩,⟨6345,56,5866137,99935291597457,0⟩,⟨6435,55,6243370,104689550047871,0⟩]) (by decide +kernel)

theorem plan_ord9_26 : PlanB 26 9 :=
  ⟨6090,2900,17661,44,103442644690238610,card_ord9_26,pass_ord9_26_0⟩

private def ns_ord7_20 : List Node := [⟨513,1009353⟩,⟨3502,3606360⟩]
theorem card_ord7_20 : Card 20 7 6485 3002 24000 67 69801233180819239 := by
  have hp : pageMix 20 7 6485 3002 24000 67 103 808760 ns_ord7_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_20_0 : Coverage 20 7 6485 3002 3002 3002 7 7 24000 67 69801233180819239 2621420 4816315 0 7 :=
  agree (xs:=[⟨6334,95,2895864,70326880939979,0⟩,⟨6409,92,3134662,73732331788485,0⟩,⟨6491,90,3365335,77058940928364,0⟩,⟨6529,86,3600153,80364098251641,0⟩,⟨6603,84,3841273,83827431409028,0⟩,⟨6626,80,4083953,87243225513512,0⟩,⟨6691,78,4335312,90842604876261,0⟩,⟨6778,77,4590464,94544387949302,0⟩,⟨6782,73,4816314,98198633224975,0⟩]) (by decide +kernel)

theorem plan_ord7_20 : PlanB 20 7 :=
  ⟨6485,3002,24000,67,69801233180819239,card_ord7_20,pass_ord7_20_0⟩

private def ns_ord5_16 : List Node := [⟨413,812397⟩,⟨1904,1957986⟩]
theorem card_ord5_16 : Card 16 5 9464 4571 63000 140 109829994892012395 := by
  have hp : pageMix 16 5 9464 4571 63000 140 82 650327 ns_ord5_16=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_16_0 : Coverage 16 5 9464 4571 4571 4571 5 5 63000 140 109829994892012395 2097136 3746023 0 5 :=
  agree (xs:=[⟨9441,187,2323928,268988749774866,0⟩,⟨9580,181,2538337,284510484627144,0⟩,⟨9707,175,2755203,300210553029966,0⟩,⟨9838,170,2973803,316111552647940,0⟩,⟨9854,159,3199343,331948977983984,0⟩,⟨9987,155,3434673,349045775941214,0⟩,⟨10115,151,3676520,366655927968607,0⟩,⟨10085,140,3746022,384292235896302,0⟩]) (by decide +kernel)

theorem plan_ord5_16 : PlanB 16 5 :=
  ⟨9464,4571,63000,140,109829994892012395,card_ord5_16,pass_ord5_16_0⟩

private def ns_ord7_21 : List Node := [⟨533,1047329⟩,⟨3605,3720447⟩]
theorem card_ord7_21 : Card 21 7 6485 3090 24000 67 78603885620890974 := by
  have hp : pageMix 21 7 6485 3090 24000 67 107 839027 ns_ord7_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_21_0 : Coverage 21 7 6485 3090 3090 3090 7 7 24000 67 78603885620890974 2752491 4994697 0 7 :=
  agree (xs:=[⟨6476,96,3128010,78465981231553,0⟩,⟨6537,91,3418857,82857595251404,0⟩,⟨6603,87,3710197,87298888218585,0⟩,⟨6656,83,4001676,91741527981107,0⟩,⟨6722,80,4296987,96286319494652,0⟩,⟨6781,77,4599005,100920581301915,0⟩,⟨6833,74,4908536,105664630018057,0⟩,⟨6763,67,4994696,110419009562019,0⟩]) (by decide +kernel)

theorem plan_ord7_21 : PlanB 21 7 :=
  ⟨6485,3090,24000,67,78603885620890974,card_ord7_21,pass_ord7_21_0⟩

private def ns_ord8_22 : List Node := [⟨538,1057142⟩,⟨3866,4020833⟩]
theorem card_ord8_22 : Card 22 8 6093 2900 18279 55 75825683983232714 := by
  have hp : pageMix 22 8 6093 2900 18279 55 108 847167 ns_ord8_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_22_0 : Coverage 22 8 6093 2900 2900 2900 8 8 18279 55 75825683983232714 2883562 5351461 0 8 :=
  agree (xs:=[⟨5981,81,3260225,65753875132986,0⟩,⟨6038,77,3560199,69288895289221,0⟩,⟨6105,74,3863854,72900637126352,0⟩,⟨6163,71,4170515,76550075007275,0⟩,⟨6238,69,4482148,80299654402280,0⟩,⟨6310,67,4804243,84164071034674,0⟩,⟨6348,64,5132446,88059557051896,0⟩,⟨6409,62,5351460,92098710296696,0⟩]) (by decide +kernel)

theorem plan_ord8_22 : PlanB 22 8 :=
  ⟨6093,2900,18279,55,75825683983232714,card_ord8_22,pass_ord8_22_0⟩

private def ns_ord8_25 : List Node := [⟨412,1011030⟩,⟨560,1100847⟩,⟨1003,1300559⟩,⟨1795,2036972⟩,⟨2757,2967498⟩,⟨3866,4050266⟩]
theorem card_ord8_25 : Card 25 8 5850 2900 17532 53 74927460177959358 := by
  have hp : pageMix 25 8 5850 2900 17532 53 112 882492 ns_ord8_25=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_25_0 : Coverage 25 8 5850 2900 2900 2900 8 8 17532 53 74927460177959358 3276775 5886607 0 8 :=
  agree (xs:=[⟨5983,76,3898380,68293683589390,0⟩,⟨6003,69,4343915,73054054279042,0⟩,⟨6092,66,4777493,77954429301659,0⟩,⟨6167,63,5212697,82853225949652,0⟩,⟨6230,60,5655616,87832734277411,0⟩,⟨6282,57,5886606,92932242020370,0⟩]) (by decide +kernel)

theorem plan_ord8_25 : PlanB 25 8 :=
  ⟨5850,2900,17532,53,74927460177959358,card_ord8_25,pass_ord8_25_0⟩

private def ns_ord8_26 : List Node := [⟨415,1030688⟩,⟨573,1126348⟩,⟨1005,1322151⟩,⟨1797,2053739⟩,⟨2757,2980725⟩,⟨3866,4062729⟩]
theorem card_ord8_26 : Card 26 8 5850 2900 17532 53 77092045869573731 := by
  have hp : pageMix 26 8 5850 2900 17532 53 115 902970 ns_ord8_26=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_26_0 : Coverage 26 8 5850 2900 2900 2900 8 8 17532 53 77092045869573731 3407846 6064989 0 8 :=
  agree (xs:=[⟨6015,74,4081456,70332427658911,0⟩,⟨6060,68,4556815,75494572781038,0⟩,⟨6123,64,5013039,80582934087329,0⟩,⟨6197,61,5470802,85740254324525,0⟩,⟨6258,58,5935813,90960118276834,0⟩,⟨6235,53,6064988,96158883879218,0⟩]) (by decide +kernel)

theorem plan_ord8_26 : PlanB 26 8 :=
  ⟨5850,2900,17532,53,77092045869573731,card_ord8_26,pass_ord8_26_0⟩

private def ns_ord7_24 : List Node := [⟨341,728583⟩,⟨384,755682⟩,⟨861,1012404⟩,⟨1560,1680418⟩,⟨2406,2506879⟩,⟨3383,3464692⟩]
theorem card_ord7_24 : Card 24 7 6090 2900 17661 44 57804990849285108 := by
  have hp : pageMix 24 7 6090 2900 17661 44 77 605235 ns_ord7_24=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_24_0 : Coverage 24 7 6090 2900 2900 2900 7 7 17661 44 57804990849285108 3145704 5529843 0 7 :=
  agree (xs:=[⟨6253,84,3722021,68101074401411,0⟩,⟨6297,78,4107652,72570156814092,0⟩,⟨6357,74,4471955,76881885635305,0⟩,⟨6426,71,4831207,81173843760996,0⟩,⟨6483,68,5190676,85460847364060,0⟩,⟨6528,65,5529842,89742893340185,0⟩]) (by decide +kernel)

theorem plan_ord7_24 : PlanB 24 7 :=
  ⟨6090,2900,17661,44,57804990849285108,card_ord7_24,pass_ord7_24_0⟩

private def ns_ord6_19 : List Node := [⟨536,1053178⟩,⟨4171,4210859⟩]
theorem card_ord6_19 : Card 19 6 8392 4171 31000 106 182243037254820369 := by
  have hp : pageMix 19 6 8392 4171 31000 106 107 843282 ns_ord6_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_19_0 : Coverage 19 6 8392 4171 4171 4171 6 6 31000 106 182243037254820369 2490349 4459551 0 6 :=
  agree (xs:=[⟨8431,142,2795545,212135555669042,0⟩,⟨8510,134,3068397,225039982922614,0⟩,⟨8672,131,3358132,239150599576916,0⟩,⟨8747,124,3655866,253267846112253,0⟩,⟨8805,117,3963225,267819872163391,0⟩,⟨8968,115,4283030,283453361146682,0⟩,⟨9054,110,4459550,299401807403754,0⟩]) (by decide +kernel)

theorem plan_ord6_19 : PlanB 19 6 :=
  ⟨8392,4171,31000,106,182243037254820369,card_ord6_19,pass_ord6_19_0⟩

private def ns_ord8_24 : List Node := [⟨548,1077977⟩,⟨3866,4039407⟩]
theorem card_ord8_24 : Card 24 8 5850 2900 17532 53 77121093254463025 := by
  have hp : pageMix 24 8 5850 2900 17532 53 110 864147 ns_ord8_24=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_24_0 : Coverage 24 8 5850 2900 2900 2900 8 8 17532 53 77121093254463025 3145704 5708225 0 8 :=
  agree (xs:=[⟨5883,76,3665013,65480725789191,0⟩,⟨5940,71,4064032,69887646694158,0⟩,⟨6026,68,4465117,74409668807172,0⟩,⟨6100,65,4870232,78972179663584,0⟩,⟨6193,63,5283116,83675809824112,0⟩,⟨6216,59,5706858,88363897727662,0⟩,⟨6170,53,5708224,93467328592863,0⟩]) (by decide +kernel)

theorem plan_ord8_24 : PlanB 24 8 :=
  ⟨5850,2900,17532,53,77121093254463025,card_ord8_24,pass_ord8_24_0⟩

private def ns_ord8_23 : List Node := [⟨543,1067824⟩,⟨3866,4030084⟩]
theorem card_ord8_23 : Card 23 8 5968 2900 17904 54 76445709609168020 := by
  have hp : pageMix 23 8 5968 2900 17904 54 109 855978 ns_ord8_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_23_0 : Coverage 23 8 5968 2900 2900 2900 8 8 17904 54 76445709609168020 3014633 5529843 0 8 :=
  agree (xs:=[⟨5943,79,3464619,65649044201366,0⟩,⟨6014,75,3816104,69677075799653,0⟩,⟨6092,72,4165474,73726170557182,0⟩,⟨6160,69,4519308,77819278725576,0⟩,⟨6219,66,4880866,81997152610026,0⟩,⟨6269,63,5251235,86270340605416,0⟩,⟨6310,60,5529842,90649959463109,0⟩]) (by decide +kernel)

theorem plan_ord8_23 : PlanB 23 8 :=
  ⟨5968,2900,17904,54,76445709609168020,card_ord8_23,pass_ord8_23_0⟩

end Aster71.Bevel
