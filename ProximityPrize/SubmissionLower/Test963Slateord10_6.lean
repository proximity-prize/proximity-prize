import ProximityPrize.SubmissionLower.Test963Slateord5_16
import ProximityPrize.SubmissionLower.Test963OrdinaryGrid
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
set_option Elab.async false
private def ns_ord9_27 : List Node := [⟨474,1341277⟩,⟨872,1713950⟩,⟨1137,1807578⟩,⟨2026,2527911⟩,⟨3105,3539929⟩,⟨4350,4741087⟩]
theorem card_ord9_27 : Card 27 9 6090 2900 18024 44 106653597209129304 := by
  have hp : pageMix 27 9 6090 2900 18024 44 137 1107255 ns_ord9_27=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord9_27_0 : Coverage 27 9 6090 2900 2900 2900 9 9 18024 44 106653597209129304 3538917 6421429 0 9 :=
  agree (xs:=[⟨6114,70,4120815,79334057225005,0⟩,⟨6149,65,4531173,84052672782076,0⟩,⟨6239,63,4925088,88796557229074,0⟩,⟨6289,60,5315839,93422048306700,0⟩,⟨6326,57,5707032,98043178149987,0⟩,⟨6421,56,6105274,102881998187840,0⟩,⟨6477,54,6421428,107727571489872,0⟩]) (by decide +kernel)

theorem plan_ord9_27 : PlanB 27 9 :=
  ⟨6090,2900,18024,44,106653597209129304,card_ord9_27,pass_ord9_27_0⟩

private def ns_ord9_26 : List Node := [⟨472,1306174⟩,⟨839,1650272⟩,⟨1135,1765171⟩,⟨2025,2501569⟩,⟨3104,3517820⟩,⟨4350,4721812⟩]
theorem card_ord9_26 : Card 26 9 6090 2900 18020 44 103442644690238610 := by
  have hp : pageMix 26 9 6090 2900 18020 44 135 1070152 ns_ord9_26=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord9_26_0 : Coverage 26 9 6090 2900 2900 2900 9 9 18020 44 103442644690238610 3407846 6243056 0 9 :=
  agree (xs:=[⟨6074,71,3962008,77407934729686,0⟩,⟨6105,66,4343741,81803720381647,0⟩,⟨6192,64,4717596,86298163345434,0⟩,⟨6242,61,5092004,90731755684221,0⟩,⟨6311,59,5468444,95243675912041,0⟩,⟨6374,57,5852392,99841456836401,0⟩,⟨6431,55,6243055,104532658398249,0⟩]) (by decide +kernel)

theorem plan_ord9_26 : PlanB 26 9 :=
  ⟨6090,2900,18020,44,103442644690238610,card_ord9_26,pass_ord9_26_0⟩

private def ns_ord7_20 : List Node := [⟨513,1009353⟩,⟨3502,3606360⟩]
theorem card_ord7_20 : Card 20 7 6485 3002 24492 67 69801233180819239 := by
  have hp : pageMix 20 7 6485 3002 24492 67 103 808760 ns_ord7_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_20_0 : Coverage 20 7 6485 3002 3002 3002 7 7 24492 67 69801233180819239 2621420 4816072 0 7 :=
  agree (xs:=[⟨6329,95,2885989,70190520121320,0⟩,⟨6403,92,3122543,73562280324049,0⟩,⟨6485,90,3352941,76883980657555,0⟩,⟨6522,86,3585134,80154376733544,0⟩,⟨6595,84,3823794,83581258953653,0⟩,⟨6664,82,4065360,87051734662819,0⟩,⟨6682,78,4314238,90544604547197,0⟩,⟨6768,77,4566823,94208923956765,0⟩,⟨6771,73,4816071,97811655019592,0⟩]) (by decide +kernel)

theorem plan_ord7_20 : PlanB 20 7 :=
  ⟨6485,3002,24492,67,69801233180819239,card_ord7_20,pass_ord7_20_0⟩

private def ns_ord5_16 : List Node := [⟨413,812397⟩,⟨1904,1957986⟩]
theorem card_ord5_16 : Card 16 5 9464 4571 64293 140 109829994892012395 := by
  have hp : pageMix 16 5 9464 4571 64293 140 82 650327 ns_ord5_16=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 5≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord5_16_0 : Coverage 16 5 9464 4571 4571 4571 5 5 64293 140 109829994892012395 2097136 3745834 0 5 :=
  agree (xs:=[⟨9433,187,2315894,268429700821305,0⟩,⟨9568,181,2526112,283640453581882,0⟩,⟨9694,175,2741540,299220010606398,0⟩,⟨9825,170,2959734,315085997827000,0⟩,⟨9839,159,3182075,330726009059871,0⟩,⟨9951,154,3415138,347561595251349,0⟩,⟨10098,151,3655981,365157298159128,0⟩,⟨10066,140,3745833,382560488148401,0⟩]) (by decide +kernel)

theorem plan_ord5_16 : PlanB 16 5 :=
  ⟨9464,4571,64293,140,109829994892012395,card_ord5_16,pass_ord5_16_0⟩

private def ns_ord7_21 : List Node := [⟨533,1047329⟩,⟨3605,3720447⟩]
theorem card_ord7_21 : Card 21 7 6485 3090 24506 67 78603885620890974 := by
  have hp : pageMix 21 7 6485 3090 24506 67 107 839027 ns_ord7_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_21_0 : Coverage 21 7 6485 3090 3090 3090 7 7 24506 67 78603885620890974 2752491 4994445 0 7 :=
  agree (xs:=[⟨6473,96,3121901,78376238856582,0⟩,⟨6533,91,3410471,82732845729705,0⟩,⟨6598,87,3699395,87137997245360,0⟩,⟨6650,83,3988231,91540609491505,0⟩,⟨6740,81,4282434,96112093884970,0⟩,⟨6800,78,4582327,100717983190995,0⟩,⟨6826,74,4891077,105401014309488,0⟩,⟨6754,67,4994444,110071565293804,0⟩]) (by decide +kernel)

theorem plan_ord7_21 : PlanB 21 7 :=
  ⟨6485,3090,24506,67,78603885620890974,card_ord7_21,pass_ord7_21_0⟩

private def ns_ord8_22 : List Node := [⟨538,1057142⟩,⟨3866,4020833⟩]
theorem card_ord8_22 : Card 22 8 6093 2900 18664 55 75825683983232714 := by
  have hp : pageMix 22 8 6093 2900 18664 55 108 847167 ns_ord8_22=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_22_0 : Coverage 22 8 6093 2900 2900 2900 8 8 18664 55 75825683983232714 2883562 5351191 0 8 :=
  agree (xs:=[⟨5978,81,3253052,65672383769354,0⟩,⟨6034,77,3550363,69175900838395,0⟩,⟨6101,74,3853617,72783142762540,0⟩,⟨6158,71,4157367,76398941021702,0⟩,⟨6258,70,4467817,80178891088006,0⟩,⟨6304,67,4787678,83969446069966,0⟩,⟨6370,65,5112565,87879271115702,0⟩,⟨6401,62,5351190,91822059448857,0⟩]) (by decide +kernel)

theorem plan_ord8_22 : PlanB 22 8 :=
  ⟨6093,2900,18664,55,75825683983232714,card_ord8_22,pass_ord8_22_0⟩

private def ns_ord8_25 : List Node := [⟨412,1011030⟩,⟨560,1100847⟩,⟨1003,1300559⟩,⟨1795,2036972⟩,⟨2757,2967498⟩,⟨3866,4050266⟩]
theorem card_ord8_25 : Card 25 8 5850 2900 17894 53 74927460177959358 := by
  have hp : pageMix 25 8 5850 2900 17894 53 112 882492 ns_ord8_25=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_25_0 : Coverage 25 8 5850 2900 2900 2900 8 8 17894 53 74927460177959358 3276775 5886310 0 8 :=
  agree (xs:=[⟨5982,76,3895373,68265522300402,0⟩,⟨6001,69,4338056,72994171509576,0⟩,⟨6089,66,4768696,77860603632403,0⟩,⟨6164,63,5203477,82755460805300,0⟩,⟨6227,60,5645934,87729950630875,0⟩,⟨6278,57,5886309,92788304852418,0⟩]) (by decide +kernel)

theorem plan_ord8_25 : PlanB 25 8 :=
  ⟨5850,2900,17894,53,74927460177959358,card_ord8_25,pass_ord8_25_0⟩

private def ns_ord8_26 : List Node := [⟨415,1030688⟩,⟨573,1126348⟩,⟨1005,1322151⟩,⟨1797,2053739⟩,⟨2757,2980725⟩,⟨3866,4062729⟩]
theorem card_ord8_26 : Card 26 8 5850 2900 17894 53 77092045869573731 := by
  have hp : pageMix 26 8 5850 2900 17894 53 115 902970 ns_ord8_26=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_26_0 : Coverage 26 8 5850 2900 2900 2900 8 8 17894 53 77092045869573731 3407846 6064683 0 8 :=
  agree (xs:=[⟨6014,74,4078364,70303613173335,0⟩,⟨6059,68,4553448,75464172036308,0⟩,⟨6122,64,5009456,80550903830636,0⟩,⟨6195,61,5464158,85672828429819,0⟩,⟨6255,58,5925798,90853800456850,0⟩,⟨6231,53,6064682,96011804810206,0⟩]) (by decide +kernel)

theorem plan_ord8_26 : PlanB 26 8 :=
  ⟨5850,2900,17894,53,77092045869573731,card_ord8_26,pass_ord8_26_0⟩

private def ns_ord7_24 : List Node := [⟨341,728583⟩,⟨384,755682⟩,⟨861,1012404⟩,⟨1560,1680418⟩,⟨2406,2506879⟩,⟨3383,3464692⟩]
theorem card_ord7_24 : Card 24 7 6090 2900 18023 44 57804990849285108 := by
  have hp : pageMix 24 7 6090 2900 18023 44 77 605235 ns_ord7_24=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_24_0 : Coverage 24 7 6090 2900 2900 2900 7 7 18023 44 57804990849285108 3145704 5529564 0 7 :=
  agree (xs:=[⟨6252,84,3719269,68074430534942,0⟩,⟨6295,78,4102427,72514000324343,0⟩,⟨6355,74,4466445,76822698447440,0⟩,⟨6423,71,4822981,81081362141886,0⟩,⟨6479,68,5179499,85332599325697,0⟩,⟨6524,65,5529563,89609694643304,0⟩]) (by decide +kernel)

theorem plan_ord7_24 : PlanB 24 7 :=
  ⟨6090,2900,18023,44,57804990849285108,card_ord7_24,pass_ord7_24_0⟩

private def ns_ord6_19 : List Node := [⟨536,1053178⟩,⟨4171,4210859⟩]
theorem card_ord6_19 : Card 19 6 8392 4171 31655 106 182243037254820369 := by
  have hp : pageMix 19 6 8392 4171 31655 106 107 843282 ns_ord6_19=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_19_0 : Coverage 19 6 8392 4171 4171 4171 6 6 31655 106 182243037254820369 2490349 4459326 0 6 :=
  agree (xs:=[⟨8428,142,2791281,211948197835515,0⟩,⟨8505,134,3061232,224716079125832,0⟩,⟨8665,131,3348090,238680381716953,0⟩,⟨8739,124,3643829,252704908739892,0⟩,⟨8863,120,3948646,267451350027022,0⟩,⟨8958,115,4266966,282681666328637,0⟩,⟨9017,109,4459325,298417108351411,0⟩]) (by decide +kernel)

theorem plan_ord6_19 : PlanB 19 6 :=
  ⟨8392,4171,31655,106,182243037254820369,card_ord6_19,pass_ord6_19_0⟩

private def ns_ord8_24 : List Node := [⟨548,1077977⟩,⟨3866,4039407⟩]
theorem card_ord8_24 : Card 24 8 5850 2900 17891 53 77121093254463025 := by
  have hp : pageMix 24 8 5850 2900 17891 53 110 864147 ns_ord8_24=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_24_0 : Coverage 24 8 5850 2900 2900 2900 8 8 17891 53 77121093254463025 3145704 5707937 0 8 :=
  agree (xs:=[⟨5881,76,3659701,65426010908022,0⟩,⟨5937,71,4055866,69801193386463,0⟩,⟨6022,68,4454000,74289328536787,0⟩,⟨6095,65,4855896,78813814895783,0⟩,⟨6188,63,5268319,83510956525984,0⟩,⟨6211,59,5691070,88190676664817,0⟩,⟨6163,53,5707936,93218448209274,0⟩]) (by decide +kernel)

theorem plan_ord8_24 : PlanB 24 8 :=
  ⟨5850,2900,17891,53,77121093254463025,card_ord8_24,pass_ord8_24_0⟩

private def ns_ord8_23 : List Node := [⟨543,1067824⟩,⟨3866,4030084⟩]
theorem card_ord8_23 : Card 23 8 5968 2900 18271 54 76445709609168020 := by
  have hp : pageMix 23 8 5968 2900 18271 54 109 855978 ns_ord8_23=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord8_23_0 : Coverage 23 8 5968 2900 2900 2900 8 8 18271 54 76445709609168020 3014633 5529564 0 8 :=
  agree (xs:=[⟨5941,79,3459500,65594705087557,0⟩,⟨6012,75,3810706,69619983620509,0⟩,⟨6089,72,4157402,73637756438100,0⟩,⟨6157,69,4510880,77726436529668,0⟩,⟨6215,66,4869390,81868478427154,0⟩,⟨6235,62,5238187,86069935694424,0⟩,⟨6305,60,5529563,90476711198582,0⟩]) (by decide +kernel)

theorem plan_ord8_23 : PlanB 23 8 :=
  ⟨5968,2900,18271,54,76445709609168020,card_ord8_23,pass_ord8_23_0⟩

end Aster71.Bevel
