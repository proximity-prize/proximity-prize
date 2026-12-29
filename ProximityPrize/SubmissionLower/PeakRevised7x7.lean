import ProximityPrize.SubmissionLower.PeakVariable7114
import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.RowLedger7115
import ProximityPrize.SubmissionLower.Slateord5_16
set_option Elab.async false
set_option linter.all false
section

set_option linter.all false
set_option maxHeartbeats 14000000
set_option maxRecDepth 38000
namespace Aster71.Bevel
open Swell
private def plan_ord7_7_fresh_prefix_band0_slope0_cover0_card_nodes : List Node := unpackNodes 397 0 1 19 88 397 6566170 0xc3a1bc3a15c3a0fc3a07c39ffc39f9c39f1c39e9c39dfc31fac39cdc39c5c39bbc39b1c39a7c399bc398fc3983c3975c318ac395bc394dc393dc392bc391bc390bc38f7c38e3c26b9bc7fabcbfbbc833bc437bc009bbba3bb6fdbb21bbacf1ba77db9a3eb9ba5b952db8e55b870fb7f55b771fb6e5db6509b53c6b5075b4513b38ddb2bc7b1db7b0e95afe47aecafad9afabe36aaee1a96afa7c61a5fbfa4083a1e699f91b9d0439a37996c4a93c6d9010b8bfb7877d9828cb7d1eb7728d70a13697ed617dc59535503df4680d3c22d312f9153410000100001 []
private theorem plan_ord7_7_fresh_prefix_band0_slope0_cover0_card : Card 7 7 83842 30013 534792 1038 576173675845154767621 := by
  have hp : pageMix 7 7 83842 30013 534792 1038 0 6367925 plan_ord7_7_fresh_prefix_band0_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band0_slope0_cover0 : Coverage 7 7 83842 30013 30013 30013 7 7 534792 1038 576173675845154767621 917497 1133057 0 7 :=
  agree (xs:=[⟨69924,1333,1062819,774404504219294361,0⟩,⟨69843,1297,1082479,778249528842640934,0⟩,⟨69987,1297,1102262,782214560604878708,0⟩,⟨70231,1300,1133056,788375450925954319,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band0_slope0_cover0_flex : FlexibleCoverage 7 7 917497 1133057 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band0_slope0_cover0_card plan_ord7_7_fresh_prefix_band0_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band0_slope0 : FlexibleCoverage 7 7 917497 1133057 0 7 :=
  plan_ord7_7_fresh_prefix_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band0 : FlexibleCoverage 7 7 917497 1133057 0 7 :=
  plan_ord7_7_fresh_prefix_band0_slope0
private def plan_ord7_7_fresh_prefix_band1_slope0_cover0_card_nodes : List Node := unpackNodes 363 0 1 19 88 363 5484151 0xb2ed7b26f6b26eeb26eab26e4b26deb26dab26d2b26cab26c6b26bcb26b6b26b0b26a6b269eb2696b268cb2682b2678b2670b2662b2658b2e2bb263eb2632b2626b2614b2608b25f6b25e4b25d4b25c0b25acb2596b2580aec14abeacabaaeab672ab1fcaad3eaa83aaa2e6a9d3ea9eafa90caa89f4a82a8a7adca7282a6990a5ff4a55a4a4a86a3e8ea319ea23a2a147aa040a9f22a9deb29c9749b23e998d297cee95e4a94301917368ee168c09688e3085648818407d360786ea7321a6d42666c485f9d657c404f32a45e7c3be7c313cc183920000000000 []
private theorem plan_ord7_7_fresh_prefix_band1_slope0_cover0_card : Card 7 7 74000 27384 413766 843 377567919821478737443 := by
  have hp : pageMix 7 7 74000 27384 413766 843 0 5302543 plan_ord7_7_fresh_prefix_band1_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band1_slope0_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1133057 1186189 0 7 :=
  agree (xs:=[⟨62375,1186,1152974,511070518802255054,0⟩,⟨62434,1187,1160820,512141328077888069,0⟩,⟨62481,1187,1167875,513091875016972054,0⟩,⟨62525,1187,1174480,513982567111578566,0⟩,⟨62567,1187,1180784,514833510920434574,0⟩,⟨62603,1187,1186188,515563464459707834,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1133057 1186189 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band1_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band1_slope0 : FlexibleCoverage 7 7 1133057 1186189 0 7 :=
  plan_ord7_7_fresh_prefix_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band1 : FlexibleCoverage 7 7 1133057 1186189 0 7 :=
  plan_ord7_7_fresh_prefix_band1_slope0
private def plan_ord7_7_fresh_prefix_band2_slope0_cover0_card_nodes : List Node := unpackNodes 399 0 1 19 88 399 6373483 0xc49c1c41dcc49b3c41ccc41c6c499bc41b4c41acc4981c419ac4190c4963c417ac4170c4943c4158c414cc491dc4130c4122c48f1c4104c40f4c48bfc40d0c40bcc4887c4092c407ec4843c404cc4032c47f3c3ffac3fdac2017bc24cbbd72bbfd1bb2dabad1cbae7dba088b99acb99cbb8a9ab89b3b797ab7010b6d49b5b2ab4f9ab4a65b35ccb276cb1f05b0722af506ae85facc12ab4eeaa287a8036a6236a47efa1d5a9f5e09d0bf99aac9661a931f18ec028a56685cb7801467a28873ecd6c7a664a8e5c5db52e6848f863e8053314e172120000100000 []
private theorem plan_ord7_7_fresh_prefix_band2_slope0_cover0_card : Card 7 7 81400 30122 509759 927 559966839085655702506 := by
  have hp : pageMix 7 7 81400 30122 509759 927 0 6174107 plan_ord7_7_fresh_prefix_band2_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band2_slope0_cover0 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1186189 1191062 0 7 :=
  agree (xs:=[⟨68894,1305,1191061,755778245906467600,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1186189 1191062 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band2_slope0_cover0_card plan_ord7_7_fresh_prefix_band2_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band2_slope0 : FlexibleCoverage 7 7 1186189 1191062 0 7 :=
  plan_ord7_7_fresh_prefix_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band2 : FlexibleCoverage 7 7 1186189 1191062 0 7 :=
  plan_ord7_7_fresh_prefix_band2_slope0
private def plan_ord7_7_fresh_prefix_band3_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17512842 0x217ca985d2fa174ac85d26a1748a85d1da1746285f0be1743a85d0921740e85cfe2173de85cf1a17b8785ce421737285cd4a1733485cc52172f085cb3217a8385c9fa1725485c8a2171f885c72a15d26819d8e0566281321a0422a80dd0a02bca807eca01a7b8015e1ff7407fa0d9fd84a7f1db1fb58a7e8a29f95c57de371f61fa7d2641f2f827c4e89ef5ce7b7445eb3767a3a41e66d478f001e0dc0776ef9dac8575ab11d2aea7395b9c99ae711be9bec8c6e25f1b23296a9589a22206646718f25c610b09781145ac2c55bfc852f21139f94499cd1111e83e7a70e0fdf317090a8e982297003db5c00000000000 []
private theorem plan_ord7_7_fresh_prefix_band3_slope0_cover0_card : Card 7 7 228660 82152 1390253 2832 32009529055679595758834 := by
  have hp : pageMix 7 7 228660 82152 1390253 2832 0 16968728 plan_ord7_7_fresh_prefix_band3_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band3_slope0_cover0 : Coverage 7 7 228660 82152 82152 82152 7 7 1390253 2832 32009529055679595758834 1191062 1198153 0 7 :=
  agree (xs:=[⟨192946,3571,1194956,44608869227290763928,0⟩,⟨193017,3572,1198152,44645351334161072400,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1191062 1198153 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band3_slope0_cover0_card plan_ord7_7_fresh_prefix_band3_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band3_slope0 : FlexibleCoverage 7 7 1191062 1198153 0 7 :=
  plan_ord7_7_fresh_prefix_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band3 : FlexibleCoverage 7 7 1191062 1198153 0 7 :=
  plan_ord7_7_fresh_prefix_band3_slope0
private def plan_ord7_7_fresh_prefix_band4_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17970193 0x217cab85d2ea174ac85d2621748885d1da1746085f0b61743885d0921740c85cfd2173dc85cf1217b8585ce321737085cd421733285cc3a172ee85cb2217a7f85c9ea1725082e07206c14818e2205a9681632e0475680f3fa0321e809aba01aa68037da0081f7fc9e1fe3907f4f39fc3227ec5e1f9ebe7e2b79f7d217d7d09f47547cb749f12987bd601ed65c7af0d5e912e79aae1e415a785321de4b076c2e9d7f6774ee01cf95872c5a9c631e7036e1bb0786d29f1ae1136980e99d9d06518698a3b45fc43972c825965f5566885186e934402482f510b7e63d1d58dbcd3303cb0a496c21a890399ce00000000000 []
private theorem plan_ord7_7_fresh_prefix_band4_slope0_cover0_card : Card 7 7 226373 82152 1473668 3001 31856883876044778200573 := by
  have hp : pageMix 7 7 226373 82152 1473668 3001 0 17426385 plan_ord7_7_fresh_prefix_band4_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band4_slope0_cover0_part0 : Coverage 7 7 226373 82152 82152 82152 7 7 1473668 3001 31856883876044778200573 1198153 1215857 0 7 :=
  agree (xs:=[⟨191363,3568,1200896,43720125942279434109,0⟩,⟨191279,3549,1203357,43747747455571049142,0⟩,⟨190819,3477,1205661,43772558060307440352,0⟩,⟨190861,3477,1207814,43796247628866102301,0⟩,⟨190901,3477,1209865,43818815222427609916,0⟩,⟨191124,3503,1211886,43841953180440844188,0⟩,⟨191163,3503,1213871,43863968257255299046,0⟩,⟨191202,3503,1215856,43885988987575115044,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band4_slope0_cover0_part1 : Coverage 7 7 226373 82152 82152 82152 7 7 1473668 3001 31856883876044778200573 1215857 1240976 0 7 :=
  agree (xs:=[⟨191241,3503,1217840,43908015370235566422,0⟩,⟨191279,3503,1219774,43929482409541801953,0⟩,⟨191251,3487,1224155,43976954897342879621,0⟩,⟨191321,3487,1227734,44016535317544395438,0⟩,⟨191380,3487,1230750,44049910082340603686,0⟩,⟨191432,3487,1233409,44079335837813584683,0⟩,⟨191479,3487,1235811,44105940823783550800,0⟩,⟨191580,3487,1240975,44163140954999442411,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band4_slope0_cover0_part2 : Coverage 7 7 226373 82152 82152 82152 7 7 1473668 3001 31856883876044778200573 1240976 1248440 0 7 :=
  agree (xs:=[⟨191660,3487,1245065,44208474825451784001,0⟩,⟨191726,3487,1248439,44245893119025100177,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band4_slope0_cover0 : Coverage 7 7 226373 82152 82152 82152 7 7 1473668 3001 31856883876044778200573 1198153 1248440 0 7 :=
  ((plan_ord7_7_fresh_prefix_band4_slope0_cover0_part0.join plan_ord7_7_fresh_prefix_band4_slope0_cover0_part1).join plan_ord7_7_fresh_prefix_band4_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_prefix_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1198153 1248440 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band4_slope0_cover0_card plan_ord7_7_fresh_prefix_band4_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band4_slope0 : FlexibleCoverage 7 7 1198153 1248440 0 7 :=
  plan_ord7_7_fresh_prefix_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band4 : FlexibleCoverage 7 7 1198153 1248440 0 7 :=
  plan_ord7_7_fresh_prefix_band4_slope0
private theorem plan_ord7_7_fresh_prefix_band5_slope0_cover0 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1248440 1257003 0 7 :=
  agree (xs:=[⟨69099,1267,1257002,768605995423729464,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1248440 1257003 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band2_slope0_cover0_card plan_ord7_7_fresh_prefix_band5_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band5_slope0 : FlexibleCoverage 7 7 1248440 1257003 0 7 :=
  plan_ord7_7_fresh_prefix_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band5 : FlexibleCoverage 7 7 1248440 1257003 0 7 :=
  plan_ord7_7_fresh_prefix_band5_slope0
private theorem plan_ord7_7_fresh_prefix_band6_slope0_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1257003 1304738 0 7 :=
  agree (xs:=[⟨62868,1152,1264615,525994764218257007,0⟩,⟨62913,1152,1271574,526924576460433529,0⟩,⟨62955,1152,1278070,527793154630271761,0⟩,⟨62995,1152,1284257,528621047738178081,0⟩,⟨63084,1153,1296856,530299548751889239,0⟩,⟨63135,1153,1304737,531357767070094849,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1257003 1304738 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band6_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band6_slope0 : FlexibleCoverage 7 7 1257003 1304738 0 7 :=
  plan_ord7_7_fresh_prefix_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band6 : FlexibleCoverage 7 7 1257003 1304738 0 7 :=
  plan_ord7_7_fresh_prefix_band6_slope0
private theorem plan_ord7_7_fresh_prefix_band7_slope0_cover0_part0 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1304738 1351693 0 7 :=
  agree (xs:=[⟨69496,1268,1311762,779326363348780009,0⟩,⟨69542,1268,1318226,780599046050381577,0⟩,⟨69585,1268,1324268,781789677429003492,0⟩,⟨69626,1268,1330030,782925784672667879,0⟩,⟨69666,1268,1335650,784034984914974139,0⟩,⟨69705,1268,1341131,785117218172850772,0⟩,⟨69744,1268,1346611,786200204299556445,0⟩,⟨69788,1269,1351692,787200551602073775,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band7_slope0_cover0_part1 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1351693 1367849 0 7 :=
  agree (xs:=[⟨69817,1269,1355764,788006852880711972,0⟩,⟨69840,1269,1358993,788646628696622017,0⟩,⟨69868,1270,1361815,789203167883572587,0⟩,⟨69883,1270,1363920,789620701888064824,0⟩,⟨69895,1270,1365604,789954809060778512,0⟩,⟨69904,1270,1366866,790205436079386453,0⟩,⟨69911,1270,1367848,790400395838518032,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band7_slope0_cover0 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1304738 1367849 0 7 :=
  (plan_ord7_7_fresh_prefix_band7_slope0_cover0_part0.join plan_ord7_7_fresh_prefix_band7_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_prefix_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1304738 1367849 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band2_slope0_cover0_card plan_ord7_7_fresh_prefix_band7_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band7_slope0 : FlexibleCoverage 7 7 1304738 1367849 0 7 :=
  plan_ord7_7_fresh_prefix_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band7 : FlexibleCoverage 7 7 1304738 1367849 0 7 :=
  plan_ord7_7_fresh_prefix_band7_slope0
private def plan_ord7_7_fresh_prefix_band8_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17382697 0x217c2b85d0f21742685d052173fc85cfa2173d285ee5e173a085ce1a1736c85cd421733485cc5a17ad385cb52172b485ca3a1726885c90a1721a85c7ba1799f85c64a1716085c4b2170f485c2f21707e85e07616ffa85bed216f6885bc5a16ec483f65201fa7802b49ffccc7fb7d1fde427f3671fbbf67ea4e1f9cb77e0049f697c7d4591f37a87c7091efeac7b995debd247a62b1e716a791c51e195a779f99db94975e081d38f273d0a1ca924715cd9bfd946e6d79b35ef6ae431a36b4669c81908cc616861799425b26a55d962535a693b9ee4a063112bea3edf70e27f131c9f8aa2b822dc803ef0200000000000 []
private theorem plan_ord7_7_fresh_prefix_band8_slope0_cover0_card : Card 7 7 222000 82152 1390253 2529 30979748793709905478141 := by
  have hp : pageMix 7 7 222000 82152 1390253 2529 0 16838526 plan_ord7_7_fresh_prefix_band8_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band8_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1390253 2529 30979748793709905478141 1367849 1370482 0 7 :=
  agree (xs:=[⟨190702,3465,1369350,43745204633116810427,0⟩,⟨190724,3465,1370481,43757638427990794515,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1367849 1370482 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band8_slope0_cover0_card plan_ord7_7_fresh_prefix_band8_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band8_slope0 : FlexibleCoverage 7 7 1367849 1370482 0 7 :=
  plan_ord7_7_fresh_prefix_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band8 : FlexibleCoverage 7 7 1367849 1370482 0 7 :=
  plan_ord7_7_fresh_prefix_band8_slope0
private def plan_ord7_7_fresh_prefix_band9_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17574987 0x217ce385d3da174e685d35a174c685d2d2174a485f1be1747e85d1aa1745685d1021742a85d04a17bd785cf8a173c485ceaa1738e85cdba1734e85ccba17ae985cb92172c082acba0779a81bdaa066d68195c6054608129d20400480d43a0298080755201807800bb9ff49e7f95e9fd5767f11f9fb27c7e7d81f92777dd5b9f5e667d1761f2ba07c3e59ef1967b6295eaeda7a26f1e61c878dad9e08367757c1da66d759179d2434737989c924670fcd1be4606e03a1b1a256a6fc1a183c661d098e79060de197756c5a92955b36c52bfb1392d84969d9105563e4988e0437314540a84d82275603d20c00000000000 []
private theorem plan_ord7_7_fresh_prefix_band9_slope0_cover0_card : Card 7 7 219780 82152 1429457 3001 30687111008123431395522 := by
  have hp : pageMix 7 7 219780 82152 1429457 3001 0 17030955 plan_ord7_7_fresh_prefix_band9_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band9_slope0_cover0 : Coverage 7 7 219780 82152 82152 82152 7 7 1429457 3001 30687111008123431395522 1370482 1371952 0 7 :=
  agree (xs:=[⟨189089,3461,1371951,42852014997382347301,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1370482 1371952 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band9_slope0_cover0_card plan_ord7_7_fresh_prefix_band9_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band9_slope0 : FlexibleCoverage 7 7 1370482 1371952 0 7 :=
  plan_ord7_7_fresh_prefix_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band9 : FlexibleCoverage 7 7 1370482 1371952 0 7 :=
  plan_ord7_7_fresh_prefix_band9_slope0
private def plan_ord7_7_fresh_prefix_band10_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17489348 0x217d0385d45a1750a85d3e2174ea85d36a174ca85f256174a685d2521747e85d1b21745685d10217c0785d042173f685cf7a173c085ce9a1738685cd9a17b2585339a0893882074207a1281c7d20697481a0960572a81355a042fe80e08202cae80827a01b6f8019d9ff8447fa511fd9647f2241fb6b87e8f11f970b7de8c1f63587d2c01f31007c54c1ef76e7b7b05eb53c7a4199e68c278f809e0fdc7777d1daed575b4c1d2d7273a059c9c78712799bef9a6e32c1b26856aa399a25ca6655c18f658611b91785585ad45d5c4485304593a42e49af311166e3e8bf0e1407318000a921022a2f83dece00000000000 []
private theorem plan_ord7_7_fresh_prefix_band10_slope0_cover0_card : Card 7 7 219780 82152 1415162 3061 30647974007768006761518 := by
  have hp : pageMix 7 7 219780 82152 1415162 3061 0 16945259 plan_ord7_7_fresh_prefix_band10_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band10_slope0_cover0 : Coverage 7 7 219780 82152 82152 82152 7 7 1415162 3061 30647974007768006761518 1371952 1375971 0 7 :=
  agree (xs:=[⟨189123,3462,1373292,42866543268930698589,0⟩,⟨189142,3462,1374271,42877161644741692769,0⟩,⟨189156,3462,1374992,42884986555041750417,0⟩,⟨189167,3462,1375558,42891135201130069741,0⟩,⟨189175,3462,1375970,42895607221344310237,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1371952 1375971 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band10_slope0_cover0_card plan_ord7_7_fresh_prefix_band10_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band10_slope0 : FlexibleCoverage 7 7 1371952 1375971 0 7 :=
  plan_ord7_7_fresh_prefix_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band10 : FlexibleCoverage 7 7 1371952 1375971 0 7 :=
  plan_ord7_7_fresh_prefix_band10_slope0
private def plan_ord7_7_fresh_prefix_band11_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17418079 0x217d0d85d4821751285d412174f485d39a174d485f286174b285d27a1748c85d1e21746285d13a17c1385d07a1740685cfb2173d285ced21739685cde217b3585274a08b24820f3207c1c81d04206ba081a98e0597a813eea0457680eaba02f50808d6201e43802581ffb4c7fb1a1fdca67f2fc9fba3a7e9da9f9ad77df881f67747d3d21f35747c6759efc487b8f4deba867a57c1e6e8c791049e1636779269db5d375d201d352273c099ca4f0714b31bf8f06e5a01b30d16aceb9a31166684f9902a8614ed1792a05b0b455d258533db93b2ac49e929124bc3ec388e214931b138a9d2622c9383e99600000000000 []
private theorem plan_ord7_7_fresh_prefix_band11_slope0_cover0_card : Card 7 7 219780 82152 1403320 3061 30617752805855683392601 := by
  have hp : pageMix 7 7 219780 82152 1403320 3061 0 16873942 plan_ord7_7_fresh_prefix_band11_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_prefix_band11_slope0_cover0 : Coverage 7 7 219780 82152 82152 82152 7 7 1403320 3061 30617752805855683392601 1375971 1376537 0 7 :=
  agree (xs:=[⟨189181,3462,1376279,42898961389909687789,0⟩,⟨189186,3462,1376536,42901756630820233207,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1375971 1376537 0 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band11_slope0_cover0_card plan_ord7_7_fresh_prefix_band11_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band11_slope0 : FlexibleCoverage 7 7 1375971 1376537 0 7 :=
  plan_ord7_7_fresh_prefix_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band11 : FlexibleCoverage 7 7 1375971 1376537 0 7 :=
  plan_ord7_7_fresh_prefix_band11_slope0
private theorem plan_ord7_7_fresh_prefix_band12_slope0_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1376537 1378231 0 0 :=
  agree (xs:=[⟨63636,1156,1378448,541069612003478750,6331⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope0_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope0 : FlexibleCoverage 7 7 1376537 1378231 0 0 :=
  plan_ord7_7_fresh_prefix_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope1_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1376537 1378231 1 1 :=
  agree (xs:=[⟨63636,1156,1378448,541089468212549482,6377⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope1_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope1_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope1 : FlexibleCoverage 7 7 1376537 1378231 1 1 :=
  plan_ord7_7_fresh_prefix_band12_slope1_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope2_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1376537 1378231 2 2 :=
  agree (xs:=[⟨63636,1156,1378448,541108852890737254,6437⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope2_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope2_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope2 : FlexibleCoverage 7 7 1376537 1378231 2 2 :=
  plan_ord7_7_fresh_prefix_band12_slope2_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope3_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1376537 1378231 3 3 :=
  agree (xs:=[⟨63636,1156,1378448,541126423989342336,6531⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope3_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope3_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope3 : FlexibleCoverage 7 7 1376537 1378231 3 3 :=
  plan_ord7_7_fresh_prefix_band12_slope3_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope4_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1376537 1378231 4 4 :=
  agree (xs:=[⟨63628,1155,1378447,541140420367749776,6691⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope4_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope4_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope4 : FlexibleCoverage 7 7 1376537 1378231 4 4 :=
  plan_ord7_7_fresh_prefix_band12_slope4_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope5_cover0 : Coverage 7 7 74000 27384 27384 27384 7 7 413766 843 377567919821478737443 1376537 1378231 5 5 :=
  agree (xs:=[⟨63628,1155,1378447,541141977888962847,7048⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope5_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band1_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope5_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope5 : FlexibleCoverage 7 7 1376537 1378231 5 5 :=
  plan_ord7_7_fresh_prefix_band12_slope5_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope6_cover0 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1376537 1378231 6 6 :=
  agree (xs:=[⟨69985,1270,1378231,792169850399122971,8673⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope6_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band2_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope6_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope6 : FlexibleCoverage 7 7 1376537 1378231 6 6 :=
  plan_ord7_7_fresh_prefix_band12_slope6_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12_slope7_cover0 : Coverage 7 7 81400 30122 30122 30122 7 7 509759 927 559966839085655702506 1376537 1378231 7 7 :=
  agree (xs:=[⟨69977,1269,1378230,792118051581302611,9617⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_prefix_band12_slope7_cover0_flex : FlexibleCoverage 7 7 1376537 1378231 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band2_slope0_cover0_card plan_ord7_7_fresh_prefix_band12_slope7_cover0
private theorem plan_ord7_7_fresh_prefix_band12_slope7 : FlexibleCoverage 7 7 1376537 1378231 7 7 :=
  plan_ord7_7_fresh_prefix_band12_slope7_cover0_flex
private theorem plan_ord7_7_fresh_prefix_band12 : FlexibleCoverage 7 7 1376537 1378231 0 7 :=
  (((((((plan_ord7_7_fresh_prefix_band12_slope0.stack plan_ord7_7_fresh_prefix_band12_slope1).stack plan_ord7_7_fresh_prefix_band12_slope2).stack plan_ord7_7_fresh_prefix_band12_slope3).stack plan_ord7_7_fresh_prefix_band12_slope4).stack plan_ord7_7_fresh_prefix_band12_slope5).stack plan_ord7_7_fresh_prefix_band12_slope6).stack plan_ord7_7_fresh_prefix_band12_slope7)
private theorem plan_ord7_7_fresh_prefix : FlexibleCoverage 7 7 917497 1378231 0 7 :=
  ((((((((((((plan_ord7_7_fresh_prefix_band0.join plan_ord7_7_fresh_prefix_band1).join plan_ord7_7_fresh_prefix_band2).join plan_ord7_7_fresh_prefix_band3).join plan_ord7_7_fresh_prefix_band4).join plan_ord7_7_fresh_prefix_band5).join plan_ord7_7_fresh_prefix_band6).join plan_ord7_7_fresh_prefix_band7).join plan_ord7_7_fresh_prefix_band8).join plan_ord7_7_fresh_prefix_band9).join plan_ord7_7_fresh_prefix_band10).join plan_ord7_7_fresh_prefix_band11).join plan_ord7_7_fresh_prefix_band12)
private def plan_ord7_7_fresh_s0_band0_slope0_cover0_card_nodes : List Node := unpackNodes 1023 0 1 20 88 1023 16256014 0x7dd89feec37f760ffbb01fdb863eebd3f75d9fbae6fdb77beeb5bf759dfbac5fdd5e7edb15f7555fba9ffdd4afeda6df74fffba72fd77e7d5015ea9c1f51c3fa740fd2c6be876cf43cdf9ff1fcef23e6756f32f2f97187ca4bbe47d1f1a9378c407c493fe178df011c77ec6fbd733ddb23ee11d76dc7fb46b3d8e4bebbe9f561fba8c63d2ab7e86a0f399939973fca6fde3fbef1533f83f41bf4adddf30ee0d7f678a9afd15d5842e972e73f4dd99c29c96abe2cd57059bf792b6b7a78d9006eaf0cb496e49d489ca75fe2ef570361976a0d357075785b6a0d3141d950f0ae40000200001 []
private theorem plan_ord7_7_fresh_s0_band0_slope0_cover0_card : Card 7 7 204443 77222 1306837 3001 23591302477066170859236 := by
  have hp : pageMix 7 7 204443 77222 1306837 3001 0 15744792 plan_ord7_7_fresh_s0_band0_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band0_slope0_cover0 : Coverage 7 7 204443 77222 77222 77222 7 7 1306837 3001 23591302477066170859236 1378231 1388895 0 0 :=
  agree (xs:=[⟨176494,3256,1388894,32847094265206587663,18475⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1388895 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band0_slope0_cover0_card plan_ord7_7_fresh_s0_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band0_slope0 : FlexibleCoverage 7 7 1378231 1388895 0 0 :=
  plan_ord7_7_fresh_s0_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band0 : FlexibleCoverage 7 7 1378231 1388895 0 0 :=
  plan_ord7_7_fresh_s0_band0_slope0
private def plan_ord7_7_fresh_s0_band1_slope0_cover0_card_nodes : List Node := unpackNodes 1023 0 1 20 88 1023 16838301 0x7dd45feea0bf74f3fba6ffdb3bbee96bf74a1fba44fdb253ee8b7f743ffba13fdd027ed821f73cffb9d8fdce3fed721f7349fb992fdcbf7ed5edf72a9fb93dfdc937ee437f6a08fb8d7fdc5d7ee273f691afb859f9f247c7abfe321df0f5b786707c1923dfe9def434778137b9f8fdbe43ed220765fb7b05d3d6c85eaa54f4cf8ba3ff7d02d7e71d0f2ebcb93c57c7771e26dbf082cf7d229bbb6fdc12ded11975f499ab7bbd33dae8413f354ad94819c6aa1e15caef992f72e72b464fd7503ea11fb424c699a65c8a06e204d6fc2797320233c5556bf6e9b4033f72b0db44c0000200001 []
private theorem plan_ord7_7_fresh_s0_band1_slope0_cover0_card : Card 7 7 208680 77222 1390253 2529 24352395422129085328984 := by
  have hp : pageMix 7 7 208680 77222 1390253 2529 0 16327442 plan_ord7_7_fresh_s0_band1_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band1_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1388895 1396713 0 0 :=
  agree (xs:=[⟨178998,3163,1396712,34372491820582638466,16179⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1388895 1396713 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s0_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band1_slope0 : FlexibleCoverage 7 7 1388895 1396713 0 0 :=
  plan_ord7_7_fresh_s0_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band1 : FlexibleCoverage 7 7 1388895 1396713 0 0 :=
  plan_ord7_7_fresh_s0_band1_slope0
private def plan_ord7_7_fresh_s0_band2_slope0_cover0_card_nodes : List Node := unpackNodes 1200 0 1 21 88 1200 18099978 0x24e54d9394e64dd4493943e4e4f99374124e4cb9392c64dcba9391f64e46193719a4e42793901e4dc08938f164e39f936e7a4e355938cae4db24938b564e2a5936a624e24193882e4d9f493865e4e1579364da4e0cf9382164d85a937f8e4df8b935d4a4decb9379864d6169375ee45f258cf272332958c61ba30c138bdbbe2d8f68b21662ae9f8a2eea2759b8957c622c9c883d1e1e7c786d7ba18f0185740e11fb683af460ab93817a6a018eb7f1405f62487c0f3de9461784c59d91bf73edddc4ef86e719dacf616799198ef1b5f5a6569b1255216d3cd8548a7f90680739eddcc66ce28cfbc50a6100000000001 []
private theorem plan_ord7_7_fresh_s0_band2_slope0_cover0_card : Card 7 7 235320 90564 1390253 2529 43323303945494594687855 := by
  have hp : pageMix 7 7 235320 90564 1390253 2529 0 17499639 plan_ord7_7_fresh_s0_band2_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band2_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1396713 1402509 0 0 :=
  agree (xs:=[⟨202958,3689,1402508,59918369092508312880,22772⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1396713 1402509 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s0_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band2_slope0 : FlexibleCoverage 7 7 1396713 1402509 0 0 :=
  plan_ord7_7_fresh_s0_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band2 : FlexibleCoverage 7 7 1396713 1402509 0 0 :=
  plan_ord7_7_fresh_s0_band2_slope0
private def plan_ord7_7_fresh_s0_band3_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17119331 0x217c5b85d1aa1745685d11a1743085d06a1740685ef3e173d885cf02173a885ce3a1737085cd5a17b1785cc62172f885cb62172b285ca421726885c902179f385c7a2171ba85c6221715685c482170e485e21e1706a85c09a16fe085be5216f4483ad1a02a0780563a007ea7fe5f9fea367f6819fc8d87eda79faaa77e3a39f78927d8469f48067cb4e1f10807be3dded09a7ab411e86b2797579e30b4780181dd2f9764c49d553a744761cc85671dfe9c20006efe19b5beb6b8369a606a674b01936586226197ca765bf23560d9a542f913efd84ade19161443faf08e5981328238acc3e236c084184600000000000 []
private theorem plan_ord7_7_fresh_s0_band3_slope0_cover0_card : Card 7 7 208680 82152 1390253 2529 28867577726858454743910 := by
  have hp : pageMix 7 7 208680 82152 1390253 2529 0 16575044 plan_ord7_7_fresh_s0_band3_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band3_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1402509 1407043 0 0 :=
  agree (xs:=[⟨180584,3335,1407042,38713287317202030021,21657⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1402509 1407043 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s0_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band3_slope0 : FlexibleCoverage 7 7 1402509 1407043 0 0 :=
  plan_ord7_7_fresh_s0_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band3 : FlexibleCoverage 7 7 1402509 1407043 0 0 :=
  plan_ord7_7_fresh_s0_band3_slope0
private theorem plan_ord7_7_fresh_s0_band4_slope0_cover0_part0 : Coverage 7 7 204443 77222 77222 77222 7 7 1306837 3001 23591302477066170859236 1407043 1446347 0 0 :=
  agree (xs:=[⟨176100,3159,1410744,33040537221637303624,0⟩,⟨176156,3159,1413904,33066338005917470576,0⟩,⟨176206,3159,1416726,33089382896894511126,0⟩,⟨176313,3159,1422764,33138725816571563020,0⟩,⟨176356,3154,1427524,33177026358626322816,0⟩,⟨176425,3154,1431424,33208883312448203312,0⟩,⟨176576,3154,1439959,33278652250636770236,0⟩,⟨176689,3154,1446346,33330910993860193468,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band4_slope0_cover0_part1 : Coverage 7 7 204443 77222 77222 77222 7 7 1306837 3001 23591302477066170859236 1446347 1503293 0 0 :=
  agree (xs:=[⟨176777,3154,1451320,33371636237151990400,0⟩,⟨176966,3154,1462002,33459631525288849625,0⟩,⟨177130,3157,1469829,33524111303682491066,0⟩,⟨177235,3157,1475758,33572845936152146974,0⟩,⟨177317,3157,1480388,33610929685358526530,0⟩,⟨177511,3159,1490369,33693672624208825084,0⟩,⟨177641,3159,1497705,33754166244330158964,0⟩,⟨177740,3159,1503292,33800270312699691584,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band4_slope0_cover0_part2 : Coverage 7 7 204443 77222 77222 77222 7 7 1306837 3001 23591302477066170859236 1503293 1517232 0 0 :=
  agree (xs:=[⟨177818,3159,1507694,33836719888777093173,0⟩,⟨177987,3159,1517231,33915953353849899395,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band4_slope0_cover0 : Coverage 7 7 204443 77222 77222 77222 7 7 1306837 3001 23591302477066170859236 1407043 1517232 0 0 :=
  ((plan_ord7_7_fresh_s0_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s0_band4_slope0_cover0_part1).join plan_ord7_7_fresh_s0_band4_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s0_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1407043 1517232 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band0_slope0_cover0_card plan_ord7_7_fresh_s0_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band4_slope0 : FlexibleCoverage 7 7 1407043 1517232 0 0 :=
  plan_ord7_7_fresh_s0_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band4 : FlexibleCoverage 7 7 1407043 1517232 0 0 :=
  plan_ord7_7_fresh_s0_band4_slope0
private theorem plan_ord7_7_fresh_s0_band5_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1517232 1535087 0 0 :=
  agree (xs:=[⟨183077,3346,1535086,39997523977492750538,20137⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1517232 1535087 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s0_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band5_slope0 : FlexibleCoverage 7 7 1517232 1535087 0 0 :=
  plan_ord7_7_fresh_s0_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band5 : FlexibleCoverage 7 7 1517232 1535087 0 0 :=
  plan_ord7_7_fresh_s0_band5_slope0
private def plan_ord7_7_fresh_s0_band6_slope0_cover0_card_nodes : List Node := unpackNodes 1064 0 1 21 88 1064 17014638 0x20b7a982de660b78582be520b75f82dd260b73382bd020b70582dbbe0aef682daee0b69f82da060ae8882d9160b62582d80e0ae0282d6ee0b59582b6320b54182d4560b4e582b35a0b47f82d1260b40f82afda0b39382cd3e0ab2a82caf5feba17dba1df5aa67d54bdf476d7ce37df21fe7c64b5f07dd7bb839ee1f77b34bdeb7077a6039e863379acdde4e5578a071e0e2377a98ddbcc07669bdd6d9b74f485d01a6733eb5c91bf713945bfe1a6ed25db5cc16bd849a9305687bed99f4d6432c9877bb5f329d70fd358e8c1559c9517215341724852750c66b3d6a2cdcd4630a244a633d220b1c3d6b800000400001 []
private theorem plan_ord7_7_fresh_s0_band6_slope0_cover0_card : Card 7 7 208680 80311 1390253 2529 27122410412375290670469 := by
  have hp : pageMix 7 7 208680 80311 1390253 2529 0 16483019 plan_ord7_7_fresh_s0_band6_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band6_slope0_cover0 : Coverage 7 7 208680 80311 80311 80311 7 7 1390253 2529 27122410412375290670469 1535087 1545790 0 0 :=
  agree (xs:=[⟨182724,3284,1545789,38406576381429568064,18758⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1535087 1545790 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band6_slope0_cover0_card plan_ord7_7_fresh_s0_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band6_slope0 : FlexibleCoverage 7 7 1535087 1545790 0 0 :=
  plan_ord7_7_fresh_s0_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band6 : FlexibleCoverage 7 7 1535087 1545790 0 0 :=
  plan_ord7_7_fresh_s0_band6_slope0
private def plan_ord7_7_fresh_s0_band7_slope0_cover0_card_nodes : List Node := unpackNodes 1132 0 1 21 88 1132 17304124 0x22cea98b3a5e2ce838b1a4a2ce5d8b39262c6548b38762ce078b183a2cdd58b36ee2cda18b16922cd678b351e2c54a8b34162cce38b13822cc978b31be2c4688b30662cbeb8b2eee2c3a88b2d462cb198b0bfa2ca9d8b29662c2368b27262c9798b052a2c8cb893fa6167ed85489214a9784ea6612220845e661046983a2320da3d830bf60a2c8823e660731f81523e02c748041a5fea517ee821f94c77d927df295c7bdeadeb9df79be79e2ceb77714dd83f7747179cb835710a0dbba626cc465a922967713191f05611a3d751645933a5526d14f88d52791043d89cf4bc135ecc8b8e5325f7244981000000400001 []
private theorem plan_ord7_7_fresh_s0_band7_slope0_cover0_card : Card 7 7 208680 85438 1390253 2529 32162393567934699063524 := by
  have hp : pageMix 7 7 208680 85438 1390253 2529 0 16738037 plan_ord7_7_fresh_s0_band7_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band7_slope0_cover0 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 1545790 1559376 0 0 :=
  agree (xs:=[⟨184465,3462,1553557,43310707466470907852,22624⟩,⟨184587,3463,1559375,43375875455796454133,22687⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1545790 1559376 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band7_slope0_cover0_card plan_ord7_7_fresh_s0_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band7_slope0 : FlexibleCoverage 7 7 1545790 1559376 0 0 :=
  plan_ord7_7_fresh_s0_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band7 : FlexibleCoverage 7 7 1545790 1559376 0 0 :=
  plan_ord7_7_fresh_s0_band7_slope0
private theorem plan_ord7_7_fresh_s0_band8_slope0_cover0 : Coverage 7 7 208680 80311 80311 80311 7 7 1390253 2529 27122410412375290670469 1559376 1595461 0 0 :=
  agree (xs:=[⟨182552,3228,1563918,38599465275956033688,0⟩,⟨182619,3228,1567618,38634272001637202886,0⟩,⟨182595,3219,1570802,38663895728317357851,0⟩,⟨182499,3195,1577596,38726297609517283476,0⟩,⟨182629,3199,1582810,38775213285524205396,0⟩,⟨182704,3199,1586989,38814263283748290459,0⟩,⟨182856,3199,1595460,38893463178698389192,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1559376 1595461 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band6_slope0_cover0_card plan_ord7_7_fresh_s0_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band8_slope0 : FlexibleCoverage 7 7 1559376 1595461 0 0 :=
  plan_ord7_7_fresh_s0_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band8 : FlexibleCoverage 7 7 1559376 1595461 0 0 :=
  plan_ord7_7_fresh_s0_band8_slope0
private def plan_ord7_7_fresh_s0_band9_slope0_cover0_card_nodes : List Node := unpackNodes 288 0 1 19 88 288 3751019 0x8e13b8e1398d9588e1358e1318d9508e12b8d94a8e1278e1218d9408e11d8d9388e1158e10f8d92e8e1078e1038d9208e0f98d9168e0ef8e0e98d9048e0dd8d8f88e0cf8e0c78d8e28e0b78e0b18d8c88e09d8d8b48e0878e07d8d8928e06589d0289bf18991b88e7a892e1887e288bd5887f587c4487f6587aa586e1087019862c4863e785d0f84e4884dab83da883b8d8313f81eca819b980c377f6547ed137d4167c7157b0e17917c77cb37576673b6f7149d6e2d86b7c56801d63bc85fa635a54c5501b4eaa7475863fbe736eaa2db431bfd10000000001 []
private theorem plan_ord7_7_fresh_s0_band9_slope0_cover0_card : Card 7 7 55500 21770 248259 632 137390884612026458864 := by
  have hp : pageMix 7 7 55500 21770 248259 632 0 3606440 plan_ord7_7_fresh_s0_band9_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s0_band9_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1595461 1602768 0 0 :=
  agree (xs:=[⟨48727,857,1602767,202225271106365734,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1595461 1602768 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s0_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band9_slope0 : FlexibleCoverage 7 7 1595461 1602768 0 0 :=
  plan_ord7_7_fresh_s0_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band9 : FlexibleCoverage 7 7 1595461 1602768 0 0 :=
  plan_ord7_7_fresh_s0_band9_slope0
private theorem plan_ord7_7_fresh_s0_band10_slope0_cover0_part0 : Coverage 7 7 208680 80311 80311 80311 7 7 1390253 2529 27122410412375290670469 1602768 1658910 0 0 :=
  agree (xs:=[⟨183217,3213,1608334,39016064547670736788,0⟩,⟨183296,3213,1612717,39057321469279452320,0⟩,⟨183307,3196,1622157,39143036121117480716,0⟩,⟨183432,3196,1629129,39208428416446737774,0⟩,⟨183584,3202,1634452,39259732840184103560,0⟩,⟨183776,3202,1645141,39360341438571459296,0⟩,⟨183917,3202,1652991,39434304883327327010,0⟩,⟨184052,3205,1658909,39491002925136521291,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band10_slope0_cover0_part1 : Coverage 7 7 208680 80311 80311 80311 7 7 1390253 2529 27122410412375290670469 1658910 1673205 0 0 :=
  agree (xs:=[⟨184135,3205,1663526,39534603033897372615,0⟩,⟨184309,3205,1673204,39626080660825096201,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band10_slope0_cover0 : Coverage 7 7 208680 80311 80311 80311 7 7 1390253 2529 27122410412375290670469 1602768 1673205 0 0 :=
  (plan_ord7_7_fresh_s0_band10_slope0_cover0_part0.join plan_ord7_7_fresh_s0_band10_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s0_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1602768 1673205 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band6_slope0_cover0_card plan_ord7_7_fresh_s0_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band10_slope0 : FlexibleCoverage 7 7 1602768 1673205 0 0 :=
  plan_ord7_7_fresh_s0_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band10 : FlexibleCoverage 7 7 1602768 1673205 0 0 :=
  plan_ord7_7_fresh_s0_band10_slope0
private theorem plan_ord7_7_fresh_s0_band11_slope0_cover0 : Coverage 7 7 204443 77222 77222 77222 7 7 1306837 3001 23591302477066170859236 1673205 1680382 0 0 :=
  agree (xs:=[⟨180074,3076,1680381,35258222461673426901,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1673205 1680382 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band0_slope0_cover0_card plan_ord7_7_fresh_s0_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band11_slope0 : FlexibleCoverage 7 7 1673205 1680382 0 0 :=
  plan_ord7_7_fresh_s0_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band11 : FlexibleCoverage 7 7 1673205 1680382 0 0 :=
  plan_ord7_7_fresh_s0_band11_slope0
private theorem plan_ord7_7_fresh_s0_band12_slope0_cover0 : Coverage 7 7 208680 80311 80311 80311 7 7 1390253 2529 27122410412375290670469 1680382 1685849 0 0 :=
  agree (xs:=[⟨184478,3199,1685848,39743467474148939951,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1680382 1685849 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band6_slope0_cover0_card plan_ord7_7_fresh_s0_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band12_slope0 : FlexibleCoverage 7 7 1680382 1685849 0 0 :=
  plan_ord7_7_fresh_s0_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band12 : FlexibleCoverage 7 7 1680382 1685849 0 0 :=
  plan_ord7_7_fresh_s0_band12_slope0
private theorem plan_ord7_7_fresh_s0_band13_slope0_cover0 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 1685849 1722759 0 0 :=
  agree (xs:=[⟨185754,3322,1690172,44866378626003609389,0⟩,⟨185928,3322,1699509,44969995718536565956,0⟩,⟨186056,3322,1706378,45046291611636266564,0⟩,⟨186183,3325,1711606,45104150091672670374,0⟩,⟨186391,3325,1722758,45228335309949937742,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1685849 1722759 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band7_slope0_cover0_card plan_ord7_7_fresh_s0_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band13_slope0 : FlexibleCoverage 7 7 1685849 1722759 0 0 :=
  plan_ord7_7_fresh_s0_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band13 : FlexibleCoverage 7 7 1685849 1722759 0 0 :=
  plan_ord7_7_fresh_s0_band13_slope0
private theorem plan_ord7_7_fresh_s0_band14_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1722759 1749921 0 0 :=
  agree (xs:=[⟨185316,3202,1730879,41982666016128388468,0⟩,⟨185426,3202,1737003,42043832377542646032,0⟩,⟨185658,3202,1749920,42172976014294345088,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1722759 1749921 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s0_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band14_slope0 : FlexibleCoverage 7 7 1722759 1749921 0 0 :=
  plan_ord7_7_fresh_s0_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band14 : FlexibleCoverage 7 7 1722759 1749921 0 0 :=
  plan_ord7_7_fresh_s0_band14_slope0
private theorem plan_ord7_7_fresh_s0_band15_slope0_cover0 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 1749921 1759209 0 0 :=
  agree (xs:=[⟨186382,3257,1759208,45630041331086621028,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1749921 1759209 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band7_slope0_cover0_card plan_ord7_7_fresh_s0_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band15_slope0 : FlexibleCoverage 7 7 1749921 1759209 0 0 :=
  plan_ord7_7_fresh_s0_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band15 : FlexibleCoverage 7 7 1749921 1759209 0 0 :=
  plan_ord7_7_fresh_s0_band15_slope0
private theorem plan_ord7_7_fresh_s0_band16_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1759209 1776885 0 0 :=
  agree (xs:=[⟨185682,3157,1776884,42437411244373923088,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band16_slope0_cover0_flex : FlexibleCoverage 7 7 1759209 1776885 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s0_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band16_slope0 : FlexibleCoverage 7 7 1759209 1776885 0 0 :=
  plan_ord7_7_fresh_s0_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band16 : FlexibleCoverage 7 7 1759209 1776885 0 0 :=
  plan_ord7_7_fresh_s0_band16_slope0
private theorem plan_ord7_7_fresh_s0_band17_slope0_cover0_part0 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 1776885 1951289 0 0 :=
  agree (xs:=[⟨187124,3260,1798122,46058101395757255768,0⟩,⟨187429,3251,1819954,46297714855301633068,0⟩,⟨187711,3240,1841807,46543355030925296197,0⟩,⟨188108,3240,1863650,46785923512643516768,0⟩,⟨188538,3243,1885520,47029070573576590060,0⟩,⟨188935,3243,1907344,47272793682408247987,0⟩,⟨189365,3246,1929153,47517090273666409157,0⟩,⟨188793,3159,1951288,47754547870087451023,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band17_slope0_cover0_part1 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 1951289 2208703 0 0 :=
  agree (xs:=[⟨189360,3161,1982000,48093012470512054564,0⟩,⟨189939,3164,2012699,48432790546894801006,0⟩,⟨190390,3156,2043394,48776156477242395724,0⟩,⟨190969,3159,2074083,49118081449181716906,0⟩,⟨191646,3170,2104796,49462330567254227548,0⟩,⟨191299,3097,2135533,49797486575975493190,0⟩,⟨191696,3086,2166244,50133633907777805993,0⟩,⟨192431,3086,2208702,50603525434253651327,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band17_slope0_cover0_part2 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 2208703 2496677 0 0 :=
  agree (xs:=[⟨193166,3086,2251160,51078404150230843624,0⟩,⟨193862,3083,2293640,51555193319794840914,0⟩,⟨193546,3004,2336429,52018213443971657409,0⟩,⟨194240,3002,2379227,52492885235201042836,0⟩,⟨195112,3013,2421964,52968560910617554465,0⟩,⟨195793,3010,2464756,53449365528678009366,0⟩,⟨189986,2529,2496676,54068467812926761284,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s0_band17_slope0_cover0 : Coverage 7 7 208680 85438 85438 85438 7 7 1390253 2529 32162393567934699063524 1776885 2496677 0 0 :=
  ((plan_ord7_7_fresh_s0_band17_slope0_cover0_part0.join plan_ord7_7_fresh_s0_band17_slope0_cover0_part1).join plan_ord7_7_fresh_s0_band17_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s0_band17_slope0_cover0_flex : FlexibleCoverage 7 7 1776885 2496677 0 0 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band7_slope0_cover0_card plan_ord7_7_fresh_s0_band17_slope0_cover0
private theorem plan_ord7_7_fresh_s0_band17_slope0 : FlexibleCoverage 7 7 1776885 2496677 0 0 :=
  plan_ord7_7_fresh_s0_band17_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s0_band17 : FlexibleCoverage 7 7 1776885 2496677 0 0 :=
  plan_ord7_7_fresh_s0_band17_slope0
private theorem plan_ord7_7_fresh_s0 : FlexibleCoverage 7 7 1378231 2496677 0 0 :=
  (((((((((((((((((plan_ord7_7_fresh_s0_band0.join plan_ord7_7_fresh_s0_band1).join plan_ord7_7_fresh_s0_band2).join plan_ord7_7_fresh_s0_band3).join plan_ord7_7_fresh_s0_band4).join plan_ord7_7_fresh_s0_band5).join plan_ord7_7_fresh_s0_band6).join plan_ord7_7_fresh_s0_band7).join plan_ord7_7_fresh_s0_band8).join plan_ord7_7_fresh_s0_band9).join plan_ord7_7_fresh_s0_band10).join plan_ord7_7_fresh_s0_band11).join plan_ord7_7_fresh_s0_band12).join plan_ord7_7_fresh_s0_band13).join plan_ord7_7_fresh_s0_band14).join plan_ord7_7_fresh_s0_band15).join plan_ord7_7_fresh_s0_band16).join plan_ord7_7_fresh_s0_band17)
private theorem plan_ord7_7_fresh_s1_band0_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1378231 1388541 1 1 :=
  agree (xs:=[⟨179535,3262,1382249,34250468572387591467,17888⟩,⟨178801,3163,1385609,34277655305015821313,17909⟩,⟨178853,3163,1388540,34302040347123108294,17927⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1388541 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s1_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band0_slope0 : FlexibleCoverage 7 7 1378231 1388541 1 1 :=
  plan_ord7_7_fresh_s1_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band0 : FlexibleCoverage 7 7 1378231 1388541 1 1 :=
  plan_ord7_7_fresh_s1_band0_slope0
private theorem plan_ord7_7_fresh_s1_band1_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1388541 1393585 1 1 :=
  agree (xs:=[⟨180263,3332,1391177,38559942062609543843,21797⟩,⟨180308,3332,1393584,38583601443367467070,21797⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1388541 1393585 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s1_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band1_slope0 : FlexibleCoverage 7 7 1388541 1393585 1 1 :=
  plan_ord7_7_fresh_s1_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band1 : FlexibleCoverage 7 7 1388541 1393585 1 1 :=
  plan_ord7_7_fresh_s1_band1_slope0
private def plan_ord7_7_fresh_s1_band2_slope0_cover0_card_nodes : List Node := unpackNodes 1132 0 1 21 88 1132 17821817 0x22ce4d8b38e62ce258b18c22cdf98b37862c5ec8b36c62cd958b167a2cd5f8b350e2cd258b149a2cce38b32fe2c4c08b31d62cc518b11222cbfb8b2f362c3c28b2db62cb398b2c062c2ec8b2a2e2ca4d8b08aa2c9c18b25de2c14a8b234e2c87b8b00fa2c7b789de461526d84ef7a13377848a561093683f6b60e97583321a0bd058292360831481b9f60508b80c1be006ba7fa395fc0f57e3af1f67597cd3edef7647b0c9de82b178d6b9deff17670d5d4087735611c6dad6fd0ddb684a6b6bfda381765f9a98bd515f858d6e9485789454baab4dd67520d8242347cee749347620b399524d1a44414000000400001 []
private theorem plan_ord7_7_fresh_s1_band2_slope0_cover0_card : Card 7 7 235320 85438 1390253 2529 36883541026213247038951 := by
  have hp : pageMix 7 7 235320 85438 1390253 2529 0 17255970 plan_ord7_7_fresh_s1_band2_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s1_band2_slope0_cover0 : Coverage 7 7 235320 85438 85438 85438 7 7 1390253 2529 36883541026213247038951 1393585 1397946 1 1 :=
  agree (xs:=[⟨201379,3511,1395812,53608305107863890052,18976⟩,⟨201421,3511,1397945,53635605452349969154,18996⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1393585 1397946 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band2_slope0_cover0_card plan_ord7_7_fresh_s1_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band2_slope0 : FlexibleCoverage 7 7 1393585 1397946 1 1 :=
  plan_ord7_7_fresh_s1_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band2 : FlexibleCoverage 7 7 1393585 1397946 1 1 :=
  plan_ord7_7_fresh_s1_band2_slope0
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_part0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1397946 1417836 1 1 :=
  agree (xs:=[⟨179079,3166,1399905,34410901805202341497,0⟩,⟨179115,3166,1401932,34427865392783073781,0⟩,⟨179151,3166,1403959,34444833165517402369,0⟩,⟨179187,3166,1405986,34461805122362752285,0⟩,⟨179223,3166,1408014,34478781262274868937,0⟩,⟨179243,3164,1410060,34495761584207818117,0⟩,⟨179318,3164,1414286,34531150682157442995,0⟩,⟨179381,3164,1417835,34560891541168225475,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_part1 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1417836 1437384 1 1 :=
  agree (xs:=[⟨179386,3158,1420900,34587723476169641563,0⟩,⟨179435,3158,1423666,34610987824862385082,0⟩,⟨179480,3158,1426206,34632359945390827424,0⟩,⟨179522,3158,1428577,34652313218508127150,0⟩,⟨179562,3158,1430835,34671321684763256465,0⟩,⟨179601,3158,1433037,34689859962460568334,0⟩,⟨179640,3158,1435238,34708403198347036164,0⟩,⟨179678,3158,1437383,34726475734509973357,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_part2 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1437384 1467670 1 1 :=
  agree (xs:=[⟨179754,3158,1441674,34762634919746876681,0⟩,⟨179817,3158,1445230,34792623239827113009,0⟩,⟨179871,3158,1448278,34818337796950722232,0⟩,⟨179920,3158,1451044,34841679587599103309,0⟩,⟨179965,3158,1453584,34863122805447905164,0⟩,⟨180093,3161,1459379,34911274888085435378,0⟩,⟨180174,3161,1463947,34949915857178572207,0⟩,⟨180240,3161,1467669,34981416845629601949,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_part3 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1467670 1496603 1 1 :=
  agree (xs:=[⟨180296,3161,1470828,35008156045755737586,0⟩,⟨180346,3161,1473647,35032038930295951664,0⟩,⟨180450,3161,1479513,35081741301597469807,0⟩,⟨180558,3164,1484150,35120476088382756384,0⟩,⟨180625,3164,1487925,35152532034884943932,0⟩,⟨180682,3164,1491137,35179814954325836060,0⟩,⟨180733,3164,1494010,35204234900808141839,0⟩,⟨180779,3164,1496602,35226267952827455709,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_part4 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1496603 1523139 1 1 :=
  agree (xs:=[⟨180876,3164,1502067,35272751381683858700,0⟩,⟨180953,3164,1506406,35309672249925245689,0⟩,⟨181017,3164,1510012,35340374299403641777,0⟩,⟨181072,3164,1513110,35366769438879622807,0⟩,⟨181121,3164,1515871,35390293331766682462,0⟩,⟨181210,3169,1518412,35411423428082974997,0⟩,⟨181253,3169,1520831,35432079327391314106,0⟩,⟨181294,3169,1523138,35451780038974514702,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_part5 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1523139 1535888 1 1 :=
  agree (xs:=[⟨181334,3169,1525388,35471005466719840807,0⟩,⟨181347,3166,1527609,35490236049778291012,0⟩,⟨181386,3166,1529805,35508990830390896526,0⟩,⟨181425,3166,1532001,35527750508881171569,0⟩,⟨181462,3166,1534085,35545552678834573711,0⟩,⟨181494,3166,1535887,35560952703230561675,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1397946 1535888 1 1 :=
  (((((plan_ord7_7_fresh_s1_band3_slope0_cover0_part0.join plan_ord7_7_fresh_s1_band3_slope0_cover0_part1).join plan_ord7_7_fresh_s1_band3_slope0_cover0_part2).join plan_ord7_7_fresh_s1_band3_slope0_cover0_part3).join plan_ord7_7_fresh_s1_band3_slope0_cover0_part4).join plan_ord7_7_fresh_s1_band3_slope0_cover0_part5)
private theorem plan_ord7_7_fresh_s1_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1397946 1535888 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s1_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band3_slope0 : FlexibleCoverage 7 7 1397946 1535888 1 1 :=
  plan_ord7_7_fresh_s1_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band3 : FlexibleCoverage 7 7 1397946 1535888 1 1 :=
  plan_ord7_7_fresh_s1_band3_slope0
private theorem plan_ord7_7_fresh_s1_band4_slope0_cover0_part0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1535888 1550905 1 1 :=
  agree (xs:=[⟨182624,3290,1537466,40052242067771675078,0⟩,⟨182656,3290,1539200,40069519670107112066,0⟩,⟨182690,3290,1541042,40087881095994960294,0⟩,⟨182725,3290,1542938,40106786838799934738,0⟩,⟨182761,3290,1544889,40126237268922399476,0⟩,⟨182798,3290,1546894,40146232767152651850,0⟩,⟨182835,3290,1548899,40166233107717952045,0⟩,⟨182872,3290,1550904,40186238289098117885,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band4_slope0_cover0_part1 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1550905 1566943 1 1 :=
  agree (xs:=[⟨182909,3290,1552908,40206248309770865437,0⟩,⟨182946,3290,1554913,40226263168211795654,0⟩,⟨182983,3290,1556918,40246282862894407750,0⟩,⟨183020,3290,1558923,40266307392290085806,0⟩,⟨183057,3290,1560928,40286336754868112183,0⟩,⟨183094,3290,1562933,40306370949095654091,0⟩,⟨183131,3290,1564938,40326409973437777038,0⟩,⟨183168,3290,1566942,40346453826357431362,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band4_slope0_cover0_part2 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1566943 1573606 1 1 :=
  agree (xs:=[⟨183649,3339,1568942,40368128286471428867,0⟩,⟨182991,3257,1573605,40411494123511450777,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band4_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1535888 1573606 1 1 :=
  ((plan_ord7_7_fresh_s1_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s1_band4_slope0_cover0_part1).join plan_ord7_7_fresh_s1_band4_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s1_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1535888 1573606 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s1_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band4_slope0 : FlexibleCoverage 7 7 1535888 1573606 1 1 :=
  plan_ord7_7_fresh_s1_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band4 : FlexibleCoverage 7 7 1535888 1573606 1 1 :=
  plan_ord7_7_fresh_s1_band4_slope0
private def plan_ord7_7_fresh_s1_band5_slope0_cover0_card_nodes : List Node := unpackNodes 245 0 1 18 88 245 3459673 0x1e3b8fc38078eddf0df9e3b57c37b786f2f1d97e1bb3c762f86e2f0dc1e3ae7c36b78eb1f0d99e1b23c750f86bef1d2be1acbc35678e83f0d3de39d7c34778e65f0d01e19dbc724f8664f1c6be193bc32178e13f0c51e37e7b0a7744b2e9343cfceba1e8f3914e6b6dce6a79727731bbe4bc1ca2af8e1c716e0e3103c2bb385caefd0adea85bd02f71d36e0d5d9da5b0bf35e84ea7d2d3e33a1c233a0f665d7c8ff58d2cf08cc5f7ebb9c35699aabfd6d4830a2ba33492a467f444297d41ce3d25920b2b3dc47a5e4e180000080000 []
private theorem plan_ord7_7_fresh_s1_band5_slope0_cover0_card : Card 7 7 48100 18511 247432 547 74480726081851359976 := by
  have hp : pageMix 7 7 48100 18511 247432 547 0 3336919 plan_ord7_7_fresh_s1_band5_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s1_band5_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1573606 1596841 1 1 :=
  agree (xs:=[⟨42094,739,1578179,109329332821002196,0⟩,⟨42099,737,1583792,109475913002096315,0⟩,⟨42125,737,1590075,109641727289188556,0⟩,⟨42153,737,1596840,109820432819352738,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1573606 1596841 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s1_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band5_slope0 : FlexibleCoverage 7 7 1573606 1596841 1 1 :=
  plan_ord7_7_fresh_s1_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band5 : FlexibleCoverage 7 7 1573606 1596841 1 1 :=
  plan_ord7_7_fresh_s1_band5_slope0
private theorem plan_ord7_7_fresh_s1_band6_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1596841 1604015 1 1 :=
  agree (xs:=[⟨48733,857,1604014,202286677977889442,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1596841 1604015 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s1_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band6_slope0 : FlexibleCoverage 7 7 1596841 1604015 1 1 :=
  plan_ord7_7_fresh_s1_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band6 : FlexibleCoverage 7 7 1596841 1604015 1 1 :=
  plan_ord7_7_fresh_s1_band6_slope0
private theorem plan_ord7_7_fresh_s1_band7_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1604015 1660595 1 1 :=
  agree (xs:=[⟨42241,741,1609126,110152689028141606,0⟩,⟨42263,741,1614413,110293405340262283,0⟩,⟨42253,737,1621003,110459818507196188,0⟩,⟨42284,737,1628494,110658392725853706,0⟩,⟨42327,738,1636603,110876381838025842,0⟩,⟨42362,738,1645048,111100998522712763,0⟩,⟨42397,738,1653494,111325834175715919,0⟩,⟨42436,739,1660594,111518724505919867,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1604015 1660595 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s1_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band7_slope0 : FlexibleCoverage 7 7 1604015 1660595 1 1 :=
  plan_ord7_7_fresh_s1_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band7 : FlexibleCoverage 7 7 1604015 1660595 1 1 :=
  plan_ord7_7_fresh_s1_band7_slope0
private theorem plan_ord7_7_fresh_s1_band8_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1660595 1666030 1 1 :=
  agree (xs:=[⟨184180,3205,1666029,41336906838876764893,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1660595 1666030 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s1_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band8_slope0 : FlexibleCoverage 7 7 1660595 1666030 1 1 :=
  plan_ord7_7_fresh_s1_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band8 : FlexibleCoverage 7 7 1660595 1666030 1 1 :=
  plan_ord7_7_fresh_s1_band8_slope0
private theorem plan_ord7_7_fresh_s1_band9_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1666030 1688178 1 1 :=
  agree (xs:=[⟨42467,737,1672713,111834123724196233,0⟩,⟨42498,737,1680203,112033882723054737,0⟩,⟨42531,737,1688177,112246717085579441,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1666030 1688178 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s1_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band9_slope0 : FlexibleCoverage 7 7 1666030 1688178 1 1 :=
  plan_ord7_7_fresh_s1_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band9 : FlexibleCoverage 7 7 1666030 1688178 1 1 :=
  plan_ord7_7_fresh_s1_band9_slope0
private theorem plan_ord7_7_fresh_s1_band10_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1688178 1749521 1 1 :=
  agree (xs:=[⟨184657,3202,1694190,41617109541056762800,0⟩,⟨184742,3202,1698922,41664174774694457037,0⟩,⟨184924,3202,1709055,41765034956674220766,0⟩,⟨185088,3205,1716533,41839368809636995688,0⟩,⟨185190,3205,1722207,41895993397483678084,0⟩,⟨185407,3205,1734277,42016580332175950360,0⟩,⟨185534,3202,1743016,42103927654126306185,0⟩,⟨186205,3257,1749520,42172187890829730153,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1688178 1749521 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s1_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band10_slope0 : FlexibleCoverage 7 7 1688178 1749521 1 1 :=
  plan_ord7_7_fresh_s1_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band10 : FlexibleCoverage 7 7 1688178 1749521 1 1 :=
  plan_ord7_7_fresh_s1_band10_slope0
private theorem plan_ord7_7_fresh_s1_band11_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1749521 1756494 1 1 :=
  agree (xs:=[⟨49234,834,1756493,209840782126323296,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1749521 1756494 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s1_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band11_slope0 : FlexibleCoverage 7 7 1749521 1756494 1 1 :=
  plan_ord7_7_fresh_s1_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band11 : FlexibleCoverage 7 7 1749521 1756494 1 1 :=
  plan_ord7_7_fresh_s1_band11_slope0
private theorem plan_ord7_7_fresh_s1_band12_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1756494 1771125 1 1 :=
  agree (xs:=[⟨185580,3157,1771124,42380441665807067273,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1756494 1771125 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s1_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band12_slope0 : FlexibleCoverage 7 7 1756494 1771125 1 1 :=
  plan_ord7_7_fresh_s1_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band12 : FlexibleCoverage 7 7 1756494 1771125 1 1 :=
  plan_ord7_7_fresh_s1_band12_slope0
private theorem plan_ord7_7_fresh_s1_band13_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1771125 1822594 1 1 :=
  agree (xs:=[⟨49371,835,1783558,211164566980477365,0⟩,⟨49391,832,1794433,211722573707777693,0⟩,⟨49448,833,1804412,212207444709528066,0⟩,⟨49554,835,1822593,213094209003036355,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1771125 1822594 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s1_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band13_slope0 : FlexibleCoverage 7 7 1771125 1822594 1 1 :=
  plan_ord7_7_fresh_s1_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band13 : FlexibleCoverage 7 7 1771125 1822594 1 1 :=
  plan_ord7_7_fresh_s1_band13_slope0
private theorem plan_ord7_7_fresh_s1_band14_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1822594 1847350 1 1 :=
  agree (xs:=[⟨42909,715,1835643,116145874276694800,0⟩,⟨42956,715,1847349,116456747556615357,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1822594 1847350 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s1_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band14_slope0 : FlexibleCoverage 7 7 1822594 1847350 1 1 :=
  plan_ord7_7_fresh_s1_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band14 : FlexibleCoverage 7 7 1822594 1847350 1 1 :=
  plan_ord7_7_fresh_s1_band14_slope0
private theorem plan_ord7_7_fresh_s1_band15_slope0_cover0_part0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1847350 1966563 1 1 :=
  agree (xs:=[⟨186686,3120,1855875,43231280469328681088,0⟩,⟨186993,3120,1873416,43405711793032467971,0⟩,⟨187213,3123,1884129,43512121696507636760,0⟩,⟨187554,3123,1903594,43706474625587911405,0⟩,⟨187775,3126,1914326,43813796754777805347,0⟩,⟨188116,3126,1933772,44008771012618785457,0⟩,⟨188672,3159,1944460,44119299768501674143,0⟩,⟨188036,3068,1966562,44329828701710207436,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band15_slope0_cover0_part1 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1966563 2134993 1 1 :=
  agree (xs:=[⟨187960,3045,1977319,44445643036433730086,0⟩,⟨188437,3054,1999198,44659684784755830599,0⟩,⟨188893,3060,2021751,44882927390752558535,0⟩,⟨189175,3051,2044329,45110177913825014795,0⟩,⟨189467,3043,2066932,45336780542071239471,0⟩,⟨189984,3054,2089498,45562139010116872003,0⟩,⟨190166,3037,2112138,45788588453727640554,0⟩,⟨189919,2985,2134992,46013668023207018155,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band15_slope0_cover0_part2 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 2134993 2318390 1 1 :=
  agree (xs:=[⟨190167,2974,2157926,46245967934961410286,0⟩,⟨190549,2974,2180823,46473427242787384102,0⟩,⟨191069,2985,2203670,46698397863614876458,0⟩,⟨191312,2974,2226558,46929239630436948843,0⟩,⟨191694,2974,2249456,47158185449746935178,0⟩,⟨192038,2971,2272414,47388223751503647809,0⟩,⟨191728,2918,2295594,47616343259912740800,0⟩,⟨193242,3004,2318389,47855206449366815403,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band15_slope0_cover0_part3 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 2318390 2457224 1 1 :=
  agree (xs:=[⟨192227,2899,2341628,48079987434249510102,0⟩,⟨192538,2894,2364911,48312766466076519001,0⟩,⟨193284,2912,2395673,48615312566820261379,0⟩,⟨193856,2917,2426443,48923594675795155347,0⟩,⟨194149,2902,2457223,49233330809820953442,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band15_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1847350 2457224 1 1 :=
  (((plan_ord7_7_fresh_s1_band15_slope0_cover0_part0.join plan_ord7_7_fresh_s1_band15_slope0_cover0_part1).join plan_ord7_7_fresh_s1_band15_slope0_cover0_part2).join plan_ord7_7_fresh_s1_band15_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s1_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1847350 2457224 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s1_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band15_slope0 : FlexibleCoverage 7 7 1847350 2457224 1 1 :=
  plan_ord7_7_fresh_s1_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band15 : FlexibleCoverage 7 7 1847350 2457224 1 1 :=
  plan_ord7_7_fresh_s1_band15_slope0
private theorem plan_ord7_7_fresh_s1_band16_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2457224 2496677 1 1 :=
  agree (xs:=[⟨49797,632,2490700,245830243032288774,0⟩,⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s1_band16_slope0_cover0_flex : FlexibleCoverage 7 7 2457224 2496677 1 1 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s1_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s1_band16_slope0 : FlexibleCoverage 7 7 2457224 2496677 1 1 :=
  plan_ord7_7_fresh_s1_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s1_band16 : FlexibleCoverage 7 7 2457224 2496677 1 1 :=
  plan_ord7_7_fresh_s1_band16_slope0
private theorem plan_ord7_7_fresh_s1 : FlexibleCoverage 7 7 1378231 2496677 1 1 :=
  ((((((((((((((((plan_ord7_7_fresh_s1_band0.join plan_ord7_7_fresh_s1_band1).join plan_ord7_7_fresh_s1_band2).join plan_ord7_7_fresh_s1_band3).join plan_ord7_7_fresh_s1_band4).join plan_ord7_7_fresh_s1_band5).join plan_ord7_7_fresh_s1_band6).join plan_ord7_7_fresh_s1_band7).join plan_ord7_7_fresh_s1_band8).join plan_ord7_7_fresh_s1_band9).join plan_ord7_7_fresh_s1_band10).join plan_ord7_7_fresh_s1_band11).join plan_ord7_7_fresh_s1_band12).join plan_ord7_7_fresh_s1_band13).join plan_ord7_7_fresh_s1_band14).join plan_ord7_7_fresh_s1_band15).join plan_ord7_7_fresh_s1_band16)
private def plan_ord7_7_fresh_s2_band0_slope0_cover0_card_nodes : List Node := unpackNodes 1154 0 1 21 88 1154 17784083 0x237c118dd08237bf18dd00237bcd8dcf7237ba78dceda37b7f8dce3237b538dcd8237b238dccba37af18dcbe237ab98dcafa37a7b8dc9fa37a398dc8e2372128de71e371c28de5ce371688de456371068de2b6370988de0e62a6d8891a76233c888be2621b788857662005c87e4a61e2068763f61bfee86b52a1a0ed86117217549855762143938482f210aa7838f120c92382758a07d45812e92024e77fb079fbd4b7deef1f42fd7bda81eb19d795f69e0395766471d2b6072e34dc2d106e7f4daf6b469206d97a6c6289cd7a7b85a752556c5450985d2b63844b14cf779a369984bacb2265f6c4942200000400000 []
private theorem plan_ord7_7_fresh_s2_band0_slope0_cover0_card : Card 7 7 228660 87081 1390253 2832 37579731736413984395840 := by
  have hp : pageMix 7 7 228660 87081 1390253 2832 0 17207022 plan_ord7_7_fresh_s2_band0_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s2_band0_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1378231 1382191 2 2 :=
  agree (xs:=[⟨197458,3666,1382190,52114569508948799480,21747⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1382191 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s2_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band0_slope0 : FlexibleCoverage 7 7 1378231 1382191 2 2 :=
  plan_ord7_7_fresh_s2_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band0 : FlexibleCoverage 7 7 1378231 1382191 2 2 :=
  plan_ord7_7_fresh_s2_band0_slope0
private theorem plan_ord7_7_fresh_s2_band1_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1382191 1393613 2 2 :=
  agree (xs:=[⟨178792,3162,1385555,34278414212202450662,18078⟩,⟨178844,3162,1388487,34302843654818883347,18078⟩,⟨178899,3163,1391133,34324931761030992186,18078⟩,⟨178943,3163,1393612,34345616346502581775,18078⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1382191 1393613 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s2_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band1_slope0 : FlexibleCoverage 7 7 1382191 1393613 2 2 :=
  plan_ord7_7_fresh_s2_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band1 : FlexibleCoverage 7 7 1382191 1393613 2 2 :=
  plan_ord7_7_fresh_s2_band1_slope0
private theorem plan_ord7_7_fresh_s2_band2_slope0_cover0 : Coverage 7 7 235320 85438 85438 85438 7 7 1390253 2529 36883541026213247038951 1393613 1398103 2 2 :=
  agree (xs:=[⟨201373,3510,1395918,53611249463411250474,19119⟩,⟨201416,3510,1398102,53639259034521987478,19119⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1393613 1398103 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band2_slope0_cover0_card plan_ord7_7_fresh_s2_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band2_slope0 : FlexibleCoverage 7 7 1393613 1398103 2 2 :=
  plan_ord7_7_fresh_s2_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band2 : FlexibleCoverage 7 7 1393613 1398103 2 2 :=
  plan_ord7_7_fresh_s2_band2_slope0
private theorem plan_ord7_7_fresh_s2_band3_slope0_cover0_part0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1398103 1418005 2 2 :=
  agree (xs:=[⟨179082,3166,1400074,34412315277625708293,0⟩,⟨179118,3166,1402101,34429279214009019855,0⟩,⟨179154,3166,1404128,34446247335459110625,0⟩,⟨179190,3166,1406155,34463219640933265659,0⟩,⟨179226,3166,1408182,34480196129387090397,0⟩,⟨179246,3164,1410229,34497176799774510663,0⟩,⟨179321,3164,1414455,34532566623390150135,0⟩,⟨179384,3164,1418004,34562308091666382049,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band3_slope0_cover0_part1 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1418005 1437723 2 2 :=
  agree (xs:=[⟨179389,3158,1421070,34589147598820014436,0⟩,⟨179438,3158,1423836,34612412427319981507,0⟩,⟨179483,3158,1426376,34633784988348136612,0⟩,⟨179526,3158,1428803,34654213830323863358,0⟩,⟨179567,3158,1431118,34673698109901413962,0⟩,⟨179607,3158,1433376,34692712445292138697,0⟩,⟨179646,3158,1435577,34711256443860086993,0⟩,⟨179684,3158,1437722,34729329722953422794,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band3_slope0_cover0_part2 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1437723 1468742 2 2 :=
  agree (xs:=[⟨179722,3158,1439867,34747407706565192725,0⟩,⟨179800,3158,1444270,34784529880516046504,0⟩,⟨179864,3158,1447883,34815003893110866704,0⟩,⟨179919,3158,1450988,34841203146451123414,0⟩,⟨179968,3158,1453754,34864552587447666635,0⟩,⟨180103,3161,1459943,34916044224810142211,0⟩,⟨180189,3161,1464793,34957073930786584190,0⟩,⟨180259,3161,1468741,34990487933463839438,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band3_slope0_cover0_part3 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1468742 1495420 2 2 :=
  agree (xs:=[⟨180318,3161,1472068,35018663515739516677,0⟩,⟨180370,3161,1475001,35043505595372100917,0⟩,⟨180417,3161,1477651,35065966558549651586,0⟩,⟨180549,3164,1483643,35116171173415910302,0⟩,⟨180632,3164,1488320,35155882002327890482,0⟩,⟨180700,3164,1492151,35188432797901915618,0⟩,⟨180758,3164,1495419,35216208536492633159,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band3_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1398103 1495420 2 2 :=
  (((plan_ord7_7_fresh_s2_band3_slope0_cover0_part0.join plan_ord7_7_fresh_s2_band3_slope0_cover0_part1).join plan_ord7_7_fresh_s2_band3_slope0_cover0_part2).join plan_ord7_7_fresh_s2_band3_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s2_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1398103 1495420 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s2_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band3_slope0 : FlexibleCoverage 7 7 1398103 1495420 2 2 :=
  plan_ord7_7_fresh_s2_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band3 : FlexibleCoverage 7 7 1398103 1495420 2 2 :=
  plan_ord7_7_fresh_s2_band3_slope0
private theorem plan_ord7_7_fresh_s2_band4_slope0_cover0_part0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1495420 1530889 2 2 :=
  agree (xs:=[⟨198700,3534,1498220,53664716658580450525,0⟩,⟨198814,3534,1503971,53740539913276692552,0⟩,⟨198903,3534,1508460,53799771937467757686,0⟩,⟨198975,3534,1512092,53847713496190192179,0⟩,⟨199035,3534,1515119,53887680854039033739,0⟩,⟨199229,3541,1521798,53974993620643359604,0⟩,⟨199330,3541,1526883,54042358546239280702,0⟩,⟨199383,3538,1530888,54095746202816455992,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band4_slope0_cover0_part1 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1530889 1558603 2 2 :=
  agree (xs:=[⟨199448,3538,1534164,54139142733611090174,0⟩,⟨199504,3538,1536985,54176544210203553661,0⟩,⟨199616,3538,1542629,54251385174428536295,0⟩,⟨199703,3538,1547013,54309555519402193152,0⟩,⟨199774,3538,1550590,54357050502961871433,0⟩,⟨199834,3538,1553613,54397202958409128633,0⟩,⟨199886,3538,1556234,54432013491904806547,0⟩,⟨199933,3538,1558602,54463486233574454345,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band4_slope0_cover0_part2 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1558603 1588764 2 2 :=
  agree (xs:=[⟨199364,3470,1560829,54492288238578440060,0⟩,⟨199453,3470,1565402,54551925341896125320,0⟩,⟨199443,3461,1569079,54599523867061687000,0⟩,⟨199857,3500,1572161,54641776155614202606,0⟩,⟨199446,3449,1574856,54675561430882411956,0⟩,⟨199559,3449,1580697,54751866236955795072,0⟩,⟨200167,3506,1585153,54813632067203074702,0⟩,⟨200238,3506,1588763,54861341830132250307,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band4_slope0_cover0_part3 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1588764 1613526 2 2 :=
  agree (xs:=[⟨200298,3506,1591814,54901675700421173847,0⟩,⟨200351,3506,1594509,54937315955970393711,0⟩,⟨200399,3506,1596950,54969603635891471373,0⟩,⟨200128,3465,1602457,55035552966265568150,0⟩,⟨200250,3455,1613525,55178913872618143876,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band4_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1495420 1613526 2 2 :=
  (((plan_ord7_7_fresh_s2_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s2_band4_slope0_cover0_part1).join plan_ord7_7_fresh_s2_band4_slope0_cover0_part2).join plan_ord7_7_fresh_s2_band4_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s2_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1495420 1613526 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s2_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band4_slope0 : FlexibleCoverage 7 7 1495420 1613526 2 2 :=
  plan_ord7_7_fresh_s2_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band4 : FlexibleCoverage 7 7 1495420 1613526 2 2 :=
  plan_ord7_7_fresh_s2_band4_slope0
private theorem plan_ord7_7_fresh_s2_band5_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1613526 1630911 2 2 :=
  agree (xs:=[⟨42258,737,1622212,110491834949086527,0⟩,⟨42294,737,1630910,110722485675881709,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1613526 1630911 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s2_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band5_slope0 : FlexibleCoverage 7 7 1613526 1630911 2 2 :=
  plan_ord7_7_fresh_s2_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band5 : FlexibleCoverage 7 7 1613526 1630911 2 2 :=
  plan_ord7_7_fresh_s2_band5_slope0
private theorem plan_ord7_7_fresh_s2_band6_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1630911 1665871 2 2 :=
  agree (xs:=[⟨200598,3443,1637331,55496690988867139318,0⟩,⟨200693,3443,1642250,55561305319894076356,0⟩,⟨200769,3443,1646185,55613023055604795658,0⟩,⟨200962,3446,1654695,55724022671720080705,0⟩,⟨201084,3446,1661007,55807172300313183710,0⟩,⟨201178,3446,1665870,55871279338385991193,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1630911 1665871 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s2_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band6_slope0 : FlexibleCoverage 7 7 1630911 1665871 2 2 :=
  plan_ord7_7_fresh_s2_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band6 : FlexibleCoverage 7 7 1630911 1665871 2 2 :=
  plan_ord7_7_fresh_s2_band6_slope0
private theorem plan_ord7_7_fresh_s2_band7_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1665871 1685520 2 2 :=
  agree (xs:=[⟨42480,737,1675854,111917872818121061,0⟩,⟨42520,737,1685519,112175750807450716,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1665871 1685520 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s2_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band7_slope0 : FlexibleCoverage 7 7 1665871 1685520 2 2 :=
  plan_ord7_7_fresh_s2_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band7 : FlexibleCoverage 7 7 1665871 1685520 2 2 :=
  plan_ord7_7_fresh_s2_band7_slope0
private theorem plan_ord7_7_fresh_s2_band8_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1685520 1692631 2 2 :=
  agree (xs:=[⟨201666,3443,1692630,56225187888434998916,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1685520 1692631 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s2_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band8_slope0 : FlexibleCoverage 7 7 1685520 1692631 2 2 :=
  plan_ord7_7_fresh_s2_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band8 : FlexibleCoverage 7 7 1685520 1692631 2 2 :=
  plan_ord7_7_fresh_s2_band8_slope0
private theorem plan_ord7_7_fresh_s2_band9_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1692631 1753931 2 2 :=
  agree (xs:=[⟨49136,851,1699991,207052316064263809,0⟩,⟨49172,851,1707526,207425089634291137,0⟩,⟨49218,852,1715085,207798182597243935,0⟩,⟨49255,852,1722820,208181971651626338,0⟩,⟨49282,851,1730549,208566097219156486,0⟩,⟨49319,851,1738293,208950558855259330,0⟩,⟨49185,834,1746028,209327043251729328,0⟩,⟨49222,834,1753930,209714913221564902,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band9_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1753931 1761833 2 2 :=
  agree (xs:=[⟨49259,834,1761832,210103124126323941,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band9_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1692631 1761833 2 2 :=
  (plan_ord7_7_fresh_s2_band9_slope0_cover0_part0.join plan_ord7_7_fresh_s2_band9_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s2_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1692631 1761833 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s2_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band9_slope0 : FlexibleCoverage 7 7 1692631 1761833 2 2 :=
  plan_ord7_7_fresh_s2_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band9 : FlexibleCoverage 7 7 1692631 1761833 2 2 :=
  plan_ord7_7_fresh_s2_band9_slope0
private theorem plan_ord7_7_fresh_s2_band10_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1761833 1770095 2 2 :=
  agree (xs:=[⟨42656,716,1770094,114416469459241698,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1761833 1770095 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s2_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band10_slope0 : FlexibleCoverage 7 7 1761833 1770095 2 2 :=
  plan_ord7_7_fresh_s2_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band10 : FlexibleCoverage 7 7 1761833 1770095 2 2 :=
  plan_ord7_7_fresh_s2_band10_slope0
private theorem plan_ord7_7_fresh_s2_band11_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1770095 1818755 2 2 :=
  agree (xs:=[⟨49346,835,1778225,210901597811452425,0⟩,⟨49424,835,1794863,211722573707777693,0⟩,⟨49463,833,1807620,212365667837662126,0⟩,⟨49536,835,1818754,212904041667678383,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1770095 1818755 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s2_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band11_slope0 : FlexibleCoverage 7 7 1770095 1818755 2 2 :=
  plan_ord7_7_fresh_s2_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band11 : FlexibleCoverage 7 7 1770095 1818755 2 2 :=
  plan_ord7_7_fresh_s2_band11_slope0
private theorem plan_ord7_7_fresh_s2_band12_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1818755 1877288 2 2 :=
  agree (xs:=[⟨42883,715,1829168,115974361654729729,0⟩,⟨42923,715,1839130,116238276545193919,0⟩,⟨42962,715,1848843,116496664397369694,0⟩,⟨43000,715,1858307,116749620669331079,0⟩,⟨43049,716,1867836,117005220372881771,0⟩,⟨43087,716,1877287,117256973509585468,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1818755 1877288 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s2_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band12_slope0 : FlexibleCoverage 7 7 1818755 1877288 2 2 :=
  plan_ord7_7_fresh_s2_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band12 : FlexibleCoverage 7 7 1818755 1877288 2 2 :=
  plan_ord7_7_fresh_s2_band12_slope0
private theorem plan_ord7_7_fresh_s2_band13_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1877288 1964921 2 2 :=
  agree (xs:=[⟨49755,826,1886283,216275366055946130,0⟩,⟨49795,826,1894908,216701180884557375,0⟩,⟨49845,827,1903331,217116724687312902,0⟩,⟨49925,827,1920560,217970276491532352,0⟩,⟨49851,815,1933327,218590069708852915,0⟩,⟨50114,834,1944427,219167848234793406,0⟩,⟨49973,813,1964920,220141701300609920,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1877288 1964921 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s2_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band13_slope0 : FlexibleCoverage 7 7 1877288 1964921 2 2 :=
  plan_ord7_7_fresh_s2_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band13 : FlexibleCoverage 7 7 1877288 1964921 2 2 :=
  plan_ord7_7_fresh_s2_band13_slope0
private theorem plan_ord7_7_fresh_s2_band14_slope0_cover0 : Coverage 7 7 48100 18511 18511 18511 7 7 247432 547 74480726081851359976 1964921 1978034 2 2 :=
  agree (xs:=[⟨43299,699,1978033,119933215077677440,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1964921 1978034 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s1_band5_slope0_cover0_card plan_ord7_7_fresh_s2_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band14_slope0 : FlexibleCoverage 7 7 1964921 1978034 2 2 :=
  plan_ord7_7_fresh_s2_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band14 : FlexibleCoverage 7 7 1964921 1978034 2 2 :=
  plan_ord7_7_fresh_s2_band14_slope0
private theorem plan_ord7_7_fresh_s2_band15_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1978034 2102375 2 2 :=
  agree (xs:=[⟨50040,809,1989607,221386507370535332,0⟩,⟨50076,808,2000060,221907033208180184,0⟩,⟨50207,811,2021265,222938892305981132,0⟩,⟨50230,808,2034006,223580832748080210,0⟩,⟨50324,808,2054726,224605323027663842,0⟩,⟨50394,809,2067541,225238517340000368,0⟩,⟨50494,809,2089557,226332128111939343,0⟩,⟨50504,805,2102374,226967518829575460,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band15_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2102375 2282025 2 2 :=
  agree (xs:=[⟨50448,792,2125021,228071846462372325,0⟩,⟨50786,815,2137657,228746474913159488,0⟩,⟨50563,789,2159228,229780327483918364,0⟩,⟨50665,789,2182252,230915072425384133,0⟩,⟨50813,792,2207099,232130454636673711,0⟩,⟨50885,789,2231912,233371056410023483,0⟩,⟨50996,789,2256968,234614588581686295,0⟩,⟨51107,789,2282024,235861035705978672,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band15_slope0_cover0_part2 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2282025 2492109 2 2 :=
  agree (xs:=[⟨50977,771,2306305,237056026595779830,0⟩,⟨51100,772,2331635,238296102337263900,0⟩,⟨51210,772,2357011,239550431553442551,0⟩,⟨51320,772,2382387,240807635180727390,0⟩,⟨51430,772,2407763,242067697559570666,0⟩,⟨51554,773,2433160,243330602774207130,0⟩,⟨51650,772,2458515,244596334652654031,0⟩,⟨49802,632,2492108,245887967077382551,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band15_slope0_cover0_part3 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2492109 2496677 2 2 :=
  agree (xs:=[⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s2_band15_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1978034 2496677 2 2 :=
  (((plan_ord7_7_fresh_s2_band15_slope0_cover0_part0.join plan_ord7_7_fresh_s2_band15_slope0_cover0_part1).join plan_ord7_7_fresh_s2_band15_slope0_cover0_part2).join plan_ord7_7_fresh_s2_band15_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s2_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1978034 2496677 2 2 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s2_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s2_band15_slope0 : FlexibleCoverage 7 7 1978034 2496677 2 2 :=
  plan_ord7_7_fresh_s2_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s2_band15 : FlexibleCoverage 7 7 1978034 2496677 2 2 :=
  plan_ord7_7_fresh_s2_band15_slope0
private theorem plan_ord7_7_fresh_s2 : FlexibleCoverage 7 7 1378231 2496677 2 2 :=
  (((((((((((((((plan_ord7_7_fresh_s2_band0.join plan_ord7_7_fresh_s2_band1).join plan_ord7_7_fresh_s2_band2).join plan_ord7_7_fresh_s2_band3).join plan_ord7_7_fresh_s2_band4).join plan_ord7_7_fresh_s2_band5).join plan_ord7_7_fresh_s2_band6).join plan_ord7_7_fresh_s2_band7).join plan_ord7_7_fresh_s2_band8).join plan_ord7_7_fresh_s2_band9).join plan_ord7_7_fresh_s2_band10).join plan_ord7_7_fresh_s2_band11).join plan_ord7_7_fresh_s2_band12).join plan_ord7_7_fresh_s2_band13).join plan_ord7_7_fresh_s2_band14).join plan_ord7_7_fresh_s2_band15)
private def plan_ord7_7_fresh_s3_band0_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17882094 0x217bcd85cf5a173c285ceb21739285cdea1736085ec961732a85cc3a172ee85cb42172b085ca3a17a4985c91a1721e85c7da171ce85c6821717485c50a178ed85c36a170a485c1a21702a85bfaa16fa685dcee16f1285bb0a16e6c85b85216db284932a00bb37fd8b1fe7667f5f19fc7427ed6f9fa32e7e3de1f81ed7d90f1f4c827ccce1f18367bed69edc787b0a55e97d479c6b1e489e787189deca676e439d8821751291d02ec72edd9c6da4706311bbc0a6d5a79aedc769b6199e7ae6552518b2c26002b173ca859a8755778451cbe9355604874890c8ea3d5f30dcc773076a0a566821d5503a5f400000000000 []
private theorem plan_ord7_7_fresh_s3_band0_slope0_cover0_card : Card 7 7 222000 82152 1473668 2529 31198121447416260398440 := by
  have hp : pageMix 7 7 222000 82152 1473668 2529 0 17338250 plan_ord7_7_fresh_s3_band0_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s3_band0_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1378231 1385534 3 3 :=
  agree (xs:=[⟨190984,3469,1382209,43872211487201320500,19474⟩,⟨190197,3363,1385533,43906709733631806911,19474⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1385534 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band0_slope0 : FlexibleCoverage 7 7 1378231 1385534 3 3 :=
  plan_ord7_7_fresh_s3_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band0 : FlexibleCoverage 7 7 1378231 1385534 3 3 :=
  plan_ord7_7_fresh_s3_band0_slope0
private theorem plan_ord7_7_fresh_s3_band1_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1385534 1388363 3 3 :=
  agree (xs:=[⟨196643,3549,1388362,52195787481682037731,22044⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1385534 1388363 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band1_slope0 : FlexibleCoverage 7 7 1385534 1388363 3 3 :=
  plan_ord7_7_fresh_s3_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band1 : FlexibleCoverage 7 7 1385534 1388363 3 3 :=
  plan_ord7_7_fresh_s3_band1_slope0
private theorem plan_ord7_7_fresh_s3_band2_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1388363 1393392 3 3 :=
  agree (xs:=[⟨178888,3162,1390967,34324712922003253323,18307⟩,⟨178931,3162,1393391,34344964804429286988,18289⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1388363 1393392 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s3_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band2_slope0 : FlexibleCoverage 7 7 1388363 1393392 3 3 :=
  plan_ord7_7_fresh_s3_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band2 : FlexibleCoverage 7 7 1388363 1393392 3 3 :=
  plan_ord7_7_fresh_s3_band2_slope0
private theorem plan_ord7_7_fresh_s3_band3_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1393392 1397696 3 3 :=
  agree (xs:=[⟨202783,3685,1395615,59825032539587273640,23414⟩,⟨202826,3685,1397695,59856274877256111921,23392⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1393392 1397696 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band3_slope0 : FlexibleCoverage 7 7 1393392 1397696 3 3 :=
  plan_ord7_7_fresh_s3_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band3 : FlexibleCoverage 7 7 1393392 1397696 3 3 :=
  plan_ord7_7_fresh_s3_band3_slope0
private theorem plan_ord7_7_fresh_s3_band4_slope0_cover0_part0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1397696 1417329 3 3 :=
  agree (xs:=[⟨179073,3166,1399568,34408074947568597887,0⟩,⟨179108,3166,1401538,34424566589615226635,0⟩,⟨179144,3166,1403565,34441533548651289185,0⟩,⟨179180,3166,1405592,34458504692001227519,0⟩,⟨179216,3166,1407619,34475480018621113637,0⟩,⟨179236,3164,1409666,34492459527465339923,0⟩,⟨179310,3164,1413835,34527374980744222247,0⟩,⟨179372,3164,1417328,34556642063715445095,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band4_slope0_cover0_part1 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1417329 1420372 3 3 :=
  agree (xs:=[⟨179426,3164,1420371,34582142843985375633,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band4_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1397696 1420372 3 3 :=
  (plan_ord7_7_fresh_s3_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s3_band4_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s3_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1397696 1420372 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s3_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band4_slope0 : FlexibleCoverage 7 7 1397696 1420372 3 3 :=
  plan_ord7_7_fresh_s3_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band4 : FlexibleCoverage 7 7 1397696 1420372 3 3 :=
  plan_ord7_7_fresh_s3_band4_slope0
private theorem plan_ord7_7_fresh_s3_band5_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1420372 1432070 3 3 :=
  agree (xs:=[⟨190880,3360,1423049,44324622540682216014,0⟩,⟨190926,3360,1425490,44350924156556189416,0⟩,⟨190969,3360,1427771,44375517515630619874,0⟩,⟨191010,3360,1429947,44398973354611381351,0⟩,⟨191050,3360,1432069,44421863078905372946,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1420372 1432070 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band5_slope0 : FlexibleCoverage 7 7 1420372 1432070 3 3 :=
  plan_ord7_7_fresh_s3_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band5 : FlexibleCoverage 7 7 1420372 1432070 3 3 :=
  plan_ord7_7_fresh_s3_band5_slope0
private theorem plan_ord7_7_fresh_s3_band6_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1432070 1455324 3 3 :=
  agree (xs:=[⟨203758,3701,1436344,60471665501584713879,0⟩,⟨203830,3701,1439812,60524181752727258027,0⟩,⟨203890,3701,1442703,60567962523048574877,0⟩,⟨203943,3701,1445256,60606648558749141496,0⟩,⟨204061,3701,1450940,60692823582744684514,0⟩,⟨204152,3701,1455323,60759321899624468519,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1432070 1455324 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band6_slope0 : FlexibleCoverage 7 7 1432070 1455324 3 3 :=
  plan_ord7_7_fresh_s3_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band6 : FlexibleCoverage 7 7 1432070 1455324 3 3 :=
  plan_ord7_7_fresh_s3_band6_slope0
private theorem plan_ord7_7_fresh_s3_band7_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1455324 1458929 3 3 :=
  agree (xs:=[⟨180085,3161,1458928,34907459652660276607,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1455324 1458929 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s3_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band7_slope0 : FlexibleCoverage 7 7 1455324 1458929 3 3 :=
  plan_ord7_7_fresh_s3_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band7 : FlexibleCoverage 7 7 1455324 1458929 3 3 :=
  plan_ord7_7_fresh_s3_band7_slope0
private theorem plan_ord7_7_fresh_s3_band8_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1458929 1461973 3 3 :=
  agree (xs:=[⟨191639,3363,1461972,44744087173318306548,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1458929 1461973 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band8_slope0 : FlexibleCoverage 7 7 1458929 1461973 3 3 :=
  plan_ord7_7_fresh_s3_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band8 : FlexibleCoverage 7 7 1458929 1461973 3 3 :=
  plan_ord7_7_fresh_s3_band8_slope0
private theorem plan_ord7_7_fresh_s3_band9_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1461973 1468065 3 3 :=
  agree (xs:=[⟨180247,3161,1468064,34984758689032883009,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1461973 1468065 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s3_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band9_slope0 : FlexibleCoverage 7 7 1461973 1468065 3 3 :=
  plan_ord7_7_fresh_s3_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band9 : FlexibleCoverage 7 7 1461973 1468065 3 3 :=
  plan_ord7_7_fresh_s3_band9_slope0
private theorem plan_ord7_7_fresh_s3_band10_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1468065 1479520 3 3 :=
  agree (xs:=[⟨204539,3704,1472733,61024941877159822924,0⟩,⟨204616,3704,1476439,61081358905703496539,0⟩,⟨204680,3704,1479519,61128270507960142907,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1468065 1479520 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band10_slope0 : FlexibleCoverage 7 7 1468065 1479520 3 3 :=
  plan_ord7_7_fresh_s3_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band10 : FlexibleCoverage 7 7 1468065 1479520 3 3 :=
  plan_ord7_7_fresh_s3_band10_slope0
private theorem plan_ord7_7_fresh_s3_band11_slope0_cover0 : Coverage 7 7 208680 77222 77222 77222 7 7 1390253 2529 24352395422129085328984 1479520 1495420 3 3 :=
  agree (xs:=[⟨180594,3164,1486179,35137698371938928889,0⟩,⟨180685,3164,1491306,35181251188772172617,0⟩,⟨180758,3164,1495419,35216208536492633159,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1479520 1495420 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band1_slope0_cover0_card plan_ord7_7_fresh_s3_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band11_slope0 : FlexibleCoverage 7 7 1479520 1495420 3 3 :=
  plan_ord7_7_fresh_s3_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band11 : FlexibleCoverage 7 7 1479520 1495420 3 3 :=
  plan_ord7_7_fresh_s3_band11_slope0
private theorem plan_ord7_7_fresh_s3_band12_slope0_cover0_part0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1495420 1530486 3 3 :=
  agree (xs:=[⟨198711,3534,1498775,53672030636502961998,0⟩,⟨198768,3534,1501650,53709938213001133411,0⟩,⟨198883,3534,1507451,53786458570021821646,0⟩,⟨198972,3534,1511941,53845715511459263059,0⟩,⟨199044,3534,1515573,53893677216460829740,0⟩,⟨199166,3541,1518627,53932994833156538211,0⟩,⟨199300,3541,1525373,54022344851297307365,0⟩,⟨199375,3538,1530485,54090406272130812457,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band12_slope0_cover0_part1 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1530486 1555983 3 3 :=
  agree (xs:=[⟨199455,3538,1534516,54143817225005488827,0⟩,⟨199521,3538,1537842,54187900737459750892,0⟩,⟨199578,3538,1540714,54225987025567045401,0⟩,⟨199628,3538,1543233,54259406853829960904,0⟩,⟨199732,3538,1548474,54328952422184295847,0⟩,⟨199814,3538,1552606,54383817193839152458,0⟩,⟨199881,3538,1555982,54428665851684311977,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band12_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1495420 1555983 3 3 :=
  (plan_ord7_7_fresh_s3_band12_slope0_cover0_part0.join plan_ord7_7_fresh_s3_band12_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s3_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1495420 1555983 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band12_slope0 : FlexibleCoverage 7 7 1495420 1555983 3 3 :=
  plan_ord7_7_fresh_s3_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band12 : FlexibleCoverage 7 7 1495420 1555983 3 3 :=
  plan_ord7_7_fresh_s3_band12_slope0
private theorem plan_ord7_7_fresh_s3_band13_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1555983 1563707 3 3 :=
  agree (xs:=[⟨205761,3641,1558859,62339323698154489704,0⟩,⟨205813,3641,1561405,62378035142333338262,0⟩,⟨205860,3641,1563706,62413034416216600149,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1555983 1563707 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band13_slope0 : FlexibleCoverage 7 7 1555983 1563707 3 3 :=
  plan_ord7_7_fresh_s3_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band13 : FlexibleCoverage 7 7 1555983 1563707 3 3 :=
  plan_ord7_7_fresh_s3_band13_slope0
private theorem plan_ord7_7_fresh_s3_band14_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1563707 1568691 3 3 :=
  agree (xs:=[⟨199517,3470,1568690,54594830153603033344,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1563707 1568691 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band14_slope0 : FlexibleCoverage 7 7 1563707 1568691 3 3 :=
  plan_ord7_7_fresh_s3_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band14 : FlexibleCoverage 7 7 1563707 1568691 3 3 :=
  plan_ord7_7_fresh_s3_band14_slope0
private theorem plan_ord7_7_fresh_s3_band15_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1568691 1601018 3 3 :=
  agree (xs:=[⟨205688,3602,1572631,62546417135025194951,0⟩,⟨205899,3618,1575866,62596378179818533952,0⟩,⟨205950,3608,1582884,62701583489653730513,0⟩,⟨206057,3608,1588171,62781477471358341201,0⟩,⟨206141,3608,1592321,62844232612953531441,0⟩,⟨206317,3608,1601017,62975818262914401051,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1568691 1601018 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band15_slope0 : FlexibleCoverage 7 7 1568691 1601018 3 3 :=
  plan_ord7_7_fresh_s3_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band15 : FlexibleCoverage 7 7 1568691 1601018 3 3 :=
  plan_ord7_7_fresh_s3_band15_slope0
private theorem plan_ord7_7_fresh_s3_band16_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1601018 1612391 3 3 :=
  agree (xs:=[⟨200225,3465,1607447,55100867196394326094,0⟩,⟨200228,3455,1612390,55163997490676650393,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band16_slope0_cover0_flex : FlexibleCoverage 7 7 1601018 1612391 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band16_slope0 : FlexibleCoverage 7 7 1601018 1612391 3 3 :=
  plan_ord7_7_fresh_s3_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band16 : FlexibleCoverage 7 7 1601018 1612391 3 3 :=
  plan_ord7_7_fresh_s3_band16_slope0
private theorem plan_ord7_7_fresh_s3_band17_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1612391 1650204 3 3 :=
  agree (xs:=[⟨206732,3605,1622911,63306865725249396205,0⟩,⟨206886,3605,1630527,63422405255600183546,0⟩,⟨207058,3611,1636232,63511004377850156179,0⟩,⟨207148,3611,1640675,63578620088519816436,0⟩,⟨207341,3611,1650203,63723735126132736601,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band17_slope0_cover0_flex : FlexibleCoverage 7 7 1612391 1650204 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band17_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band17_slope0 : FlexibleCoverage 7 7 1612391 1650204 3 3 :=
  plan_ord7_7_fresh_s3_band17_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band17 : FlexibleCoverage 7 7 1612391 1650204 3 3 :=
  plan_ord7_7_fresh_s3_band17_slope0
private theorem plan_ord7_7_fresh_s3_band18_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1650204 1666595 3 3 :=
  agree (xs:=[⟨201010,3446,1657179,55756730116110712801,0⟩,⟨201112,3446,1662455,55826264289848120980,0⟩,⟨201192,3446,1666594,55880830241342436260,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band18_slope0_cover0_flex : FlexibleCoverage 7 7 1650204 1666595 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band18_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band18_slope0 : FlexibleCoverage 7 7 1650204 1666595 3 3 :=
  plan_ord7_7_fresh_s3_band18_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band18 : FlexibleCoverage 7 7 1650204 1666595 3 3 :=
  plan_ord7_7_fresh_s3_band18_slope0
private theorem plan_ord7_7_fresh_s3_band19_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1666595 1686993 3 3 :=
  agree (xs:=[⟨207824,3608,1675480,64107965500443106539,0⟩,⟨207956,3608,1682002,64207593960367693077,0⟩,⟨208057,3608,1686992,64283874878535152451,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band19_slope0_cover0_flex : FlexibleCoverage 7 7 1666595 1686993 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band19_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band19_slope0 : FlexibleCoverage 7 7 1666595 1686993 3 3 :=
  plan_ord7_7_fresh_s3_band19_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band19 : FlexibleCoverage 7 7 1666595 1686993 3 3 :=
  plan_ord7_7_fresh_s3_band19_slope0
private theorem plan_ord7_7_fresh_s3_band20_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1686993 1699569 3 3 :=
  agree (xs:=[⟨201634,3443,1690973,56203293568304417380,0⟩,⟨201800,3443,1699568,56316914964563671711,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band20_slope0_cover0_flex : FlexibleCoverage 7 7 1686993 1699569 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s3_band20_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band20_slope0 : FlexibleCoverage 7 7 1686993 1699569 3 3 :=
  plan_ord7_7_fresh_s3_band20_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band20 : FlexibleCoverage 7 7 1686993 1699569 3 3 :=
  plan_ord7_7_fresh_s3_band20_slope0
private theorem plan_ord7_7_fresh_s3_band21_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1699569 1764226 3 3 :=
  agree (xs:=[⟨49174,851,1707944,207445808645717377,0⟩,⟨49223,852,1716130,207850026302126162,0⟩,⟨49262,852,1724284,208254618259785277,0⟩,⟨49291,851,1732433,208659584000357886,0⟩,⟨49329,851,1740386,209054525036464410,0⟩,⟨49196,834,1748377,209442320306780863,0⟩,⟨49233,834,1756279,209830291681575878,0⟩,⟨49321,839,1764225,210220618517367586,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band21_slope0_cover0_flex : FlexibleCoverage 7 7 1699569 1764226 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s3_band21_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band21_slope0 : FlexibleCoverage 7 7 1699569 1764226 3 3 :=
  plan_ord7_7_fresh_s3_band21_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band21 : FlexibleCoverage 7 7 1699569 1764226 3 3 :=
  plan_ord7_7_fresh_s3_band21_slope0
private theorem plan_ord7_7_fresh_s3_band22_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1764226 1770164 3 3 :=
  agree (xs:=[⟨208823,3518,1770163,65547087144554440474,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band22_slope0_cover0_flex : FlexibleCoverage 7 7 1764226 1770164 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band22_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band22_slope0 : FlexibleCoverage 7 7 1764226 1770164 3 3 :=
  plan_ord7_7_fresh_s3_band22_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band22 : FlexibleCoverage 7 7 1764226 1770164 3 3 :=
  plan_ord7_7_fresh_s3_band22_slope0
private theorem plan_ord7_7_fresh_s3_band23_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1770164 1817688 3 3 :=
  agree (xs:=[⟨49376,835,1784625,211217179405821363,0⟩,⟨49403,832,1797002,211849011369946558,0⟩,⟨49464,833,1807834,212376218021002080,0⟩,⟨49531,835,1817687,212851231570438105,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band23_slope0_cover0_flex : FlexibleCoverage 7 7 1770164 1817688 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s3_band23_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band23_slope0 : FlexibleCoverage 7 7 1770164 1817688 3 3 :=
  plan_ord7_7_fresh_s3_band23_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band23 : FlexibleCoverage 7 7 1770164 1817688 3 3 :=
  plan_ord7_7_fresh_s3_band23_slope0
private theorem plan_ord7_7_fresh_s3_band24_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1817688 1858290 3 3 :=
  agree (xs:=[⟨209871,3515,1824866,66376687475135462936,0⟩,⟨210167,3515,1839879,66605342038446175836,0⟩,⟨210377,3515,1850530,66767787030147877426,0⟩,⟨210530,3515,1858289,66886256577801579337,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band24_slope0_cover0_flex : FlexibleCoverage 7 7 1817688 1858290 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band24_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band24_slope0 : FlexibleCoverage 7 7 1817688 1858290 3 3 :=
  plan_ord7_7_fresh_s3_band24_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band24 : FlexibleCoverage 7 7 1817688 1858290 3 3 :=
  plan_ord7_7_fresh_s3_band24_slope0
private theorem plan_ord7_7_fresh_s3_band25_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1858290 1941652 3 3 :=
  agree (xs:=[⟨49662,826,1866230,215286852811436172,0⟩,⟨49699,826,1874208,215679879642051051,0⟩,⟨49736,826,1882186,216073240390339279,0⟩,⟨49810,826,1898143,216860961715357773,0⟩,⟨49880,827,1910869,217489962827396489,0⟩,⟨49932,827,1922068,218045035989170269,0⟩,⟨49846,815,1932235,218536607262208515,0⟩,⟨50101,834,1941651,219028689186645959,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band25_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1941652 1950596 3 3 :=
  agree (xs:=[⟨49874,810,1950595,219461136427882385,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band25_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1858290 1950596 3 3 :=
  (plan_ord7_7_fresh_s3_band25_slope0_cover0_part0.join plan_ord7_7_fresh_s3_band25_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s3_band25_slope0_cover0_flex : FlexibleCoverage 7 7 1858290 1950596 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s3_band25_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band25_slope0 : FlexibleCoverage 7 7 1858290 1950596 3 3 :=
  plan_ord7_7_fresh_s3_band25_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band25 : FlexibleCoverage 7 7 1858290 1950596 3 3 :=
  plan_ord7_7_fresh_s3_band25_slope0
private theorem plan_ord7_7_fresh_s3_band26_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1950596 1957190 3 3 :=
  agree (xs:=[⟨211592,3436,1957189,68389872282645744414,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band26_slope0_cover0_flex : FlexibleCoverage 7 7 1950596 1957190 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s3_band26_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band26_slope0 : FlexibleCoverage 7 7 1950596 1957190 3 3 :=
  plan_ord7_7_fresh_s3_band26_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band26 : FlexibleCoverage 7 7 1950596 1957190 3 3 :=
  plan_ord7_7_fresh_s3_band26_slope0
private theorem plan_ord7_7_fresh_s3_band27_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1957190 2086476 3 3 :=
  agree (xs:=[⟨49976,810,1973023,220563490682785613,0⟩,⟨50023,809,1985865,221202289112983212,0⟩,⟨50063,808,1997195,221766002058264620,0⟩,⟨50194,811,2018410,222797561158177272,0⟩,⟨50217,808,2031140,223439315881423136,0⟩,⟨50311,808,2051860,224463511224343812,0⟩,⟨50345,806,2064576,225096524145560480,0⟩,⟨50480,809,2086475,226178878393071902,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band27_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2086476 2253357 3 3 :=
  agree (xs:=[⟨50478,804,2099285,226814075108552084,0⟩,⟨50433,792,2121648,227905743344524786,0⟩,⟨50771,815,2134379,228581494992346556,0⟩,⟨50548,789,2155842,229613664750697951,0⟩,⟨50649,789,2178641,230736907624314255,0⟩,⟨50797,792,2203501,231951871697812989,0⟩,⟨50869,789,2228301,233192049812280745,0⟩,⟨50980,789,2253356,234435160531124269,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band27_slope0_cover0_part2 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2253357 2452984 3 3 :=
  agree (xs:=[⟨51091,789,2278412,235681188444218494,0⟩,⟨50961,771,2302609,236874236847712654,0⟩,⟨51037,769,2326313,238056967526379594,0⟩,⟨51187,772,2351705,239287924526780274,0⟩,⟨51297,772,2377081,240544528427119974,0⟩,⟨51407,772,2402457,241803994374472774,0⟩,⟨51544,774,2427658,243054818170201876,0⟩,⟨51612,771,2452983,244319934714274727,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band27_slope0_cover0_part3 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2452984 2496677 3 3 :=
  agree (xs:=[⟨49782,632,2486474,245657105540064326,0⟩,⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s3_band27_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1957190 2496677 3 3 :=
  (((plan_ord7_7_fresh_s3_band27_slope0_cover0_part0.join plan_ord7_7_fresh_s3_band27_slope0_cover0_part1).join plan_ord7_7_fresh_s3_band27_slope0_cover0_part2).join plan_ord7_7_fresh_s3_band27_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s3_band27_slope0_cover0_flex : FlexibleCoverage 7 7 1957190 2496677 3 3 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s3_band27_slope0_cover0
private theorem plan_ord7_7_fresh_s3_band27_slope0 : FlexibleCoverage 7 7 1957190 2496677 3 3 :=
  plan_ord7_7_fresh_s3_band27_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s3_band27 : FlexibleCoverage 7 7 1957190 2496677 3 3 :=
  plan_ord7_7_fresh_s3_band27_slope0
private theorem plan_ord7_7_fresh_s3 : FlexibleCoverage 7 7 1378231 2496677 3 3 :=
  (((((((((((((((((((((((((((plan_ord7_7_fresh_s3_band0.join plan_ord7_7_fresh_s3_band1).join plan_ord7_7_fresh_s3_band2).join plan_ord7_7_fresh_s3_band3).join plan_ord7_7_fresh_s3_band4).join plan_ord7_7_fresh_s3_band5).join plan_ord7_7_fresh_s3_band6).join plan_ord7_7_fresh_s3_band7).join plan_ord7_7_fresh_s3_band8).join plan_ord7_7_fresh_s3_band9).join plan_ord7_7_fresh_s3_band10).join plan_ord7_7_fresh_s3_band11).join plan_ord7_7_fresh_s3_band12).join plan_ord7_7_fresh_s3_band13).join plan_ord7_7_fresh_s3_band14).join plan_ord7_7_fresh_s3_band15).join plan_ord7_7_fresh_s3_band16).join plan_ord7_7_fresh_s3_band17).join plan_ord7_7_fresh_s3_band18).join plan_ord7_7_fresh_s3_band19).join plan_ord7_7_fresh_s3_band20).join plan_ord7_7_fresh_s3_band21).join plan_ord7_7_fresh_s3_band22).join plan_ord7_7_fresh_s3_band23).join plan_ord7_7_fresh_s3_band24).join plan_ord7_7_fresh_s3_band25).join plan_ord7_7_fresh_s3_band26).join plan_ord7_7_fresh_s3_band27)
private def plan_ord7_7_fresh_s4_band0_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17747050 0x217c8585d2521748485d1ca1745e85d12a1743685f0061740a85cfd2173dc85cf12173aa85ce4217b5185cd521733885cc5a172f685cb4a172ac85ca2217a3d85c8d21720885c76a171a885c5d216b5a817fee04ec081128a03a0680bb6202316805ac2011277fef49fed3e7f7761fcd8a7ef111fa9f27e5a01f893f7daf51f546c7cedc9f20ca7c1129ee5cc7b314dea1fe79f129e53b878a001df8cc771729d957d754a79d1194732b51c7dc470a6b1bcdc66da4c9b01456a07919fcfa65ab318c9e46062b97557c5a0ec5591ae5236413702c48df590e3323dc510de4ad30d048a6a8a221aa83b8fc00000000000 []
private theorem plan_ord7_7_fresh_s4_band0_slope0_cover0_card : Card 7 7 215340 82152 1473668 2832 30099235977332763332111 := by
  have hp : pageMix 7 7 215340 82152 1473668 2832 0 17203151 plan_ord7_7_fresh_s4_band0_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s4_band0_slope0_cover0 : Coverage 7 7 215340 82152 82152 82152 7 7 1473668 2832 30099235977332763332111 1378231 1382232 4 4 :=
  agree (xs:=[⟨185977,3455,1382231,41130787529152117895,21378⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1382232 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s4_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band0_slope0 : FlexibleCoverage 7 7 1378231 1382232 4 4 :=
  plan_ord7_7_fresh_s4_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band0 : FlexibleCoverage 7 7 1378231 1382232 4 4 :=
  plan_ord7_7_fresh_s4_band0_slope0
private theorem plan_ord7_7_fresh_s4_band1_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1382232 1391100 4 4 :=
  agree (xs:=[⟨190190,3362,1385588,43908451608239131156,19934⟩,⟨190253,3363,1388501,43939658312582627325,19894⟩,⟨190302,3363,1391099,43967437280465886939,19874⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1382232 1391100 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band1_slope0 : FlexibleCoverage 7 7 1382232 1391100 4 4 :=
  plan_ord7_7_fresh_s4_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band1 : FlexibleCoverage 7 7 1382232 1391100 4 4 :=
  plan_ord7_7_fresh_s4_band1_slope0
private theorem plan_ord7_7_fresh_s4_band2_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1391100 1393441 4 4 :=
  agree (xs:=[⟨196736,3548,1393440,52263874286348649330,22469⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1391100 1393441 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band2_slope0 : FlexibleCoverage 7 7 1391100 1393441 4 4 :=
  plan_ord7_7_fresh_s4_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band2 : FlexibleCoverage 7 7 1391100 1393441 4 4 :=
  plan_ord7_7_fresh_s4_band2_slope0
private theorem plan_ord7_7_fresh_s4_band3_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1393441 1397701 4 4 :=
  agree (xs:=[⟨202775,3684,1395619,59827972452862776484,23855⟩,⟨202818,3684,1397700,59859297259610043337,23811⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1393441 1397701 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band3_slope0 : FlexibleCoverage 7 7 1393441 1397701 4 4 :=
  plan_ord7_7_fresh_s4_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band3 : FlexibleCoverage 7 7 1393441 1397701 4 4 :=
  plan_ord7_7_fresh_s4_band3_slope0
private theorem plan_ord7_7_fresh_s4_band4_slope0_cover0_part0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1397701 1416246 4 4 :=
  agree (xs:=[⟨190508,3369,1399438,44070194220627226199,0⟩,⟨190542,3369,1401237,44089482305925058827,0⟩,⟨190577,3369,1403089,44109342101337376829,0⟩,⟨190613,3369,1404994,44129773989583012181,0⟩,⟨190650,3369,1406952,44150778364162074681,0⟩,⟨190663,3366,1408936,44171787739014499309,0⟩,⟨190738,3366,1412909,44214389645183208737,0⟩,⟨190801,3366,1416245,44250191112562044253,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band4_slope0_cover0_part1 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1416246 1432654 4 4 :=
  agree (xs:=[⟨190855,3366,1419105,44280889609844958829,0⟩,⟨190854,3360,1421670,44309759867175117823,0⟩,⟨190899,3360,1424057,44335485304269774932,0⟩,⟨190941,3360,1426286,44359502459936916703,0⟩,⟨190982,3360,1428461,44382954061062513455,0⟩,⟨191022,3360,1430583,44405839651930503100,0⟩,⟨191061,3360,1432653,44428158788127232168,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band4_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1397701 1432654 4 4 :=
  (plan_ord7_7_fresh_s4_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s4_band4_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s4_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1397701 1432654 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band4_slope0 : FlexibleCoverage 7 7 1397701 1432654 4 4 :=
  plan_ord7_7_fresh_s4_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band4 : FlexibleCoverage 7 7 1397701 1432654 4 4 :=
  plan_ord7_7_fresh_s4_band4_slope0
private theorem plan_ord7_7_fresh_s4_band5_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1432654 1456095 4 4 :=
  agree (xs:=[⟨203771,3701,1436970,60481145933647615684,0⟩,⟨203843,3701,1440439,60533666257495578796,0⟩,⟨203904,3701,1443377,60578180288903069747,0⟩,⟨203957,3701,1445930,60616869550487940106,0⟩,⟨204076,3701,1451662,60703782368584142497,0⟩,⟨204168,3701,1456094,60771017627722066399,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1432654 1456095 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band5_slope0 : FlexibleCoverage 7 7 1432654 1456095 4 4 :=
  plan_ord7_7_fresh_s4_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band5 : FlexibleCoverage 7 7 1432654 1456095 4 4 :=
  plan_ord7_7_fresh_s4_band5_slope0
private theorem plan_ord7_7_fresh_s4_band6_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1456095 1471515 4 4 :=
  agree (xs:=[⟨191596,3363,1459693,44719391940193786849,0⟩,⟨191654,3363,1462768,44752703388825467443,0⟩,⟨191705,3363,1465471,44782004707708727042,0⟩,⟨191819,3363,1471514,44847536329454652888,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1456095 1471515 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band6_slope0 : FlexibleCoverage 7 7 1456095 1471515 4 4 :=
  plan_ord7_7_fresh_s4_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band6 : FlexibleCoverage 7 7 1456095 1471515 4 4 :=
  plan_ord7_7_fresh_s4_band6_slope0
private theorem plan_ord7_7_fresh_s4_band7_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1471515 1479857 4 4 :=
  agree (xs:=[⟨204610,3704,1476150,61076961851658805017,0⟩,⟨204687,3704,1479856,61133402539519760136,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1471515 1479857 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band7_slope0 : FlexibleCoverage 7 7 1471515 1479857 4 4 :=
  plan_ord7_7_fresh_s4_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band7 : FlexibleCoverage 7 7 1471515 1479857 4 4 :=
  plan_ord7_7_fresh_s4_band7_slope0
private theorem plan_ord7_7_fresh_s4_band8_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1479857 1494207 4 4 :=
  agree (xs:=[⟨192061,3366,1482978,44971256507269869248,0⟩,⟨192181,3366,1489333,45040383345591476693,0⟩,⟨192273,3366,1494206,45093416319042835577,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1479857 1494207 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band8_slope0 : FlexibleCoverage 7 7 1479857 1494207 4 4 :=
  plan_ord7_7_fresh_s4_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band8 : FlexibleCoverage 7 7 1479857 1494207 4 4 :=
  plan_ord7_7_fresh_s4_band8_slope0
private theorem plan_ord7_7_fresh_s4_band9_slope0_cover0_part0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1494207 1527891 4 4 :=
  agree (xs:=[⟨198697,3534,1498069,53662722022651107995,0⟩,⟨198761,3534,1501297,53705282185789812451,0⟩,⟨198816,3534,1504072,53741870616874211257,0⟩,⟨198932,3534,1509923,53819079202869457994,0⟩,⟨199022,3534,1514463,53879020021299016906,0⟩,⟨199156,3541,1518123,53926329837553065719,0⟩,⟨199217,3541,1521194,53966992612184359432,0⟩,⟨199350,3541,1527890,54055703032938757062,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band9_slope0_cover0_part1 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1527891 1550793 4 4 :=
  agree (xs:=[⟨199425,3538,1533005,54123785085167206360,0⟩,⟨199505,3538,1537036,54177212208893330230,0⟩,⟨199571,3538,1540361,54221309055239392989,0⟩,⟨199627,3538,1543183,54258738358341256648,0⟩,⟨199677,3538,1545702,54292168077756930601,0⟩,⟨199778,3538,1550792,54359726881713956476,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band9_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1494207 1550793 4 4 :=
  (plan_ord7_7_fresh_s4_band9_slope0_cover0_part0.join plan_ord7_7_fresh_s4_band9_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s4_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1494207 1550793 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band9_slope0 : FlexibleCoverage 7 7 1494207 1550793 4 4 :=
  plan_ord7_7_fresh_s4_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band9 : FlexibleCoverage 7 7 1494207 1550793 4 4 :=
  plan_ord7_7_fresh_s4_band9_slope0
private theorem plan_ord7_7_fresh_s4_band10_slope0_cover0 : Coverage 7 7 215340 82152 82152 82152 7 7 1473668 2832 30099235977332763332111 1550793 1558202 4 4 :=
  agree (xs:=[⟨188208,3331,1554829,42943990901089389094,0⟩,⟨188271,3331,1558201,42979337161077742343,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1550793 1558202 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s4_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band10_slope0 : FlexibleCoverage 7 7 1550793 1558202 4 4 :=
  plan_ord7_7_fresh_s4_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band10 : FlexibleCoverage 7 7 1550793 1558202 4 4 :=
  plan_ord7_7_fresh_s4_band10_slope0
private theorem plan_ord7_7_fresh_s4_band11_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1558202 1561063 4 4 :=
  agree (xs:=[⟨205806,3641,1561062,62372823303629958002,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1558202 1561063 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band11_slope0 : FlexibleCoverage 7 7 1558202 1561063 4 4 :=
  plan_ord7_7_fresh_s4_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band11 : FlexibleCoverage 7 7 1558202 1561063 4 4 :=
  plan_ord7_7_fresh_s4_band11_slope0
private theorem plan_ord7_7_fresh_s4_band12_slope0_cover0 : Coverage 7 7 215340 82152 82152 82152 7 7 1473668 2832 30099235977332763332111 1561063 1568962 4 4 :=
  agree (xs:=[⟨187795,3267,1563668,43035471529678856268,0⟩,⟨187892,3267,1568961,43089956068841749479,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1561063 1568962 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s4_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band12_slope0 : FlexibleCoverage 7 7 1561063 1568962 4 4 :=
  plan_ord7_7_fresh_s4_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band12 : FlexibleCoverage 7 7 1561063 1568962 4 4 :=
  plan_ord7_7_fresh_s4_band12_slope0
private theorem plan_ord7_7_fresh_s4_band13_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1568962 1601908 4 4 :=
  agree (xs:=[⟨205698,3602,1573126,62553872774389682724,0⟩,⟨205912,3618,1576507,62606074363164120961,0⟩,⟨205964,3608,1583575,62712034096077881454,0⟩,⟨206072,3608,1588912,62792681513173687164,0⟩,⟨206157,3608,1593112,62856189425227493951,0⟩,⟨206335,3608,1601907,62989283411823536020,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1568962 1601908 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band13_slope0 : FlexibleCoverage 7 7 1568962 1601908 4 4 :=
  plan_ord7_7_fresh_s4_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band13 : FlexibleCoverage 7 7 1568962 1601908 4 4 :=
  plan_ord7_7_fresh_s4_band13_slope0
private theorem plan_ord7_7_fresh_s4_band14_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1601908 1613423 4 4 :=
  agree (xs:=[⟨200151,3455,1608417,55111805632806669653,0⟩,⟨200248,3455,1613422,55177557756693437743,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1601908 1613423 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band14_slope0 : FlexibleCoverage 7 7 1601908 1613423 4 4 :=
  plan_ord7_7_fresh_s4_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band14 : FlexibleCoverage 7 7 1601908 1613423 4 4 :=
  plan_ord7_7_fresh_s4_band14_slope0
private theorem plan_ord7_7_fresh_s4_band15_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1613423 1651438 4 4 :=
  agree (xs:=[⟨206755,3605,1624049,63324115163313617881,0⟩,⟨206911,3605,1631763,63441171272221210918,0⟩,⟨207084,3611,1637515,63530534241475528076,0⟩,⟨207174,3611,1641958,63598159974098229579,0⟩,⟨207366,3611,1651437,63742544066145521475,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1613423 1651438 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band15_slope0 : FlexibleCoverage 7 7 1613423 1651438 4 4 :=
  plan_ord7_7_fresh_s4_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band15 : FlexibleCoverage 7 7 1613423 1651438 4 4 :=
  plan_ord7_7_fresh_s4_band15_slope0
private theorem plan_ord7_7_fresh_s4_band16_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1651438 1667888 4 4 :=
  agree (xs:=[⟨201034,3446,1658420,55773087323740767385,0⟩,⟨201136,3446,1663697,55842631367444804596,0⟩,⟨201217,3446,1667887,55897887388844205992,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band16_slope0_cover0_flex : FlexibleCoverage 7 7 1651438 1667888 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band16_slope0 : FlexibleCoverage 7 7 1651438 1667888 4 4 :=
  plan_ord7_7_fresh_s4_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band16 : FlexibleCoverage 7 7 1651438 1667888 4 4 :=
  plan_ord7_7_fresh_s4_band16_slope0
private theorem plan_ord7_7_fresh_s4_band17_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1667888 1688525 4 4 :=
  agree (xs:=[⟨207852,3608,1676863,64129092613308505674,0⟩,⟨207986,3608,1683484,64230247130635893029,0⟩,⟨208088,3608,1688524,64307296530447633696,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band17_slope0_cover0_flex : FlexibleCoverage 7 7 1667888 1688525 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band17_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band17_slope0 : FlexibleCoverage 7 7 1667888 1688525 4 4 :=
  plan_ord7_7_fresh_s4_band17_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band17 : FlexibleCoverage 7 7 1667888 1688525 4 4 :=
  plan_ord7_7_fresh_s4_band17_slope0
private theorem plan_ord7_7_fresh_s4_band18_slope0_cover0 : Coverage 7 7 228660 87081 87081 87081 7 7 1390253 2832 37579731736413984395840 1688525 1701174 4 4 :=
  agree (xs:=[⟨201664,3443,1692526,56223819373052534575,0⟩,⟨201831,3443,1701173,56338145660336600753,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band18_slope0_cover0_flex : FlexibleCoverage 7 7 1688525 1701174 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s2_band0_slope0_cover0_card plan_ord7_7_fresh_s4_band18_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band18_slope0 : FlexibleCoverage 7 7 1688525 1701174 4 4 :=
  plan_ord7_7_fresh_s4_band18_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band18 : FlexibleCoverage 7 7 1688525 1701174 4 4 :=
  plan_ord7_7_fresh_s4_band18_slope0
private theorem plan_ord7_7_fresh_s4_band19_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1701174 1766137 4 4 :=
  agree (xs:=[⟨49182,851,1709619,207528694547847561,0⟩,⟨49231,852,1717803,207932989026116526,0⟩,⟨49270,852,1725956,208337657699546071,0⟩,⟨49299,851,1734107,208742700049206170,0⟩,⟨49337,851,1742060,209137715626884094,0⟩,⟨49204,834,1750086,209526177109786064,0⟩,⟨49252,835,1758175,209918389353209557,0⟩,⟨49330,839,1766136,210314455521401810,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band19_slope0_cover0_flex : FlexibleCoverage 7 7 1701174 1766137 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s4_band19_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band19_slope0 : FlexibleCoverage 7 7 1701174 1766137 4 4 :=
  plan_ord7_7_fresh_s4_band19_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band19 : FlexibleCoverage 7 7 1701174 1766137 4 4 :=
  plan_ord7_7_fresh_s4_band19_slope0
private theorem plan_ord7_7_fresh_s4_band20_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1766137 1772090 4 4 :=
  agree (xs:=[⟨208861,3518,1772089,65576246973165477696,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band20_slope0_cover0_flex : FlexibleCoverage 7 7 1766137 1772090 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band20_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band20_slope0 : FlexibleCoverage 7 7 1766137 1772090 4 4 :=
  plan_ord7_7_fresh_s4_band20_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band20 : FlexibleCoverage 7 7 1766137 1772090 4 4 :=
  plan_ord7_7_fresh_s4_band20_slope0
private theorem plan_ord7_7_fresh_s4_band21_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1772090 1819821 4 4 :=
  agree (xs:=[⟨49386,835,1786758,211322422839175880,0⟩,⟨49413,832,1799143,211954403286400375,0⟩,⟨49474,833,1809972,212481733426828178,0⟩,⟨49541,835,1819820,212956857923548967,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band21_slope0_cover0_flex : FlexibleCoverage 7 7 1772090 1819821 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s4_band21_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band21_slope0 : FlexibleCoverage 7 7 1772090 1819821 4 4 :=
  plan_ord7_7_fresh_s4_band21_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band21 : FlexibleCoverage 7 7 1772090 1819821 4 4 :=
  plan_ord7_7_fresh_s4_band21_slope0
private theorem plan_ord7_7_fresh_s4_band22_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1819821 1860268 4 4 :=
  agree (xs:=[⟨209913,3515,1826996,66409109199237672714,0⟩,⟨210208,3515,1841958,66637042907192740711,0⟩,⟨210417,3515,1852558,66798749965003723086,0⟩,⟨210569,3515,1860267,66916470421810445330,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band22_slope0_cover0_flex : FlexibleCoverage 7 7 1819821 1860268 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band22_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band22_slope0 : FlexibleCoverage 7 7 1819821 1860268 4 4 :=
  plan_ord7_7_fresh_s4_band22_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band22 : FlexibleCoverage 7 7 1819821 1860268 4 4 :=
  plan_ord7_7_fresh_s4_band22_slope0
private theorem plan_ord7_7_fresh_s4_band23_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1860268 1943787 4 4 :=
  agree (xs:=[⟨49671,826,1868171,215382423173485816,0⟩,⟨49708,826,1876149,215775531271403638,0⟩,⟨49745,826,1884127,216168973170354303,0⟩,⟨49820,826,1900299,216967512628114776,0⟩,⟨49890,827,1913023,217596656828389866,0⟩,⟨49942,827,1924222,218151855821942316,0⟩,⟨49856,815,1934420,218643538187490638,0⟩,⟨50111,834,1943786,219135730996307076,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band23_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1943787 1964264 4 4 :=
  agree (xs:=[⟨49970,813,1964263,220109271386692610,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band23_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1860268 1964264 4 4 :=
  (plan_ord7_7_fresh_s4_band23_slope0_cover0_part0.join plan_ord7_7_fresh_s4_band23_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s4_band23_slope0_cover0_flex : FlexibleCoverage 7 7 1860268 1964264 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s4_band23_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band23_slope0 : FlexibleCoverage 7 7 1860268 1964264 4 4 :=
  plan_ord7_7_fresh_s4_band23_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band23 : FlexibleCoverage 7 7 1860268 1964264 4 4 :=
  plan_ord7_7_fresh_s4_band23_slope0
private theorem plan_ord7_7_fresh_s4_band24_slope0_cover0 : Coverage 7 7 235320 90564 90564 90564 7 7 1390253 2529 43323303945494594687855 1964264 1974934 4 4 :=
  agree (xs:=[⟨211934,3436,1974933,68659632936364787135,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band24_slope0_cover0_flex : FlexibleCoverage 7 7 1964264 1974934 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band2_slope0_cover0_card plan_ord7_7_fresh_s4_band24_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band24_slope0 : FlexibleCoverage 7 7 1964264 1974934 4 4 :=
  plan_ord7_7_fresh_s4_band24_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band24 : FlexibleCoverage 7 7 1964264 1974934 4 4 :=
  plan_ord7_7_fresh_s4_band24_slope0
private theorem plan_ord7_7_fresh_s4_band25_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1974934 2095741 4 4 :=
  agree (xs:=[⟨50018,809,1984764,221148120688637594,0⟩,⟨50049,808,1994109,221614168371668000,0⟩,⟨50179,811,2015116,222634537683540060,0⟩,⟨50202,808,2027834,223276077990207113,0⟩,⟨50295,808,2048333,224289029520589268,0⟩,⟨50329,806,2061040,224921819051725440,0⟩,⟨50464,809,2082952,226003793290956738,0⟩,⟨50462,804,2095740,226638768142121360,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band25_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2095741 2276614 4 4 :=
  agree (xs:=[⟨50562,804,2117892,227735438143970735,0⟩,⟨50521,792,2141436,228880994797607869,0⟩,⟨50541,789,2154262,229535907403585866,0⟩,⟨50641,789,2176835,230647848303069966,0⟩,⟨50789,792,2201702,231862603193480082,0⟩,⟨50861,789,2226495,233102569360313586,0⟩,⟨50972,789,2251551,234345469232632146,0⟩,⟨51070,788,2276613,235591287418089899,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band25_slope0_cover0_part2 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2276614 2485630 4 4 :=
  agree (xs:=[⟨51037,777,2301906,236828745629745451,0⟩,⟨51033,769,2325387,238011429988849354,0⟩,⟨51183,772,2350782,239242283969371990,0⟩,⟨51293,772,2376158,240498783499661070,0⟩,⟨51403,772,2401534,241758145648942350,0⟩,⟨51540,774,2426738,243008867163584270,0⟩,⟨51608,771,2452059,244273881076083626,0⟩,⟨49779,632,2485629,245622484279980774,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band25_slope0_cover0_part3 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2485630 2496677 4 4 :=
  agree (xs:=[⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s4_band25_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1974934 2496677 4 4 :=
  (((plan_ord7_7_fresh_s4_band25_slope0_cover0_part0.join plan_ord7_7_fresh_s4_band25_slope0_cover0_part1).join plan_ord7_7_fresh_s4_band25_slope0_cover0_part2).join plan_ord7_7_fresh_s4_band25_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s4_band25_slope0_cover0_flex : FlexibleCoverage 7 7 1974934 2496677 4 4 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s4_band25_slope0_cover0
private theorem plan_ord7_7_fresh_s4_band25_slope0 : FlexibleCoverage 7 7 1974934 2496677 4 4 :=
  plan_ord7_7_fresh_s4_band25_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s4_band25 : FlexibleCoverage 7 7 1974934 2496677 4 4 :=
  plan_ord7_7_fresh_s4_band25_slope0
private theorem plan_ord7_7_fresh_s4 : FlexibleCoverage 7 7 1378231 2496677 4 4 :=
  (((((((((((((((((((((((((plan_ord7_7_fresh_s4_band0.join plan_ord7_7_fresh_s4_band1).join plan_ord7_7_fresh_s4_band2).join plan_ord7_7_fresh_s4_band3).join plan_ord7_7_fresh_s4_band4).join plan_ord7_7_fresh_s4_band5).join plan_ord7_7_fresh_s4_band6).join plan_ord7_7_fresh_s4_band7).join plan_ord7_7_fresh_s4_band8).join plan_ord7_7_fresh_s4_band9).join plan_ord7_7_fresh_s4_band10).join plan_ord7_7_fresh_s4_band11).join plan_ord7_7_fresh_s4_band12).join plan_ord7_7_fresh_s4_band13).join plan_ord7_7_fresh_s4_band14).join plan_ord7_7_fresh_s4_band15).join plan_ord7_7_fresh_s4_band16).join plan_ord7_7_fresh_s4_band17).join plan_ord7_7_fresh_s4_band18).join plan_ord7_7_fresh_s4_band19).join plan_ord7_7_fresh_s4_band20).join plan_ord7_7_fresh_s4_band21).join plan_ord7_7_fresh_s4_band22).join plan_ord7_7_fresh_s4_band23).join plan_ord7_7_fresh_s4_band24).join plan_ord7_7_fresh_s4_band25)
private def plan_ord7_7_fresh_s5_band0_slope0_cover0_card_nodes : List Node := unpackNodes 1121 0 1 21 88 1121 17801350 0x22789989e22e2787d89e1ae2707e89e1262783989e0962781389c082277e989df4e277bd89de9626fae89ddce2775789dcee2771f89bc82276df89daf62769989d9d626e7089d88e275fb86090616b57856af2158ed853c161449984e68e126888487ce1151f841e560f945838a920da238324ae0b72982726208fbb81e8660630b8129de028dc80508dff60f7f573dfb32f7e1b11f65e17cea95f0bed7b659de9bac799d15e26ab778145d939774e481ce41b71fe35c112b6e5f45b0c1869fc759dcad64a55d863455e0d016973f5633d5467cd4c97751c19a41173cea5793393b4b0533241a184204b00000400001 []
private theorem plan_ord7_7_fresh_s5_band0_slope0_cover0_card : Card 7 7 224220 84616 1429457 3001 34050315118272091225442 := by
  have hp : pageMix 7 7 224220 84616 1429457 3001 0 17241147 plan_ord7_7_fresh_s5_band0_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s5_band0_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1378231 1382148 5 5 :=
  agree (xs:=[⟨193360,3562,1382147,47368791703454445609,22617⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1382148 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band0_slope0 : FlexibleCoverage 7 7 1378231 1382148 5 5 :=
  plan_ord7_7_fresh_s5_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band0 : FlexibleCoverage 7 7 1378231 1382148 5 5 :=
  plan_ord7_7_fresh_s5_band0_slope0
private def plan_ord7_7_fresh_s5_band1_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17306101 0x217d0785d4721750e85d3fa174ee85d382174ce85f26e174ac85d2621748485d1ca1745c85d11a17c0d85d05a1740085cf92173c885ceb21738e85cdc217b2d85ccaa17308828eba07f5081dd7206f0681b79605d18814dda0495280faaa03370809e72022af8037d20000a7fc549fe1be7f44f1fbfb87eb481fa0c77e1131f6de47d57e1f3c6e7c8481f03e07baf0dec2d07a7a71e779e793651e202877bc21dc0c775ffe9d413073f339cb23a718301c079a6e9791b40ff6b1281a42d666cf399160a619f817a78c5b61bd5e88a5398393c98e4a44c113b5a3f1b88e364531ff38aaeb82305e83fad200000000000 []
private theorem plan_ord7_7_fresh_s5_band1_slope0_cover0_card : Card 7 7 219646 82152 1385247 3001 30552895263396756863190 := by
  have hp : pageMix 7 7 219646 82152 1385247 3001 0 16761890 plan_ord7_7_fresh_s5_band1_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s5_band1_slope0_cover0 : Coverage 7 7 219646 82152 82152 82152 7 7 1385247 3001 30552895263396756863190 1382148 1385401 5 5 :=
  agree (xs:=[⟨188400,3355,1385400,42926352985800012801,21418⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1382148 1385401 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band1_slope0_cover0_card plan_ord7_7_fresh_s5_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band1_slope0 : FlexibleCoverage 7 7 1382148 1385401 5 5 :=
  plan_ord7_7_fresh_s5_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band1 : FlexibleCoverage 7 7 1382148 1385401 5 5 :=
  plan_ord7_7_fresh_s5_band1_slope0
private theorem plan_ord7_7_fresh_s5_band2_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1385401 1393118 5 5 :=
  agree (xs:=[⟨190240,3362,1388239,43937319675119726277,20796⟩,⟨190288,3362,1390784,43964616860381875257,20736⟩,⟨190332,3362,1393117,43989696121404135883,20656⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1385401 1393118 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band2_slope0 : FlexibleCoverage 7 7 1385401 1393118 5 5 :=
  plan_ord7_7_fresh_s5_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band2 : FlexibleCoverage 7 7 1385401 1393118 5 5 :=
  plan_ord7_7_fresh_s5_band2_slope0
private theorem plan_ord7_7_fresh_s5_band3_slope0_cover0 : Coverage 7 7 219646 82152 82152 82152 7 7 1385247 3001 30552895263396756863190 1393118 1398663 5 5 :=
  agree (xs:=[⟨188684,3368,1394904,43041319369529073471,0⟩,⟨188719,3368,1396757,43060919166480054033,0⟩,⟨188755,3368,1398662,43081083612259947321,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1393118 1398663 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band1_slope0_cover0_card plan_ord7_7_fresh_s5_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band3_slope0 : FlexibleCoverage 7 7 1393118 1398663 5 5 :=
  plan_ord7_7_fresh_s5_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band3 : FlexibleCoverage 7 7 1393118 1398663 5 5 :=
  plan_ord7_7_fresh_s5_band3_slope0
private theorem plan_ord7_7_fresh_s5_band4_slope0_cover0_part0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1398663 1418910 5 5 :=
  agree (xs:=[⟨192981,3470,1400562,47602486476957715272,0⟩,⟨193018,3470,1402463,47624907815293414219,0⟩,⟨193055,3470,1404364,47647334420926474263,0⟩,⟨193092,3470,1406265,47669766292556556914,0⟩,⟨193129,3470,1408166,47692203428881449522,0⟩,⟨193171,3465,1412426,47741947730641644197,0⟩,⟨193239,3465,1415925,47783218700611312647,0⟩,⟨193297,3465,1418909,47818434444968039066,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band4_slope0_cover0_part1 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1418910 1471880 5 5 :=
  agree (xs:=[⟨193376,3459,1425523,47895589877095791750,0⟩,⟨193474,3459,1430574,47955169434467053419,0⟩,⟨193552,3459,1434594,48002616212478108166,0⟩,⟨193721,3459,1443304,48105497515260479622,0⟩,⟨193846,3459,1449746,48181663480651574075,0⟩,⟨193942,3459,1454694,48240199505888912091,0⟩,⟨194160,3462,1464619,48358598519251172950,0⟩,⟨194301,3462,1471879,48444741543250830588,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band4_slope0_cover0_part2 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1471880 1515841 5 5 :=
  agree (xs:=[⟨194407,3462,1477338,48509551455276425147,0⟩,⟨194516,3465,1481626,48561552590641020850,0⟩,⟨194695,3465,1490835,48671150793526741663,0⟩,⟨194827,3465,1497627,48752049863892698561,0⟩,⟨194928,3465,1502823,48813994607471020294,0⟩,⟨195008,3465,1506939,48863087232629357574,0⟩,⟨195181,3465,1515840,48969333032705423272,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band4_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1398663 1515841 5 5 :=
  ((plan_ord7_7_fresh_s5_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s5_band4_slope0_cover0_part1).join plan_ord7_7_fresh_s5_band4_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s5_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1398663 1515841 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band4_slope0 : FlexibleCoverage 7 7 1398663 1515841 5 5 :=
  plan_ord7_7_fresh_s5_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band4 : FlexibleCoverage 7 7 1398663 1515841 5 5 :=
  plan_ord7_7_fresh_s5_band4_slope0
private theorem plan_ord7_7_fresh_s5_band5_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1515841 1527530 5 5 :=
  agree (xs:=[⟨182787,3340,1522449,39884294248681440783,20116⟩,⟨182891,3341,1527529,39935732482185204535,19994⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1515841 1527530 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s5_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band5_slope0 : FlexibleCoverage 7 7 1515841 1527530 5 5 :=
  plan_ord7_7_fresh_s5_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band5 : FlexibleCoverage 7 7 1515841 1527530 5 5 :=
  plan_ord7_7_fresh_s5_band5_slope0
private theorem plan_ord7_7_fresh_s5_band6_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1527530 1549090 5 5 :=
  agree (xs:=[⟨195531,3470,1531570,49159999218914940397,0⟩,⟨195596,3470,1534909,49200023708617400850,0⟩,⟨195652,3470,1537786,49234519146370147954,0⟩,⟨195702,3470,1540355,49265328652270203779,0⟩,⟨195748,3470,1542718,49293681733194468274,0⟩,⟨195791,3470,1544927,49320192921350406447,0⟩,⟨195832,3470,1547034,49345477527386435974,0⟩,⟨195872,3470,1549089,49370151545404394134,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1527530 1549090 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band6_slope0 : FlexibleCoverage 7 7 1527530 1549090 5 5 :=
  plan_ord7_7_fresh_s5_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band6 : FlexibleCoverage 7 7 1527530 1549090 5 5 :=
  plan_ord7_7_fresh_s5_band6_slope0
private theorem plan_ord7_7_fresh_s5_band7_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1549090 1565155 5 5 :=
  agree (xs:=[⟨182876,3290,1551120,40188401301299282396,0⟩,⟨182913,3290,1553125,40208411845047525053,0⟩,⟨182950,3290,1555130,40228427226399024549,0⟩,⟨182987,3290,1557135,40248447443827052160,0⟩,⟨183024,3290,1559140,40268472495802764028,0⟩,⟨183061,3290,1561145,40288502380795214576,0⟩,⟨183098,3290,1563149,40308537097271343075,0⟩,⟨183135,3290,1565154,40328576643695987095,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1549090 1565155 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s5_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band7_slope0 : FlexibleCoverage 7 7 1549090 1565155 5 5 :=
  plan_ord7_7_fresh_s5_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band7 : FlexibleCoverage 7 7 1549090 1565155 5 5 :=
  plan_ord7_7_fresh_s5_band7_slope0
private theorem plan_ord7_7_fresh_s5_band8_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1565155 1569169 5 5 :=
  agree (xs:=[⟨195545,3395,1567173,49584049134804988159,0⟩,⟨195583,3395,1569168,49607669170000114836,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1565155 1569169 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band8_slope0 : FlexibleCoverage 7 7 1565155 1569169 5 5 :=
  plan_ord7_7_fresh_s5_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band8 : FlexibleCoverage 7 7 1565155 1569169 5 5 :=
  plan_ord7_7_fresh_s5_band8_slope0
private theorem plan_ord7_7_fresh_s5_band9_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1569169 1573824 5 5 :=
  agree (xs:=[⟨182995,3257,1573823,40413663007240171520,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1569169 1573824 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s5_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band9_slope0 : FlexibleCoverage 7 7 1569169 1573824 5 5 :=
  plan_ord7_7_fresh_s5_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band9 : FlexibleCoverage 7 7 1569169 1573824 5 5 :=
  plan_ord7_7_fresh_s5_band9_slope0
private theorem plan_ord7_7_fresh_s5_band10_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1573824 1598354 5 5 :=
  agree (xs:=[⟨195634,3383,1577588,49706560069781635840,0⟩,⟨195612,3374,1580758,49743279933614440351,0⟩,⟨195664,3374,1583506,49775654189999512823,0⟩,⟨195781,3374,1589688,49848533881570918333,0⟩,⟨195872,3374,1594496,49905254069594946421,0⟩,⟨195945,3374,1598353,49950777623086190635,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1573824 1598354 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band10_slope0 : FlexibleCoverage 7 7 1573824 1598354 5 5 :=
  plan_ord7_7_fresh_s5_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band10 : FlexibleCoverage 7 7 1573824 1598354 5 5 :=
  plan_ord7_7_fresh_s5_band10_slope0
private theorem plan_ord7_7_fresh_s5_band11_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1598354 1603600 5 5 :=
  agree (xs:=[⟨48731,857,1603599,202266208018180126,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1598354 1603600 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s5_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band11_slope0 : FlexibleCoverage 7 7 1598354 1603600 5 5 :=
  plan_ord7_7_fresh_s5_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band11 : FlexibleCoverage 7 7 1598354 1603600 5 5 :=
  plan_ord7_7_fresh_s5_band11_slope0
private theorem plan_ord7_7_fresh_s5_band12_slope0_cover0_part0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1603600 1644773 5 5 :=
  agree (xs:=[⟨196262,3389,1607747,50064362788994859055,0⟩,⟨196327,3389,1611166,50104959367362312461,0⟩,⟨196383,3389,1614111,50139947721385095580,0⟩,⟨196339,3371,1620653,50213712065116244532,0⟩,⟨196434,3371,1625677,50273136907158084058,0⟩,⟨196566,3377,1629674,50321953347621713538,0⟩,⟨196730,3377,1638331,50424668027480723287,0⟩,⟨196852,3377,1644772,50501143588065026905,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band12_slope0_cover0_part1 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1644773 1691716 5 5 :=
  agree (xs:=[⟨196946,3377,1649734,50560105666330959988,0⟩,⟨197050,3380,1653713,50608429198561143014,0⟩,⟨197213,3380,1662311,50710798109705716138,0⟩,⟨197334,3380,1668692,50786854380992435269,0⟩,⟨197369,3374,1673592,50842831710238920941,0⟩,⟨197567,3374,1684054,50967472184687624755,0⟩,⟨197712,3374,1691715,51058842522714434551,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band12_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1603600 1691716 5 5 :=
  (plan_ord7_7_fresh_s5_band12_slope0_cover0_part0.join plan_ord7_7_fresh_s5_band12_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s5_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1603600 1691716 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s5_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band12_slope0 : FlexibleCoverage 7 7 1603600 1691716 5 5 :=
  plan_ord7_7_fresh_s5_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band12 : FlexibleCoverage 7 7 1603600 1691716 5 5 :=
  plan_ord7_7_fresh_s5_band12_slope0
private theorem plan_ord7_7_fresh_s5_band13_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1691716 1744966 5 5 :=
  agree (xs:=[⟨184717,3202,1697530,41650329426925267380,0⟩,⟨184799,3202,1702096,41695750365279834028,0⟩,⟨184976,3202,1711950,41793873467254983038,0⟩,⟨185136,3205,1719203,41866011143614506992,0⟩,⟨185235,3205,1724710,41920986392884380616,0⟩,⟨185416,3202,1736447,42038270055841785668,0⟩,⟨185569,3202,1744965,42123411690504929528,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1691716 1744966 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s5_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band13_slope0 : FlexibleCoverage 7 7 1691716 1744966 5 5 :=
  plan_ord7_7_fresh_s5_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band13 : FlexibleCoverage 7 7 1691716 1744966 5 5 :=
  plan_ord7_7_fresh_s5_band13_slope0
private theorem plan_ord7_7_fresh_s5_band14_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1744966 1761406 5 5 :=
  agree (xs:=[⟨49219,834,1753289,209683451598178816,0⟩,⟨49257,834,1761405,210082131044019639,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1744966 1761406 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s5_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band14_slope0 : FlexibleCoverage 7 7 1744966 1761406 5 5 :=
  plan_ord7_7_fresh_s5_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band14 : FlexibleCoverage 7 7 1744966 1761406 5 5 :=
  plan_ord7_7_fresh_s5_band14_slope0
private theorem plan_ord7_7_fresh_s5_band15_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1761406 1767500 5 5 :=
  agree (xs:=[⟨186391,3243,1767499,42353086743304089660,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1761406 1767500 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s5_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band15_slope0 : FlexibleCoverage 7 7 1761406 1767500 5 5 :=
  plan_ord7_7_fresh_s5_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band15 : FlexibleCoverage 7 7 1761406 1767500 5 5 :=
  plan_ord7_7_fresh_s5_band15_slope0
private theorem plan_ord7_7_fresh_s5_band16_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1767500 1834539 5 5 :=
  agree (xs:=[⟨49365,835,1782278,211101440248489161,0⟩,⟨49424,835,1794863,211722573707777693,0⟩,⟨49455,833,1805909,212281275256774815,0⟩,⟨49523,835,1815981,212766748227643830,0⟩,⟨49610,835,1834538,213686350560411716,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band16_slope0_cover0_flex : FlexibleCoverage 7 7 1767500 1834539 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s5_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band16_slope0 : FlexibleCoverage 7 7 1767500 1834539 5 5 :=
  plan_ord7_7_fresh_s5_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band16 : FlexibleCoverage 7 7 1767500 1834539 5 5 :=
  plan_ord7_7_fresh_s5_band16_slope0
private theorem plan_ord7_7_fresh_s5_band17_slope0_cover0_part0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1834539 1940454 5 5 :=
  agree (xs:=[⟨186500,3120,1845247,43125758347504704035,0⟩,⟨186637,3120,1853075,43203469947552880649,0⟩,⟨186924,3120,1869473,43366478854053637304,0⟩,⟨187144,3123,1880191,43472844049868299702,0⟩,⟨187483,3123,1899541,43665975084105224332,0⟩,⟨187704,3126,1910277,43773251219975243423,0⟩,⟨188045,3126,1929723,43968142290394590134,0⟩,⟨188601,3159,1940453,44078624100066669772,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band17_slope0_cover0_part1 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1940454 2103638 5 5 :=
  agree (xs:=[⟨187802,3057,1960161,44270816967082868307,0⟩,⟨187986,3057,1970890,44377295760902287909,0⟩,⟨188290,3054,1990617,44574359583963330674,0⟩,⟨188746,3060,2013188,44797407224071301138,0⟩,⟨189029,3051,2035799,45025043446406718207,0⟩,⟨189416,3051,2058411,45250867927877372376,0⟩,⟨189838,3054,2080976,45476618987557177901,0⟩,⟨189985,3034,2103637,45703464024030068567,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band17_slope0_cover0_part2 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 2103638 2286294 5 5 :=
  agree (xs:=[⟨189777,2985,2126511,45929433626302360203,0⟩,⟨191321,3080,2148850,46164568560984051111,0⟩,⟨190398,2974,2171772,46383455639183010064,0⟩,⟨190780,2974,2194670,46611216524936834640,0⟩,⟨191162,2974,2217567,46839474274589296446,0⟩,⟨191544,2974,2240464,47068226553154564350,0⟩,⟨191991,2979,2263375,47297470991044359833,0⟩,⟨192374,2979,2286293,47527807223068985482,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band17_slope0_cover0_part3 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 2286294 2486799 5 5 :=
  agree (xs:=[⟨192106,2920,2317067,47828640370191629116,0⟩,⟨192206,2899,2340337,48067171360643679235,0⟩,⟨192517,2894,2363617,48299923370807916282,0⟩,⟨193263,2912,2394387,48602434638262442958,0⟩,⟨193835,2917,2425159,48910681588498484330,0⟩,⟨194128,2902,2455933,49220382739677831495,0⟩,⟨189330,2529,2486798,49482091824757688323,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band17_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1834539 2486799 5 5 :=
  (((plan_ord7_7_fresh_s5_band17_slope0_cover0_part0.join plan_ord7_7_fresh_s5_band17_slope0_cover0_part1).join plan_ord7_7_fresh_s5_band17_slope0_cover0_part2).join plan_ord7_7_fresh_s5_band17_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s5_band17_slope0_cover0_flex : FlexibleCoverage 7 7 1834539 2486799 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s5_band17_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band17_slope0 : FlexibleCoverage 7 7 1834539 2486799 5 5 :=
  plan_ord7_7_fresh_s5_band17_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band17 : FlexibleCoverage 7 7 1834539 2486799 5 5 :=
  plan_ord7_7_fresh_s5_band17_slope0
private theorem plan_ord7_7_fresh_s5_band18_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2486799 2496677 5 5 :=
  agree (xs:=[⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s5_band18_slope0_cover0_flex : FlexibleCoverage 7 7 2486799 2496677 5 5 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s5_band18_slope0_cover0
private theorem plan_ord7_7_fresh_s5_band18_slope0 : FlexibleCoverage 7 7 2486799 2496677 5 5 :=
  plan_ord7_7_fresh_s5_band18_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s5_band18 : FlexibleCoverage 7 7 2486799 2496677 5 5 :=
  plan_ord7_7_fresh_s5_band18_slope0
private theorem plan_ord7_7_fresh_s5 : FlexibleCoverage 7 7 1378231 2496677 5 5 :=
  ((((((((((((((((((plan_ord7_7_fresh_s5_band0.join plan_ord7_7_fresh_s5_band1).join plan_ord7_7_fresh_s5_band2).join plan_ord7_7_fresh_s5_band3).join plan_ord7_7_fresh_s5_band4).join plan_ord7_7_fresh_s5_band5).join plan_ord7_7_fresh_s5_band6).join plan_ord7_7_fresh_s5_band7).join plan_ord7_7_fresh_s5_band8).join plan_ord7_7_fresh_s5_band9).join plan_ord7_7_fresh_s5_band10).join plan_ord7_7_fresh_s5_band11).join plan_ord7_7_fresh_s5_band12).join plan_ord7_7_fresh_s5_band13).join plan_ord7_7_fresh_s5_band14).join plan_ord7_7_fresh_s5_band15).join plan_ord7_7_fresh_s5_band16).join plan_ord7_7_fresh_s5_band17).join plan_ord7_7_fresh_s5_band18)
private theorem plan_ord7_7_fresh_s6_band0_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1378231 1380361 6 6 :=
  agree (xs:=[⟨190887,3465,1378868,43833588479430634873,23662⟩,⟨190916,3465,1380360,43849989101936609929,23662⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1380361 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s6_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band0_slope0 : FlexibleCoverage 7 7 1378231 1380361 6 6 :=
  plan_ord7_7_fresh_s6_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band0 : FlexibleCoverage 7 7 1378231 1380361 6 6 :=
  plan_ord7_7_fresh_s6_band0_slope0
private def plan_ord7_7_fresh_s6_band1_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17619205 0x217cdb85d3c2174e085d342174c085d2ba1749c85f1a61747685d1921744c85d0e21742285d02a17bcf85cf62173bc85ce821738485cd921734485cc9217add85cb6a172b282b21a0765281b86206578819026052ee8123d203e7a80cdd2027d8806e7a01643800469ff2b87f8e11fd36c7f0979fb04a7e7461f90197dcbd1f5bd67d0cb1f28d67c32c1eee8e7b55edeab8c7a1919e5e2c78cbb9e0442774729da213757f41d1f6c736579c8d0470e6b9bde926deb51b13c56a5509a113e65ffe18dff660be7976d3e5a70cd5aac8529c81389f64946690fc983e2798dfc23312750a7e1c225e203cb8e00000000000 []
private theorem plan_ord7_7_fresh_s6_band1_slope0_cover0_card : Card 7 7 222000 82152 1429457 3001 31041085129599790022690 := by
  have hp : pageMix 7 7 222000 82152 1429457 3001 0 17075191 plan_ord7_7_fresh_s6_band1_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s6_band1_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1380361 1381984 6 6 :=
  agree (xs:=[⟨190114,3361,1381983,43867007651152312870,23642⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1380361 1381984 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band1_slope0_cover0_card plan_ord7_7_fresh_s6_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band1_slope0 : FlexibleCoverage 7 7 1380361 1381984 6 6 :=
  plan_ord7_7_fresh_s6_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band1 : FlexibleCoverage 7 7 1380361 1381984 6 6 :=
  plan_ord7_7_fresh_s6_band1_slope0
private theorem plan_ord7_7_fresh_s6_band2_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1381984 1393122 6 6 :=
  agree (xs:=[⟨190146,3361,1383680,43885112608148398258,23642⟩,⟨190180,3361,1385483,43904402272714825002,23622⟩,⟨190215,3361,1387340,43924262835220641033,23602⟩,⟨190251,3361,1389249,43944645157156263486,23602⟩,⟨190287,3361,1391159,43965081492988264316,23582⟩,⟨190324,3361,1393121,43986159108520869491,23542⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1381984 1393122 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s6_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band2_slope0 : FlexibleCoverage 7 7 1381984 1393122 6 6 :=
  plan_ord7_7_fresh_s6_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band2 : FlexibleCoverage 7 7 1381984 1393122 6 6 :=
  plan_ord7_7_fresh_s6_band2_slope0
private def plan_ord7_7_fresh_s6_band3_slope0_cover0_card_nodes : List Node := unpackNodes 1132 0 1 21 88 1132 18069067 0x22ce1b8b38162cdf18b17ea2cdc18b36a62c5b28b35d62cd598b157a2cd1f8b34062ccdf8b138a2cc9b8b31d62c4748b309e2cbff8b0fda2cba58b2dd62c3668b2c362cad98b2a762c2828b287e2c9dd8b06da2c94b8b23e62c0c88b21362c7ef8afeb22c7218a32be1480984c4721284b845bf60fd2c83c4a60dc7182fbf20aeeb82576e073c4817a0603fdd807c05ff4867f5755fad017de779f51757c780dedf547aa775e6823786739dd29f75f595d202572ce19c49f16f3addb41006ac765a0d1b6546a988ed15ec5456b7ea56bf6d487954d09bd1daee416f64eb83f33c720b121924491c41a5600000400001 []
private theorem plan_ord7_7_fresh_s6_band3_slope0_cover0_card : Card 7 7 222000 85438 1473668 2529 34749594119506896955811 := by
  have hp : pageMix 7 7 222000 85438 1473668 2529 0 17503451 plan_ord7_7_fresh_s6_band3_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s6_band3_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1393122 1398997 6 6 :=
  agree (xs:=[⟨191259,3472,1395094,47379295583517599845,26483⟩,⟨191297,3472,1397045,47403182722217297886,26273⟩,⟨191335,3472,1398996,47428276248850299218,25691⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1393122 1398997 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band3_slope0 : FlexibleCoverage 7 7 1393122 1398997 6 6 :=
  plan_ord7_7_fresh_s6_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band3 : FlexibleCoverage 7 7 1393122 1398997 6 6 :=
  plan_ord7_7_fresh_s6_band3_slope0
private theorem plan_ord7_7_fresh_s6_band4_slope0_cover0_part0 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1398997 1419583 6 6 :=
  agree (xs:=[⟨190537,3369,1400973,44086645557778038109,0⟩,⟨190574,3369,1402931,44107639657741252987,0⟩,⟨190611,3369,1404889,44128638760455221677,0⟩,⟨190648,3369,1406846,44149642864714833329,0⟩,⟨190661,3366,1408831,44170651969313102933,0⟩,⟨190741,3366,1413068,44216094148526522773,0⟩,⟨190807,3366,1416563,44253601531416911437,0⟩,⟨190864,3366,1419582,44286007060089324809,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band4_slope0_cover0_part1 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1419583 1439180 6 6 :=
  agree (xs:=[⟨190865,3360,1422253,44316047616590429625,0⟩,⟨190911,3360,1424694,44342346684026949821,0⟩,⟨190954,3360,1426976,44366937661538910998,0⟩,⟨190995,3360,1429151,44390391230334048008,0⟩,⟨191035,3360,1431273,44413278740384494973,0⟩,⟨191117,3360,1435624,44460216592273326405,0⟩,⟨191184,3360,1439179,44498586661859345516,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band4_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1398997 1439180 6 6 :=
  (plan_ord7_7_fresh_s6_band4_slope0_cover0_part0.join plan_ord7_7_fresh_s6_band4_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s6_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1398997 1439180 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band1_slope0_cover0_card plan_ord7_7_fresh_s6_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band4_slope0 : FlexibleCoverage 7 7 1398997 1439180 6 6 :=
  plan_ord7_7_fresh_s6_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band4 : FlexibleCoverage 7 7 1398997 1439180 6 6 :=
  plan_ord7_7_fresh_s6_band4_slope0
private theorem plan_ord7_7_fresh_s6_band5_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1439180 1454940 6 6 :=
  agree (xs:=[⟨192343,3492,1442176,47969593195656987446,0⟩,⟨192395,3492,1444830,48001460226234010022,0⟩,⟨192506,3492,1450497,48069519076237374589,0⟩,⟨192593,3492,1454939,48122895798426852446,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1439180 1454940 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band5_slope0 : FlexibleCoverage 7 7 1439180 1454940 6 6 :=
  plan_ord7_7_fresh_s6_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band5 : FlexibleCoverage 7 7 1439180 1454940 6 6 :=
  plan_ord7_7_fresh_s6_band5_slope0
private theorem plan_ord7_7_fresh_s6_band6_slope0_cover0_part0 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1454940 1491982 6 6 :=
  agree (xs:=[⟨191575,3363,1458580,44707333948577277660,0⟩,⟨191633,3363,1461654,44740640918719530161,0⟩,⟨191753,3363,1468015,44809591150808598116,0⟩,⟨191845,3363,1472892,44862488822176347122,0⟩,⟨191919,3363,1476815,44905059499267529063,0⟩,⟨191981,3363,1480102,44940742294358908373,0⟩,⟨192134,3366,1486844,45013302379791686364,0⟩,⟨192231,3366,1491981,45069201768110578165,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band6_slope0_cover0_part1 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1491982 1517740 6 6 :=
  agree (xs:=[⟨192308,3366,1496059,45113600045332747898,0⟩,⟨192372,3366,1499449,45150519026411363122,0⟩,⟨192427,3366,1502362,45182258249945198860,0⟩,⟨192476,3366,1504957,45210544332361421675,0⟩,⟨192521,3366,1507340,45236529080068728208,0⟩,⟨192563,3366,1509565,45260788189385429139,0⟩,⟨192648,3366,1514067,45309903727215555493,0⟩,⟨192770,3372,1517739,45349215155971749245,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band6_slope0_cover0_part2 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1517740 1528393 6 6 :=
  agree (xs:=[⟨192829,3372,1520858,45383337277584716113,0⟩,⟨192881,3372,1523608,45413421542449471110,0⟩,⟨192928,3372,1526092,45440621575449923859,0⟩,⟨192945,3369,1528392,45466092735990723206,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band6_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1429457 3001 31041085129599790022690 1454940 1528393 6 6 :=
  ((plan_ord7_7_fresh_s6_band6_slope0_cover0_part0.join plan_ord7_7_fresh_s6_band6_slope0_cover0_part1).join plan_ord7_7_fresh_s6_band6_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s6_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1454940 1528393 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band1_slope0_cover0_card plan_ord7_7_fresh_s6_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band6_slope0 : FlexibleCoverage 7 7 1454940 1528393 6 6 :=
  plan_ord7_7_fresh_s6_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band6 : FlexibleCoverage 7 7 1454940 1528393 6 6 :=
  plan_ord7_7_fresh_s6_band6_slope0
private theorem plan_ord7_7_fresh_s6_band7_slope0_cover0_part0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1528393 1544785 6 6 :=
  agree (xs:=[⟨193570,3435,1530564,49038756267129478489,0⟩,⟨193610,3435,1532640,49063673609319477884,0⟩,⟨193649,3435,1534664,49087973985903783678,0⟩,⟨193688,3435,1536688,49112280253133432742,0⟩,⟨193727,3435,1538712,49136592409260661616,0⟩,⟨193766,3435,1540736,49160910452535110771,0⟩,⟨193805,3435,1542760,49185234381203811495,0⟩,⟨193844,3435,1544784,49209564193511199027,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band7_slope0_cover0_part1 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1544785 1572079 6 6 :=
  agree (xs:=[⟨193923,3435,1548884,49258865682241185148,0⟩,⟨193988,3435,1552257,49299448286044042917,0⟩,⟨194044,3435,1555164,49334424847664125202,0⟩,⟨194094,3435,1557758,49365664152769524324,0⟩,⟨194140,3435,1560146,49394412835691763902,0⟩,⟨194233,3435,1564972,49452560107889490031,0⟩,⟨194217,3425,1568845,49498851654105236236,0⟩,⟨194043,3399,1572078,49536400830897827776,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band7_slope0_cover0_part2 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1572079 1596829 6 6 :=
  agree (xs:=[⟨194175,3399,1579001,49619057816169711700,0⟩,⟨194321,3404,1584259,49682348208328042932,0⟩,⟨194400,3404,1588397,49731879909519626605,0⟩,⟨194561,3404,1596828,49832898472955660502,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band7_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1528393 1596829 6 6 :=
  ((plan_ord7_7_fresh_s6_band7_slope0_cover0_part0.join plan_ord7_7_fresh_s6_band7_slope0_cover0_part1).join plan_ord7_7_fresh_s6_band7_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s6_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1528393 1596829 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band7_slope0 : FlexibleCoverage 7 7 1528393 1596829 6 6 :=
  plan_ord7_7_fresh_s6_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band7 : FlexibleCoverage 7 7 1528393 1596829 6 6 :=
  plan_ord7_7_fresh_s6_band7_slope0
private theorem plan_ord7_7_fresh_s6_band8_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1596829 1604223 6 6 :=
  agree (xs:=[⟨48734,857,1604222,202296913333666502,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1596829 1604223 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s6_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band8_slope0 : FlexibleCoverage 7 7 1596829 1604223 6 6 :=
  plan_ord7_7_fresh_s6_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band8 : FlexibleCoverage 7 7 1596829 1604223 6 6 :=
  plan_ord7_7_fresh_s6_band8_slope0
private theorem plan_ord7_7_fresh_s6_band9_slope0_cover0_part0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1604223 1655679 6 6 :=
  agree (xs:=[⟨194948,3419,1609796,49991214106980888447,0⟩,⟨195032,3419,1614176,50044040047440141324,0⟩,⟨195044,3401,1623596,50153551080822283229,0⟩,⟨195176,3401,1630515,50236705597633358774,0⟩,⟨195333,3407,1635776,50301637518238077620,0⟩,⟨195413,3407,1639962,50352097996489444770,0⟩,⟨195586,3407,1649014,50461302166141961314,0⟩,⟨195742,3410,1655678,50542806005849575176,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band9_slope0_cover0_part1 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1655679 1695549 6 6 :=
  agree (xs:=[⟨195839,3410,1660749,50604133511969399307,0⟩,⟨195916,3410,1664775,50652841619010224299,0⟩,⟨196025,3404,1673500,50756025220388820117,0⟩,⟨196149,3404,1679994,50834588180782247332,0⟩,⟨196244,3404,1684969,50894816940153484073,0⟩,⟨196446,3404,1695548,51022995764233577270,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band9_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1604223 1695549 6 6 :=
  (plan_ord7_7_fresh_s6_band9_slope0_cover0_part0.join plan_ord7_7_fresh_s6_band9_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s6_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1604223 1695549 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band9_slope0 : FlexibleCoverage 7 7 1604223 1695549 6 6 :=
  plan_ord7_7_fresh_s6_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band9 : FlexibleCoverage 7 7 1604223 1695549 6 6 :=
  plan_ord7_7_fresh_s6_band9_slope0
private theorem plan_ord7_7_fresh_s6_band10_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1695549 1763755 6 6 :=
  agree (xs:=[⟨49161,851,1705224,207311152694142646,0⟩,⟨49214,852,1714249,207756712063673273,0⟩,⟨49255,852,1722820,208181971651626338,0⟩,⟨49285,851,1731177,208597257270510158,0⟩,⟨49324,851,1739339,209002538881934983,0⟩,⟨49192,834,1747523,209400397887358030,0⟩,⟨49230,834,1755638,209798821841031267,0⟩,⟨49268,834,1763754,210197605307190376,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1695549 1763755 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s6_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band10_slope0 : FlexibleCoverage 7 7 1695549 1763755 6 6 :=
  plan_ord7_7_fresh_s6_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band10 : FlexibleCoverage 7 7 1695549 1763755 6 6 :=
  plan_ord7_7_fresh_s6_band10_slope0
private theorem plan_ord7_7_fresh_s6_band11_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1763755 1769818 6 6 :=
  agree (xs:=[⟨196998,3319,1769817,51915673118884072331,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1763755 1769818 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band11_slope0 : FlexibleCoverage 7 7 1763755 1769818 6 6 :=
  plan_ord7_7_fresh_s6_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band11 : FlexibleCoverage 7 7 1763755 1769818 6 6 :=
  plan_ord7_7_fresh_s6_band11_slope0
private theorem plan_ord7_7_fresh_s6_band12_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1769818 1818328 6 6 :=
  agree (xs:=[⟨49376,835,1784625,211217179405821363,0⟩,⟨49404,832,1797216,211859549449121880,0⟩,⟨49466,833,1808261,212397319128068149,0⟩,⟨49534,835,1818327,212882916889682970,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1769818 1818328 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s6_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band12_slope0 : FlexibleCoverage 7 7 1769818 1818328 6 6 :=
  plan_ord7_7_fresh_s6_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band12 : FlexibleCoverage 7 7 1769818 1818328 6 6 :=
  plan_ord7_7_fresh_s6_band12_slope0
private theorem plan_ord7_7_fresh_s6_band13_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1818328 1859360 6 6 :=
  agree (xs:=[⟨198007,3316,1825705,52587043940036131206,0⟩,⟨198289,3316,1840865,52769965578203716706,0⟩,⟨198488,3316,1851564,52899228010011109331,0⟩,⟨198633,3316,1859359,52993507521274226974,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1818328 1859360 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band13_slope0 : FlexibleCoverage 7 7 1818328 1859360 6 6 :=
  plan_ord7_7_fresh_s6_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band13 : FlexibleCoverage 7 7 1818328 1859360 6 6 :=
  plan_ord7_7_fresh_s6_band13_slope0
private theorem plan_ord7_7_fresh_s6_band14_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1859360 1942933 6 6 :=
  agree (xs:=[⟨49667,826,1867308,215339945014830415,0⟩,⟨49704,826,1875286,215733016997440155,0⟩,⟨49741,826,1883264,216126422832942169,0⟩,⟨49816,826,1899437,216924889349366089,0⟩,⟨49886,827,1912161,217553976321186765,0⟩,⟨49938,827,1923360,218109124988103960,0⟩,⟨49852,815,1933546,218600762922060554,0⟩,⟨50107,834,1942932,219092911382572611,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band14_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1942933 1963388 6 6 :=
  agree (xs:=[⟨49966,813,1963387,220066034930931519,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band14_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1859360 1963388 6 6 :=
  (plan_ord7_7_fresh_s6_band14_slope0_cover0_part0.join plan_ord7_7_fresh_s6_band14_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s6_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1859360 1963388 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s6_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band14_slope0 : FlexibleCoverage 7 7 1859360 1963388 6 6 :=
  plan_ord7_7_fresh_s6_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band14 : FlexibleCoverage 7 7 1859360 1963388 6 6 :=
  plan_ord7_7_fresh_s6_band14_slope0
private theorem plan_ord7_7_fresh_s6_band15_slope0_cover0 : Coverage 7 7 222000 85438 85438 85438 7 7 1473668 2529 34749594119506896955811 1963388 1974093 6 6 :=
  agree (xs:=[⟨199917,3241,1974092,54375030879732576455,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1963388 1974093 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s6_band3_slope0_cover0_card plan_ord7_7_fresh_s6_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band15_slope0 : FlexibleCoverage 7 7 1963388 1974093 6 6 :=
  plan_ord7_7_fresh_s6_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band15 : FlexibleCoverage 7 7 1963388 1974093 6 6 :=
  plan_ord7_7_fresh_s6_band15_slope0
private theorem plan_ord7_7_fresh_s6_band16_slope0_cover0_part0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1974093 2094855 6 6 :=
  agree (xs:=[⟨50014,809,1983883,221104790341428663,0⟩,⟨50045,808,1993227,221570796086494268,0⟩,⟨50175,811,2014238,222591073976361260,0⟩,⟨50198,808,2026952,223232557082583242,0⟩,⟨50291,808,2047452,224245418737177172,0⟩,⟨50325,806,2060156,224878152396784700,0⟩,⟨50460,809,2082072,225960031592499617,0⟩,⟨50458,804,2094854,226594950953030469,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band16_slope0_cover0_part1 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2094855 2274354 6 6 :=
  agree (xs:=[⟨50558,804,2117006,227691525617581544,0⟩,⟨50517,792,2140537,228836624438570584,0⟩,⟨50537,789,2153359,229491479948712789,0⟩,⟨50637,789,2175932,230603324414693814,0⟩,⟨50742,789,2199633,231773350006717339,0⟩,⟨50851,789,2224238,232990740225724304,0⟩,⟨50962,789,2249293,234233376427462529,0⟩,⟨51060,788,2274353,235478932339148616,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band16_slope0_cover0_part2 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2274354 2481544 6 6 :=
  agree (xs:=[⟨51001,775,2299688,236716132039707574,0⟩,⟨51023,769,2323071,237897602884727434,0⟩,⟨51146,770,2348445,239139606631779306,0⟩,⟨51283,772,2373851,240384437743396290,0⟩,⟨51393,772,2399227,241643540305814870,0⟩,⟨51530,774,2424437,242894006025426326,0⟩,⟨51598,771,2449749,244158763264357020,0⟩,⟨50431,679,2481543,245553248000896890,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band16_slope0_cover0_part3 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2481544 2496677 6 6 :=
  agree (xs:=[⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s6_band16_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1974093 2496677 6 6 :=
  (((plan_ord7_7_fresh_s6_band16_slope0_cover0_part0.join plan_ord7_7_fresh_s6_band16_slope0_cover0_part1).join plan_ord7_7_fresh_s6_band16_slope0_cover0_part2).join plan_ord7_7_fresh_s6_band16_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s6_band16_slope0_cover0_flex : FlexibleCoverage 7 7 1974093 2496677 6 6 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s6_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s6_band16_slope0 : FlexibleCoverage 7 7 1974093 2496677 6 6 :=
  plan_ord7_7_fresh_s6_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s6_band16 : FlexibleCoverage 7 7 1974093 2496677 6 6 :=
  plan_ord7_7_fresh_s6_band16_slope0
private theorem plan_ord7_7_fresh_s6 : FlexibleCoverage 7 7 1378231 2496677 6 6 :=
  ((((((((((((((((plan_ord7_7_fresh_s6_band0.join plan_ord7_7_fresh_s6_band1).join plan_ord7_7_fresh_s6_band2).join plan_ord7_7_fresh_s6_band3).join plan_ord7_7_fresh_s6_band4).join plan_ord7_7_fresh_s6_band5).join plan_ord7_7_fresh_s6_band6).join plan_ord7_7_fresh_s6_band7).join plan_ord7_7_fresh_s6_band8).join plan_ord7_7_fresh_s6_band9).join plan_ord7_7_fresh_s6_band10).join plan_ord7_7_fresh_s6_band11).join plan_ord7_7_fresh_s6_band12).join plan_ord7_7_fresh_s6_band13).join plan_ord7_7_fresh_s6_band14).join plan_ord7_7_fresh_s6_band15).join plan_ord7_7_fresh_s6_band16)
private theorem plan_ord7_7_fresh_s7_band0_slope0_cover0 : Coverage 7 7 219780 82152 82152 82152 7 7 1415162 3061 30647974007768006761518 1378231 1381586 7 7 :=
  agree (xs:=[⟨189260,3459,1381585,42936661231995322622,26448⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band0_slope0_cover0_flex : FlexibleCoverage 7 7 1378231 1381586 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band10_slope0_cover0_card plan_ord7_7_fresh_s7_band0_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band0_slope0 : FlexibleCoverage 7 7 1378231 1381586 7 7 :=
  plan_ord7_7_fresh_s7_band0_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band0 : FlexibleCoverage 7 7 1378231 1381586 7 7 :=
  plan_ord7_7_fresh_s7_band0_slope0
private theorem plan_ord7_7_fresh_s7_band1_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1381586 1384463 7 7 :=
  agree (xs:=[⟨192499,3449,1384462,47388142873719308484,27779⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band1_slope0_cover0_flex : FlexibleCoverage 7 7 1381586 1384463 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band1_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band1_slope0 : FlexibleCoverage 7 7 1381586 1384463 7 7 :=
  plan_ord7_7_fresh_s7_band1_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band1 : FlexibleCoverage 7 7 1381586 1384463 7 7 :=
  plan_ord7_7_fresh_s7_band1_slope0
private def plan_ord7_7_fresh_s7_band2_slope0_cover0_card_nodes : List Node := unpackNodes 1089 0 1 21 88 1089 17882094 0x217c6f85d2021746c85d1721744685d0d21741e85ef96173f285cf6a173c085cea21738e85cdc217b3385ccda1731685cbda172d485caba1728a85c98a17a1585c832171e085c6ba1717c85c51a17110817ac604a468100120354080a7aa01dfe8045aa00bb37fd8b1fe7667f5f19fc7427ed6f9fa32e7e3de1f81ed7d90f1f4c827ccce1f18367bed69edc787b0a55e97d479c6b1e489e787189deca676e439d8821751291d02ec72edd9c6da4706311bbc0a6d5a79aedc769b6199e7ae6552518b2c26002b173ca859a8755778451cbe9355604874890c8ea3d5f30dcc773076a0a566821d5503a5f400000000000 []
private theorem plan_ord7_7_fresh_s7_band2_slope0_cover0_card : Card 7 7 222000 82152 1473668 2832 31165620301619516562024 := by
  have hp : pageMix 7 7 222000 82152 1473668 2832 0 17338250 plan_ord7_7_fresh_s7_band2_slope0_cover0_card_nodes=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem plan_ord7_7_fresh_s7_band2_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2832 31165620301619516562024 1384463 1387025 7 7 :=
  agree (xs:=[⟨190201,3360,1387024,43919321954415471165,25646⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band2_slope0_cover0_flex : FlexibleCoverage 7 7 1384463 1387025 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s7_band2_slope0_cover0_card plan_ord7_7_fresh_s7_band2_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band2_slope0 : FlexibleCoverage 7 7 1384463 1387025 7 7 :=
  plan_ord7_7_fresh_s7_band2_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band2 : FlexibleCoverage 7 7 1384463 1387025 7 7 :=
  plan_ord7_7_fresh_s7_band2_slope0
private theorem plan_ord7_7_fresh_s7_band3_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2529 31198121447416260398440 1387025 1393865 7 7 :=
  agree (xs:=[⟨190246,3360,1389411,43945218822422548095,25486⟩,⟨190297,3361,1391689,43969397452046146603,25546⟩,⟨190338,3361,1393864,43992722226008752793,25506⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band3_slope0_cover0_flex : FlexibleCoverage 7 7 1387025 1393865 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s3_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band3_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band3_slope0 : FlexibleCoverage 7 7 1387025 1393865 7 7 :=
  plan_ord7_7_fresh_s7_band3_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band3 : FlexibleCoverage 7 7 1387025 1393865 7 7 :=
  plan_ord7_7_fresh_s7_band3_slope0
private theorem plan_ord7_7_fresh_s7_band4_slope0_cover0 : Coverage 7 7 219780 82152 82152 82152 7 7 1415162 3061 30647974007768006761518 1393865 1397515 7 7 :=
  agree (xs:=[⟨188813,3370,1395662,43104934868727784813,0⟩,⟨188848,3370,1397514,43124550452220052771,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band4_slope0_cover0_flex : FlexibleCoverage 7 7 1393865 1397515 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_prefix_band10_slope0_cover0_card plan_ord7_7_fresh_s7_band4_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band4_slope0 : FlexibleCoverage 7 7 1393865 1397515 7 7 :=
  plan_ord7_7_fresh_s7_band4_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band4 : FlexibleCoverage 7 7 1393865 1397515 7 7 :=
  plan_ord7_7_fresh_s7_band4_slope0
private theorem plan_ord7_7_fresh_s7_band5_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1397515 1405084 7 7 :=
  agree (xs:=[⟨192958,3470,1399381,47588551543644746059,0⟩,⟨192995,3470,1401282,47610969607059949913,0⟩,⟨193032,3470,1403183,47633392938579888774,0⟩,⟨193069,3470,1405083,47655821536905389172,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band5_slope0_cover0_flex : FlexibleCoverage 7 7 1397515 1405084 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band5_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band5_slope0 : FlexibleCoverage 7 7 1397515 1405084 7 7 :=
  plan_ord7_7_fresh_s7_band5_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band5 : FlexibleCoverage 7 7 1397515 1405084 7 7 :=
  plan_ord7_7_fresh_s7_band5_slope0
private theorem plan_ord7_7_fresh_s7_band6_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2832 31165620301619516562024 1405084 1407006 7 7 :=
  agree (xs:=[⟨190651,3369,1407005,44151346119364458397,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band6_slope0_cover0_flex : FlexibleCoverage 7 7 1405084 1407006 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s7_band2_slope0_cover0_card plan_ord7_7_fresh_s7_band6_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band6_slope0 : FlexibleCoverage 7 7 1405084 1407006 7 7 :=
  plan_ord7_7_fresh_s7_band6_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band6 : FlexibleCoverage 7 7 1405084 1407006 7 7 :=
  plan_ord7_7_fresh_s7_band6_slope0
private theorem plan_ord7_7_fresh_s7_band7_slope0_cover0_part0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1407006 1441810 7 7 :=
  agree (xs:=[⟨193145,3465,1411089,47726172349080585038,0⟩,⟨193210,3465,1414433,47765615673313189091,0⟩,⟨193266,3465,1417314,47799610629700986475,0⟩,⟨193316,3465,1419887,47829973445792072850,0⟩,⟨193379,3459,1425678,47897413194590791461,0⟩,⟨193466,3459,1430162,47950304416756451475,0⟩,⟨193537,3459,1433821,47993490021369572138,0⟩,⟨193692,3459,1441809,48087835554969936466,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band7_slope0_cover0_part1 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1441810 1494952 7 7 :=
  agree (xs:=[⟨193808,3459,1447788,48158502704323321350,0⟩,⟨193898,3459,1452426,48213366121586206275,0⟩,⟨194113,3462,1462198,48329901032780305726,0⟩,⟨194252,3462,1469356,48414796718754117650,0⟩,⟨194357,3462,1474763,48478975407175285272,0⟩,⟨194440,3462,1479037,48529736863962473350,0⟩,⟨194644,3465,1488212,48639912073245238450,0⟩,⟨194775,3465,1494951,48720172628947187463,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band7_slope0_cover0_part2 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1494952 1519494 7 7 :=
  agree (xs:=[⟨194875,3465,1500096,48781484120112338713,0⟩,⟨194954,3465,1504161,48829947046802845875,0⟩,⟨195125,3465,1512959,48934928910190760588,0⟩,⟨195252,3465,1519493,49012969625502457714,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band7_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1407006 1519494 7 7 :=
  ((plan_ord7_7_fresh_s7_band7_slope0_cover0_part0.join plan_ord7_7_fresh_s7_band7_slope0_cover0_part1).join plan_ord7_7_fresh_s7_band7_slope0_cover0_part2)
private theorem plan_ord7_7_fresh_s7_band7_slope0_cover0_flex : FlexibleCoverage 7 7 1407006 1519494 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band7_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band7_slope0 : FlexibleCoverage 7 7 1407006 1519494 7 7 :=
  plan_ord7_7_fresh_s7_band7_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band7 : FlexibleCoverage 7 7 1407006 1519494 7 7 :=
  plan_ord7_7_fresh_s7_band7_slope0
private theorem plan_ord7_7_fresh_s7_band8_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1519494 1524532 7 7 :=
  agree (xs:=[⟨182826,3340,1524531,39918084790591907106,9480⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band8_slope0_cover0_flex : FlexibleCoverage 7 7 1519494 1524532 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s7_band8_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band8_slope0 : FlexibleCoverage 7 7 1519494 1524532 7 7 :=
  plan_ord7_7_fresh_s7_band8_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band8 : FlexibleCoverage 7 7 1519494 1524532 7 7 :=
  plan_ord7_7_fresh_s7_band8_slope0
private theorem plan_ord7_7_fresh_s7_band9_slope0_cover0 : Coverage 7 7 222000 82152 82152 82152 7 7 1473668 2832 31165620301619516562024 1524532 1528155 7 7 :=
  agree (xs:=[⟨192967,3372,1528154,45463197930488131817,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band9_slope0_cover0_flex : FlexibleCoverage 7 7 1524532 1528155 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s7_band2_slope0_cover0_card plan_ord7_7_fresh_s7_band9_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band9_slope0 : FlexibleCoverage 7 7 1524532 1528155 7 7 :=
  plan_ord7_7_fresh_s7_band9_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band9 : FlexibleCoverage 7 7 1524532 1528155 7 7 :=
  plan_ord7_7_fresh_s7_band9_slope0
private theorem plan_ord7_7_fresh_s7_band10_slope0_cover0_part0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1528155 1546778 7 7 :=
  agree (xs:=[⟨195524,3470,1531210,49155689841659118450,0⟩,⟨195576,3470,1533882,49187706780514319750,0⟩,⟨195623,3470,1536296,49216653958715800571,0⟩,⟨195667,3470,1538557,49243761006966679761,0⟩,⟨195709,3470,1540714,49269642736308969372,0⟩,⟨195749,3470,1542769,49294298193213021872,0⟩,⟨195788,3470,1544773,49318343077191706514,0⟩,⟨195827,3470,1546777,49342393699379799201,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band10_slope0_cover0_part1 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1546778 1548781 7 7 :=
  agree (xs:=[⟨195866,3470,1548780,49366450058090119275,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band10_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1528155 1548781 7 7 :=
  (plan_ord7_7_fresh_s7_band10_slope0_cover0_part0.join plan_ord7_7_fresh_s7_band10_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s7_band10_slope0_cover0_flex : FlexibleCoverage 7 7 1528155 1548781 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band10_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band10_slope0 : FlexibleCoverage 7 7 1528155 1548781 7 7 :=
  plan_ord7_7_fresh_s7_band10_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band10 : FlexibleCoverage 7 7 1528155 1548781 7 7 :=
  plan_ord7_7_fresh_s7_band10_slope0
private theorem plan_ord7_7_fresh_s7_band11_slope0_cover0_part0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1548781 1564830 7 7 :=
  agree (xs:=[⟨182870,3290,1550795,40185156804206879559,0⟩,⟨182907,3290,1552800,40205166563335198330,0⟩,⟨182944,3290,1554805,40225181160314153438,0⟩,⟨182981,3290,1556810,40245200593617358066,0⟩,⟨183018,3290,1558815,40265224861716310265,0⟩,⟨183055,3290,1560820,40285253963080406365,0⟩,⟨183092,3290,1562824,40305287896176927545,0⟩,⟨183129,3290,1564829,40325326659471053282,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band11_slope0_cover0_part1 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1564830 1566835 7 7 :=
  agree (xs:=[⟨183166,3290,1566834,40345370251425847884,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band11_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1548781 1566835 7 7 :=
  (plan_ord7_7_fresh_s7_band11_slope0_cover0_part0.join plan_ord7_7_fresh_s7_band11_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s7_band11_slope0_cover0_flex : FlexibleCoverage 7 7 1548781 1566835 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s7_band11_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band11_slope0 : FlexibleCoverage 7 7 1548781 1566835 7 7 :=
  plan_ord7_7_fresh_s7_band11_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band11 : FlexibleCoverage 7 7 1548781 1566835 7 7 :=
  plan_ord7_7_fresh_s7_band11_slope0
private theorem plan_ord7_7_fresh_s7_band12_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1566835 1568854 7 7 :=
  agree (xs:=[⟨195577,3395,1568853,49603939324666337075,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band12_slope0_cover0_flex : FlexibleCoverage 7 7 1566835 1568854 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band12_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band12_slope0 : FlexibleCoverage 7 7 1566835 1568854 7 7 :=
  plan_ord7_7_fresh_s7_band12_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band12 : FlexibleCoverage 7 7 1566835 1568854 7 7 :=
  plan_ord7_7_fresh_s7_band12_slope0
private theorem plan_ord7_7_fresh_s7_band13_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1568854 1573551 7 7 :=
  agree (xs:=[⟨182990,3257,1573550,40410951911384951460,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band13_slope0_cover0_flex : FlexibleCoverage 7 7 1568854 1573551 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s7_band13_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band13_slope0 : FlexibleCoverage 7 7 1568854 1573551 7 7 :=
  plan_ord7_7_fresh_s7_band13_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band13 : FlexibleCoverage 7 7 1568854 1573551 7 7 :=
  plan_ord7_7_fresh_s7_band13_slope0
private theorem plan_ord7_7_fresh_s7_band14_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1573551 1598195 7 7 :=
  agree (xs:=[⟨195629,3383,1577324,49703448826188628855,0⟩,⟨195607,3374,1580494,49740167566748653680,0⟩,⟨195660,3374,1583294,49773163497226575349,0⟩,⟨195778,3374,1589529,49846664521208874948,0⟩,⟨195869,3374,1594337,49903383671665825316,0⟩,⟨195942,3374,1598194,49948906393346147039,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band14_slope0_cover0_flex : FlexibleCoverage 7 7 1573551 1598195 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band14_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band14_slope0 : FlexibleCoverage 7 7 1573551 1598195 7 7 :=
  plan_ord7_7_fresh_s7_band14_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band14 : FlexibleCoverage 7 7 1573551 1598195 7 7 :=
  plan_ord7_7_fresh_s7_band14_slope0
private theorem plan_ord7_7_fresh_s7_band15_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1598195 1603392 7 7 :=
  agree (xs:=[⟨48730,857,1603391,202255973414263945,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band15_slope0_cover0_flex : FlexibleCoverage 7 7 1598195 1603392 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s7_band15_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band15_slope0 : FlexibleCoverage 7 7 1598195 1603392 7 7 :=
  plan_ord7_7_fresh_s7_band15_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band15 : FlexibleCoverage 7 7 1598195 1603392 7 7 :=
  plan_ord7_7_fresh_s7_band15_slope0
private theorem plan_ord7_7_fresh_s7_band16_slope0_cover0_part0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1603392 1644562 7 7 :=
  agree (xs:=[⟨196258,3389,1607536,50061865061201059782,0⟩,⟨196323,3389,1610955,50102460653939923975,0⟩,⟨196379,3389,1613901,50137448159205450208,0⟩,⟨196335,3371,1620442,50211210715698565679,0⟩,⟨196430,3371,1625465,50270634120063595883,0⟩,⟨196562,3377,1629463,50319449380922925892,0⟩,⟨196726,3377,1638120,50422161582963086238,0⟩,⟨196848,3377,1644561,50498635302389258083,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band16_slope0_cover0_part1 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1644562 1691505 7 7 :=
  agree (xs:=[⟨196942,3377,1649523,50557595963284199637,0⟩,⟨197046,3380,1653502,50605918335274555561,0⟩,⟨197209,3380,1662100,50708284792708070847,0⟩,⟨197330,3380,1668482,50784339244629172399,0⟩,⟨197365,3374,1673381,50840315236812442015,0⟩,⟨197563,3374,1683843,50964952740178462722,0⟩,⟨197708,3374,1691504,51056320905498237685,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band16_slope0_cover0 : Coverage 7 7 224220 84616 84616 84616 7 7 1429457 3001 34050315118272091225442 1603392 1691505 7 7 :=
  (plan_ord7_7_fresh_s7_band16_slope0_cover0_part0.join plan_ord7_7_fresh_s7_band16_slope0_cover0_part1)
private theorem plan_ord7_7_fresh_s7_band16_slope0_cover0_flex : FlexibleCoverage 7 7 1603392 1691505 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s5_band0_slope0_cover0_card plan_ord7_7_fresh_s7_band16_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band16_slope0 : FlexibleCoverage 7 7 1603392 1691505 7 7 :=
  plan_ord7_7_fresh_s7_band16_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band16 : FlexibleCoverage 7 7 1603392 1691505 7 7 :=
  plan_ord7_7_fresh_s7_band16_slope0
private theorem plan_ord7_7_fresh_s7_band17_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1691505 1744687 7 7 :=
  agree (xs:=[⟨184713,3202,1697308,41648114374787620276,0⟩,⟨184795,3202,1701873,41693534162627650856,0⟩,⟨184971,3202,1711672,41791100122171093840,0⟩,⟨185131,3205,1718925,41863235524595405300,0⟩,⟨185230,3205,1724432,41918209044056655974,0⟩,⟨185411,3202,1736168,42035489025705797020,0⟩,⟨185564,3202,1744686,42120627995656167166,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band17_slope0_cover0_flex : FlexibleCoverage 7 7 1691505 1744687 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s7_band17_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band17_slope0 : FlexibleCoverage 7 7 1691505 1744687 7 7 :=
  plan_ord7_7_fresh_s7_band17_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band17 : FlexibleCoverage 7 7 1691505 1744687 7 7 :=
  plan_ord7_7_fresh_s7_band17_slope0
private theorem plan_ord7_7_fresh_s7_band18_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1744687 1761406 7 7 :=
  agree (xs:=[⟨49218,834,1753076,209672964888502798,0⟩,⟨49257,834,1761405,210082131044019639,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band18_slope0_cover0_flex : FlexibleCoverage 7 7 1744687 1761406 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s7_band18_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band18_slope0 : FlexibleCoverage 7 7 1744687 1761406 7 7 :=
  plan_ord7_7_fresh_s7_band18_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band18 : FlexibleCoverage 7 7 1744687 1761406 7 7 :=
  plan_ord7_7_fresh_s7_band18_slope0
private theorem plan_ord7_7_fresh_s7_band19_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1761406 1767665 7 7 :=
  agree (xs:=[⟨186394,3243,1767664,42354761295323314466,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band19_slope0_cover0_flex : FlexibleCoverage 7 7 1761406 1767665 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s7_band19_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band19_slope0 : FlexibleCoverage 7 7 1761406 1767665 7 7 :=
  plan_ord7_7_fresh_s7_band19_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band19 : FlexibleCoverage 7 7 1761406 1767665 7 7 :=
  plan_ord7_7_fresh_s7_band19_slope0
private theorem plan_ord7_7_fresh_s7_band20_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 1767665 1835179 7 7 :=
  agree (xs:=[⟨49368,835,1782918,211133002499137314,0⟩,⟨49396,832,1795503,211775251739174673,0⟩,⟨49458,833,1806551,212312920623257644,0⟩,⟨49526,835,1816621,212798427632966085,0⟩,⟨49613,835,1835178,213718094185535102,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band20_slope0_cover0_flex : FlexibleCoverage 7 7 1767665 1835179 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s7_band20_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band20_slope0 : FlexibleCoverage 7 7 1767665 1835179 7 7 :=
  plan_ord7_7_fresh_s7_band20_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band20 : FlexibleCoverage 7 7 1767665 1835179 7 7 :=
  plan_ord7_7_fresh_s7_band20_slope0
private theorem plan_ord7_7_fresh_s7_band21_slope0_cover0_part0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1835179 1941075 7 7 :=
  agree (xs:=[⟨186511,3120,1845876,43131995551417434577,0⟩,⟨186648,3120,1853703,43209712398793453611,0⟩,⟨186934,3120,1870045,43372163764013159191,0⟩,⟨187154,3123,1880761,43478535441185723155,0⟩,⟨187494,3123,1900169,43672248522633334280,0⟩,⟨187715,3126,1910904,43779531786508388477,0⟩,⟨188056,3126,1930350,43974435749295224707,0⟩,⟨188612,3159,1941074,44084924834710499028,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band21_slope0_cover0_part1 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1941075 2106047 7 7 :=
  agree (xs:=[⟨187813,3057,1960802,44277179234885335559,0⟩,⟨187997,3057,1971532,44383665072007397295,0⟩,⟨188331,3054,1993010,44598150247156585675,0⟩,⟨188787,3060,2015576,44821252297254524107,0⟩,⟨189070,3051,2038194,45048943683653035142,0⟩,⟨189457,3051,2060806,45274822525008289319,0⟩,⟨189879,3054,2083369,45500627562864825391,0⟩,⟨190026,3034,2106046,45727526471929343932,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band21_slope0_cover0_part2 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 2106047 2289257 7 7 :=
  agree (xs:=[⟨189817,2985,2128900,45953154589189247128,0⟩,⟨190065,2974,2151812,46185317303088783445,0⟩,⟨190447,2974,2174709,46412643180892489871,0⟩,⟨190829,2974,2197607,46640467929837458317,0⟩,⟨191211,2974,2220504,46868789245101771210,0⟩,⟨191593,2974,2243401,47097604787261063590,0⟩,⟨191937,2971,2266354,47327513106796646580,0⟩,⟨192358,2974,2289256,47557311224139432719,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band21_slope0_cover0_part3 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 2289257 2458882 7 7 :=
  agree (xs:=[⟨192234,2926,2320018,47858829593912173594,0⟩,⟨192254,2899,2343288,48096467436745912403,0⟩,⟨192565,2894,2366574,48329281199779156546,0⟩,⟨193311,2912,2397326,48631872071761577126,0⟩,⟨193883,2917,2428093,48940199369893397058,0⟩,⟨194176,2902,2458881,49249980466612367783,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band21_slope0_cover0 : Coverage 7 7 208680 82152 82152 82152 7 7 1390253 2529 28867577726858454743910 1835179 2458882 7 7 :=
  (((plan_ord7_7_fresh_s7_band21_slope0_cover0_part0.join plan_ord7_7_fresh_s7_band21_slope0_cover0_part1).join plan_ord7_7_fresh_s7_band21_slope0_cover0_part2).join plan_ord7_7_fresh_s7_band21_slope0_cover0_part3)
private theorem plan_ord7_7_fresh_s7_band21_slope0_cover0_flex : FlexibleCoverage 7 7 1835179 2458882 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band3_slope0_cover0_card plan_ord7_7_fresh_s7_band21_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band21_slope0 : FlexibleCoverage 7 7 1835179 2458882 7 7 :=
  plan_ord7_7_fresh_s7_band21_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band21 : FlexibleCoverage 7 7 1835179 2458882 7 7 :=
  plan_ord7_7_fresh_s7_band21_slope0
private theorem plan_ord7_7_fresh_s7_band22_slope0_cover0 : Coverage 7 7 55500 21770 21770 21770 7 7 248259 632 137390884612026458864 2458882 2496677 7 7 :=
  agree (xs:=[⟨49803,632,2492390,245899512578997330,0⟩,⟨49819,632,2496676,246084271989913194,0⟩]) (by decide +kernel)
private theorem plan_ord7_7_fresh_s7_band22_slope0_cover0_flex : FlexibleCoverage 7 7 2458882 2496677 7 7 :=
  FlexibleCoverage.of_card plan_ord7_7_fresh_s0_band9_slope0_cover0_card plan_ord7_7_fresh_s7_band22_slope0_cover0
private theorem plan_ord7_7_fresh_s7_band22_slope0 : FlexibleCoverage 7 7 2458882 2496677 7 7 :=
  plan_ord7_7_fresh_s7_band22_slope0_cover0_flex
private theorem plan_ord7_7_fresh_s7_band22 : FlexibleCoverage 7 7 2458882 2496677 7 7 :=
  plan_ord7_7_fresh_s7_band22_slope0
private theorem plan_ord7_7_fresh_s7 : FlexibleCoverage 7 7 1378231 2496677 7 7 :=
  ((((((((((((((((((((((plan_ord7_7_fresh_s7_band0.join plan_ord7_7_fresh_s7_band1).join plan_ord7_7_fresh_s7_band2).join plan_ord7_7_fresh_s7_band3).join plan_ord7_7_fresh_s7_band4).join plan_ord7_7_fresh_s7_band5).join plan_ord7_7_fresh_s7_band6).join plan_ord7_7_fresh_s7_band7).join plan_ord7_7_fresh_s7_band8).join plan_ord7_7_fresh_s7_band9).join plan_ord7_7_fresh_s7_band10).join plan_ord7_7_fresh_s7_band11).join plan_ord7_7_fresh_s7_band12).join plan_ord7_7_fresh_s7_band13).join plan_ord7_7_fresh_s7_band14).join plan_ord7_7_fresh_s7_band15).join plan_ord7_7_fresh_s7_band16).join plan_ord7_7_fresh_s7_band17).join plan_ord7_7_fresh_s7_band18).join plan_ord7_7_fresh_s7_band19).join plan_ord7_7_fresh_s7_band20).join plan_ord7_7_fresh_s7_band21).join plan_ord7_7_fresh_s7_band22)
private theorem plan_ord7_7_fresh_tail : FlexibleCoverage 7 7 1378231 2496677 0 7 :=
  (((((((plan_ord7_7_fresh_s0.stack plan_ord7_7_fresh_s1).stack plan_ord7_7_fresh_s2).stack plan_ord7_7_fresh_s3).stack plan_ord7_7_fresh_s4).stack plan_ord7_7_fresh_s5).stack plan_ord7_7_fresh_s6).stack plan_ord7_7_fresh_s7)
private theorem plan_ord7_7_fresh : FlexibleCoverage 7 7 917497 2496677 0 7 :=
  FlexibleCoverage.join plan_ord7_7_fresh_prefix plan_ord7_7_fresh_tail
theorem plan_ord7_7 : FlexiblePlanB 7 7 := FlexibleCoverage.complete plan_ord7_7_fresh
end Aster71.Bevel
end
section

set_option linter.all false
set_option maxHeartbeats 14000000
set_option maxRecDepth 38000
namespace Aster71.Bevel
open Swell
private def ns_ord8_21 : List Node := unpackNodes 19 0 1 15 320 19 1240391 0x9d279d259d2795489d259d259d2395489d259d2395469d239d219d2395449d219d219d2195449d1f9d1f95429d1f9d1d9d1f95409d1d9d1d9d1b95409d1b9d1995409d199d199d19953c9d179d17953c9d179d159d15953a9d139d159d1395369d139d1195369d119d119d0f95349d0d9d0f9d0d95309d0d9d0b95309d099d099d09952e9d079d079d05952c9d059d0395289d039d039d0195269cff9cff95249cfd9cfd9cfb95209cfb9cf99cf9951e9cf59cf7951a9cf59cf39cf195189cf19cef9cef95129ced9ceb95129ce99ce79ce7950e9ce59ce39ce395089cdf9cdf95069cdd9cdb9cd995009cd99cd594fc9cd59cd19cd194f69ccf9ccb9ccb94f29cc79cc594ee9cc39cc19cbf94e69cbd9cb99cb994e09cb39cb394da9caf9cad9cab94d29ca79ca59ca194cc9c9d9c9b94c49c979c959c9194ba9c8d9c8994b49c859c819c7f94a89c799c779c73949c9c6d9c6994929c639c5f9c5d94869c539c519c4d94769c459c41946c9c379c339c2f945a9c279c219c1b94489c119c0d94389c019bfb9bf794229be99be394129bd59bcf9bc993f69bb99bb39ba382f2898b893f821688a1884d87f780dc874d86f186957f8285db85777e6c84af844783d77cda82ff828b82137b20812380a579bc7fa37f1b7e8f77b67d757cdf76127baf7b0f7a6973ac791b786b77b5710a7645757f6ee873f57323724b6bc670976faf6ec168546cdf6be1658669db68c767ad617265756443630f5cf2609b5f4f594e5cad5b4959dd540256fd55754fbe526350c34f1949944bc149ff483342e0449542ad3d883edb3cd93acb35ee36b7349132652dd22e0f2bc72778274524ed228b1e941dd51b6118e7155a140711810e4605d500010001000000014d55 []
private theorem card_ord8_21 : Card 21 8 10808 4734 30400 108 521165710021083554:= by
  have hp : pageMix 21 8 10808 4734 30400 108 0 1231068 ns_ord8_21=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ord8_21_0_0_0_range0_slope0 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 0 0 :=
  agree (xs:=[⟨10159,140,2773638,499328618243871,1571⟩,⟨10223,140,2854134,507107642550199,1571⟩,⟨10174,137,2854135,507005098536154,1556⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope1 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 1 1 :=
  agree (xs:=[⟨10159,140,2773638,499389074792127,1593⟩,⟨10223,140,2854134,507171675928199,1593⟩,⟨10174,137,2854135,507079140026238,1568⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope2 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 2 2 :=
  agree (xs:=[⟨10159,140,2773638,499446473743954,1623⟩,⟨10223,140,2854134,507232559875066,1623⟩,⟨10174,137,2854135,507152077558653,1584⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope3 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 3 3 :=
  agree (xs:=[⟨10159,140,2773638,499498004468157,1667⟩,⟨10223,140,2854134,507287374054469,1667⟩,⟨10174,137,2854135,507223684923063,1606⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope4 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 4 4 :=
  agree (xs:=[⟨10159,140,2773638,499537595567140,1737⟩,⟨10223,140,2854134,507329869067724,1737⟩,⟨10174,137,2854135,507289396798767,1642⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope5 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 5 5 :=
  agree (xs:=[⟨10159,140,2773638,499597614120160,1800⟩,⟨10223,140,2854134,507394491245688,1800⟩,⟨10174,137,2854135,507345485379190,1704⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope6 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 6 6 :=
  agree (xs:=[⟨10159,140,2773638,499723812963042,1800⟩,⟨10223,140,2854134,507517073671488,1800⟩,⟨10158,136,2854135,507419587622977,1800⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope7 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 7 7 :=
  agree (xs:=[⟨10144,139,2773638,499948868240949,1800⟩,⟨10207,139,2854134,507639677967288,1800⟩,⟨10158,136,2854135,507525456287825,1800⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0_slope8 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 8 8 :=
  agree (xs:=[⟨10207,140,2773638,505858778275492,1619⟩,⟨10223,140,2854134,507819314832618,1619⟩,⟨10158,136,2854135,507639785194666,1800⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range0 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 2854136 0 8 :=
  ((((((((cov_ord8_21_0_0_0_range0_slope0.stack cov_ord8_21_0_0_0_range0_slope1).stack cov_ord8_21_0_0_0_range0_slope2).stack cov_ord8_21_0_0_0_range0_slope3).stack cov_ord8_21_0_0_0_range0_slope4).stack cov_ord8_21_0_0_0_range0_slope5).stack cov_ord8_21_0_0_0_range0_slope6).stack cov_ord8_21_0_0_0_range0_slope7).stack cov_ord8_21_0_0_0_range0_slope8)
private theorem cov_ord8_21_0_0_0_range1_part0 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2854136 3602418 0 8 :=
  agree (xs:=[⟨10236,137,2934631,515435234999920,0⟩,⟨10236,137,2934632,515435234999920,0⟩,⟨10281,136,3014034,523149710592271,0⟩,⟨10342,136,3093435,530815734504257,0⟩,⟨10373,134,3180785,539061156717705,0⟩,⟨10439,134,3268135,547534691804850,0⟩,⟨10499,131,3425535,562393422405232,0⟩,⟨10507,131,3436156,563445019658056,0⟩,⟨10589,129,3602417,579322388871856,0⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range1_part1 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 3602418 4142693 0 8 :=
  agree (xs:=[⟨10595,129,3610473,580121321693906,0⟩,⟨10655,126,3781302,596342184906499,0⟩,⟨10660,126,3787450,597027144398637,0⟩,⟨10689,122,3955101,612819187288860,0⟩,⟨10695,122,3962928,613657599461975,0⟩,⟨10768,120,4137682,630268649707790,0⟩,⟨10772,120,4142692,630838849688845,0⟩]) (by decide +kernel)
private theorem cov_ord8_21_0_0_0_range1 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2854136 4142693 0 8 :=
  (cov_ord8_21_0_0_0_range1_part0.join cov_ord8_21_0_0_0_range1_part1)
private theorem cov_ord8_21_0_0_0 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 2752491 4142693 0 8 :=
  (cov_ord8_21_0_0_0_range0.join cov_ord8_21_0_0_0_range1)
private theorem cov_ord8_21_0_0_8 : Coverage 21 8 10808 4734 4734 4734 8 8 30400 108 521165710021083554 4142693 5171687 0 8 :=
  agree (xs:=[⟨10842,118,4318112,647586827907614,0⟩,⟨10911,116,4497785,664765276691264,0⟩,⟨10920,114,4591569,673526596925790,0⟩,⟨10981,114,4685353,682701385953883,0⟩,⟨11043,112,4867836,700053247143142,0⟩,⟨11048,110,4963017,709148362180436,0⟩,⟨11107,110,5058198,718353467167739,0⟩,⟨11177,110,5171686,729349589606006,0⟩]) (by decide +kernel)
theorem plan_ord8_21 : PlanB 21 8 := ⟨10808,4734,30400,108,521165710021083554,card_ord8_21,(cov_ord8_21_0_0_0.join cov_ord8_21_0_0_8)⟩
end Aster71.Bevel
end
section

set_option linter.all false
set_option maxHeartbeats 14000000
set_option maxRecDepth 38000
namespace Aster71.Bevel
open Swell
private def ns_ord9_24 : List Node := unpackNodes 236 0 1 18 320 236 16706831 0x1d0e9fa1d0f3bbee871fd0e1f9dd374377e7729d0d9fa1aef3b7ae8697d0d0f9db074331e769dd0c7fa18af3b32e8603d0be79d8b742e5e7605d0b3fa163f3ae4e8563d0aa79d6274291e7561d09efa139f3a8ee84b7d093f9d3674239e74a9d0887a10af3a30e83fbd07bf9d06741d7e73e5d06f7a0d7f39cce832bd061f9cd17416be7311d053fa0a0f395ce8247d04579c97740f7e7221d0367a063f38e0e8153d025f9c5874075e711dd014fa021f385ae803fd002f9c1273fe9e6ffdcff0f9fd6f37c6e7f0fcfdcf9bc573f4be6ec1cfc7f9f85f3722e7dbfcfb279b6f73e9be6d61cf9b79f2af366ae7c4bcf82f9b1073dd9e6bd9cf6979ec4f359ee7aa7cf4e79aa473d01e6a21cf3179e53f34b6e78d7cf12f9a2c73c0be6835cef279dd3f33b4e76c7cecff99a573af9e6601ceab79d43f3290e746fce847990c739bde638dce5a79c9ef3144e71cbce2df985d73859e60b9cdfdf9be3f2fc6e6ec3cdcaf9795736bfe5d7dcd93f9b0bf2e10e6b43cd59796ad734e7e59bdcd1979a11f2c16e6737ccd4f95a1732c3e555dcc8af98eef29c6e627bcc3a794677303fe5045cbe2f9798f2710e5ce3cb84792f572d47e4a39cb1cf9602f23d6e5647caabf913c729bbe4305ca2ff941cf1ffae4e57c9a778f2972579e3a51c911791d2f1b4ae44b3c86b78ca372047e2fb5c7b2f8f04f158ce38dfc6e678988719dbe2291c601f8b87f0e6ae2a1fc500f85a5711d1e1219c3dff8723f0568e1777c298f80b470797cb7516b4aed32bd994ab3083643dec1c7581f1ae8855c906b510d5c08ab2c7542e6a11653ed9a5ffd4b0b69142d132aa1d2f411267a334ef059bd893635666abcbc8096b5b2a5c64bfc490378fca91d7a63429c55c6898af0f78e155242027818e5004ddf8a0bdcd27a0eeefe45d53339ce170e74de3adb334b500668102cb4258af7305335db44b705d6383aaec453816a182d36932593f47ff08ad2d09ec9fa083c8827301cd8e019aef300d05a3b4a7c8934bc238b2409b473b50ce3716648265d43f6d8183c0000200004000038f91 []
private theorem card_ord9_24 : Card 24 9 114715 50480 332041 1131 8944892618236667799915:= by
  have hp : pageMix 24 9 114715 50480 332041 1131 0 16591542 ns_ord9_24=true := by decide +kernel
  refine Prefix.closedCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ord9_24_0_0_0 : Coverage 24 9 114715 50480 50480 50480 9 9 332041 1131 8944892618236667799915 3145704 4694738 0 9 :=
  agree (xs:=[⟨108871,1293,3338879,7479504936582491356,0⟩,⟨110190,1293,3520653,7704458455839094939,0⟩,⟨110761,1255,3709623,7933172905847515568,0⟩,⟨111828,1243,3898784,8166786767081460368,0⟩,⟨111998,1192,4092927,8400787364582345037,0⟩,⟨113315,1192,4289849,8643856876033643953,0⟩,⟨113708,1155,4489286,8885634816127623008,0⟩,⟨114402,1131,4694737,9136654778675238736,0⟩]) (by decide +kernel)
private theorem cov_ord9_24_0_0_8_part0 : Coverage 24 9 114715 50480 50480 50480 9 9 332041 1131 8944892618236667799915 4694738 5646668 0 9 :=
  agree (xs:=[⟨115698,1131,4898956,9389823456467722954,0⟩,⟨116359,1131,5002990,9520406642438179273,0⟩,⟨117019,1131,5107023,9652081642248093823,0⟩,⟨117705,1131,5215000,9789654663664632300,0⟩,⟨118390,1131,5322976,9927739339571063527,0⟩,⟨119068,1131,5429775,10065102722463412789,0⟩,⟨119746,1131,5536574,10203457952475084820,0⟩,⟨120418,1131,5642501,10342028733716724616,0⟩,⟨120445,1131,5646667,10347609817540906641,0⟩]) (by decide +kernel)
private theorem cov_ord9_24_0_0_8_part1 : Coverage 24 9 114715 50480 50480 50480 9 9 332041 1131 8944892618236667799915 5646668 5885023 0 9 :=
  agree (xs:=[⟨120794,1131,5701713,10419843502895391713,0⟩,⟨121144,1131,5756759,10492456372479147810,0⟩,⟨121347,1131,5788825,10534650170686257757,0⟩,⟨121551,1131,5820891,10577109329164196041,0⟩,⟨121733,1131,5849653,10615037939378319363,0⟩,⟨121754,1131,5852957,10619417241659957885,0⟩,⟨121856,1131,5868990,10640696718808809856,0⟩,⟨121950,1131,5883837,10660319791213079299,0⟩,⟨121958,1131,5885022,10661990395723322525,0⟩]) (by decide +kernel)
private theorem cov_ord9_24_0_0_8 : Coverage 24 9 114715 50480 50480 50480 9 9 332041 1131 8944892618236667799915 4694738 5885023 0 9 :=
  (cov_ord9_24_0_0_8_part0.join cov_ord9_24_0_0_8_part1)
theorem plan_ord9_24 : PlanB 24 9 := ⟨114715,50480,332041,1131,8944892618236667799915,card_ord9_24,(cov_ord9_24_0_0_0.join cov_ord9_24_0_0_8)⟩
end Aster71.Bevel
end
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
end
