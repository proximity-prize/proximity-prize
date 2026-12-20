import ProximityPrize.SubmissionLower.AnchorRankGroup10
import ProximityPrize.SubmissionLower.AnchorRankGroup17
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup4
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup46
import ProximityPrize.SubmissionLower.AnchorRankGroup48
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_81_37 : tailBase 81 37 = (69255, 3925590, 3221868, 241098600) := by decide +kernel
private theorem plateStats_81_37 : tailPlate 81 37 = (1710, 91751) := by decide +kernel
theorem scalarA_213_81_37 : statsWU 213 81 37 = (296685, 37357800, 15424751, 5490865290) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_214_81_37 : statsWU 214 81 37 = (298395, 37723740, 15516502, 5569176450) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_218_81_37 : statsWU 218 81 37 = (305235, 39204600, 15883506, 5889791190) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_219_81_37 : statsWU 219 81 37 = (306945, 39579090, 15975257, 5971804500) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_220_81_37 : statsWU 220 81 37 = (308655, 39955290, 16067008, 6054568500) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
theorem scalarA_262_81_37 : statsWU 262 81 37 = (380475, 57299820, 19920550, 10253824050) :=
  statsWU_of_cached (by decide) baseStats_81_37 plateStats_81_37 (by decide +kernel)
private theorem baseStats_81_40 : tailBase 81 40 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_40 : tailPlate 81 40 = (1722, 92701) := by decide +kernel
theorem scalarA_253_81_40 : statsWU 253 81 40 = (367647, 53705162, 19297593, 9294206278) :=
  statsWU_of_cached (by decide) baseStats_81_40 plateStats_81_40 (by decide +kernel)
private theorem baseStats_83_38 : tailBase 83 38 = (74451, 4325633, 3550833, 272284649) := by decide +kernel
private theorem plateStats_83_38 : tailPlate 83 38 = (1794, 98657) := by decide +kernel
theorem scalarA_223_83_38 : statsWU 223 83 38 = (327405, 43027595, 17461470, 6612745295) :=
  statsWU_of_cached (by decide) baseStats_83_38 plateStats_83_38 (by decide +kernel)
private theorem baseStats_84_38 : tailBase 84 38 = (76986, 4526899, 3711734, 288404831) := by decide +kernel
private theorem plateStats_84_38 : tailPlate 84 38 = (1833, 101933) := by decide +kernel
theorem scalarA_267_84_38 : statsWU 267 84 38 = (414258, 63718135, 22467406, 11627995379) :=
  statsWU_of_cached (by decide) baseStats_84_38 plateStats_84_38 (by decide +kernel)
private theorem baseStats_84_41 : tailBase 84 41 = (77616, 4566254, 3763186, 290956666) := by decide +kernel
private theorem plateStats_84_41 : tailPlate 84 41 = (1848, 103159) := by decide +kernel
theorem scalarA_259_84_41 : statsWU 259 84 41 = (402864, 60346286, 21919170, 10696778554) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem scalarA_272_84_41 : statsWU 272 84 41 = (426888, 66736670, 23260237, 12396957034) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem scalarA_273_84_41 : statsWU 273 84 41 = (428736, 67241174, 23363396, 12534686626) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
theorem scalarA_274_84_41 : statsWU 274 84 41 = (430584, 67747526, 23466555, 12673427074) :=
  statsWU_of_cached (by decide) baseStats_84_41 plateStats_84_41 (by decide +kernel)
private theorem baseStats_84_42 : tailBase 84 42 = (77658, 4568879, 3766714, 291126899) := by decide +kernel
private theorem plateStats_84_42 : tailPlate 84 42 = (1849, 103243) := by decide +kernel
theorem scalarA_272_84_42 : statsWU 272 84 42 = (427119, 66772937, 23279641, 12403678133) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
theorem scalarA_273_84_42 : statsWU 273 84 42 = (428968, 67277714, 23382884, 12541482254) :=
  statsWU_of_cached (by decide) baseStats_84_42 plateStats_84_42 (by decide +kernel)
private theorem baseStats_85_42 : tailBase 85 42 = (80410, 4787706, 3946712, 308730884) := by decide +kernel
private theorem plateStats_85_42 : tailPlate 85 42 = (1892, 106898) := by decide +kernel
theorem scalarA_266_85_42 : statsWU 266 85 42 = (424754, 65220078, 23402148, 11865087696) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_273_85_42 : statsWU 273 85 42 = (437998, 68795958, 24150434, 12830628272) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_274_85_42 : statsWU 274 85 42 = (439890, 69314366, 24257332, 12972672064) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_275_85_42 : statsWU 275 85 42 = (441782, 69834666, 24364230, 13115754564) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_276_85_42 : statsWU 276 85 42 = (443674, 70356858, 24471128, 13259879556) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_277_85_42 : statsWU 277 85 42 = (445566, 70880942, 24578026, 13405050824) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_278_85_42 : statsWU 278 85 42 = (447458, 71406918, 24684924, 13551272152) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
theorem scalarA_279_85_42 : statsWU 279 85 42 = (449350, 71934786, 24791822, 13698547324) :=
  statsWU_of_cached (by decide) baseStats_85_42 plateStats_85_42 (by decide +kernel)
def baseRank_86_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1919 3876 5878) (quad 9788 13778 17849 23820)) (n (quad 29905 36109 44198 52436) (quad 60825 71084 81522 92142))) (n (n (quad 104613 117291 130179 144896) (quad 159845 175029 192017 209259)) (n (quad 226758 246033 265581 285405) (quad 306974 328832 350982 374843)))) (n (n (n (quad 399006 423474 449616 476070) (quad 502839 531242 559964 589008)) (n (quad 619643 650602 681888 714722) (quad 747883 781377 816373 851701))) (n (n (quad 887364 924486 961940 999735) (quad 1038940 1078482 1118364 1159613)) (n (quad 1201196 1243125 1286370 1329954) (quad 1373882 1419083 1464620 1510507))))) (n (n (n (n (quad 1557616 1605066 1652864 1701841) (quad 1751156 1800825 1851622 1902762)) (n (quad 1954254 2006831 2059748 2113023) (quad 2167332 2221986 2276996 2332997))) (n (n (quad 2389340 2446045 2503690 2561682) (quad 2620034 2679283 2738876 2798835)) (n (quad 2859640 2920794 2982312 3044633) (quad 3107300 3170337 3234126 3298266)))) (n (n (n (quad 3362774 3427991 3493556 3559495) (quad 3626092 3693042 3760364 3828301)) (n (quad 3896588 3965253 4034482 4104066) (quad 4174026 4244507 4315340 4386555))) (n (n (quad 4458240 4530282 4602704 4675553) (quad 4748756 4822345 4896310 4970634)) (n (quad 5045342 5120383 5195781 5271521) (quad 5347592 5423978 5500705 5577721)))))) (n (n (n (n (n (quad 5655051 5732681 5810599 5888790) (quad 5967281 6046019 6125030 6204301)) (n (quad 6283819 6363571 6443545 6523729) (quad 6604111 6684680 6765425 6846335))) (n (n (quad 6927400 7008610 7089955 7171426) (quad 7253014 7334710 7416506 7498394)) (n (quad 7580366 7662415 7744534 7826716) (quad 7908955 7991245 8073580 8155955)))) (n (n (n (quad 8238365 8320805 8403271 8485759) (quad 8568265 8650786 8733319 8815861)) (n (quad 8898410 8980964 9063521 9146080) (quad 9228640 9311200 9393760 9476320))) (quadraticTree 4 9558880 82560 0))) (quadraticTree 6 10879840 82560 0))) (quadraticTree 8 16163680 82560 0)) (quadraticTree 9 37299040 82560 0))
def tailRank_86_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64724 70470 76586 83084))) (n (n (quad 89980 97286 105019 113190) (quad 121817 130911 140490 150565)) (n (quad 161155 172270 183929 196143) (quad 208930 222301 236275 250862))))) (n (n (n (n (quad 266081 281943 298466 315661) (quad 333547 352134 371441 391479)) (n (quad 412266 433813 456139 479254) (quad 503177 527919 553498 579925))) (n (n (quad 607219 635390 664457 694431) (quad 725330 757165 789955 823710)) (n (quad 858449 894183 930930 968701) (quad 1007515 1047382 1088321 1130343)))) (n (n (n (quad 1173466 1217701 1263067 1309574) (quad 1357241 1406079 1456106 1507333)) (n (quad 1559779 1613454 1668377 1724559) (quad 1782018 1840765 1900819 1962190))) (n (n (quad 2024897 2088951 2154370 2221165) (quad 2289355 2358950 2429969 2502423)) (n (quad 2576330 2651701 2728554 2806900) (quad 2886756 2968134 3051050 3135516)))))) (n (n (n (n (n (quad 3221548 3309158 3398361 3489170) (quad 3581599 3675661 3771370 3868739)) (n (quad 3967781 4068509 4170935 4275071) (quad 4380929 4488520 4597855 4708945))) (n (n (quad 4821800 4936430 5052845 5171054) (quad 5291066 5412890 5536534 5662006)) (n (quad 5789314 5918465 6049466 6182324) (quad 6317045 6453635 6592100 6732445)))) (n (n (n (quad 6874675 7018795 7164809 7312721) (quad 7462535 7614254 7767881 7923419)) (n (quad 8080870 8240236 8401519 8564720) (quad 8729840 8896880 9065840 9236720))) (quadraticTree 4 9409520 174720 1920))) (quadraticTree 6 12435440 205440 1920))) (quadraticTree 8 29454320 328320 1920)) (quadraticTree 9 176173040 819840 1920))
theorem rank_eq_86_39 : buildWUTables 86 39 = (baseRank_86_39, tailRank_86_39) := by
  decide +kernel
private theorem baseStats_86_39 : tailBase 86 39 = (82560, 4971680, 4077300, 324346400) := by decide +kernel
private theorem plateStats_86_39 : tailPlate 86 39 = (1920, 109340) := by decide +kernel
theorem scalarA_235_86_39 : statsWU 235 86 39 = (370560, 51195680, 20478300, 8283274400) :=
  statsWU_of_cached (by decide) baseStats_86_39 plateStats_86_39 (by decide +kernel)
private theorem baseStats_86_42 : tailBase 86 42 = (83205, 5012940, 4131268, 327085950) := by decide +kernel
private theorem plateStats_86_42 : tailPlate 86 42 = (1935, 110596) := by decide +kernel
theorem scalarA_274_86_42 : statsWU 274 86 42 = (448920, 70841640, 25033912, 13264863600) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_275_86_42 : statsWU 275 86 42 = (450855, 71373765, 25144508, 13411197975) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_277_86_42 : statsWU 277 86 42 = (454725, 72443820, 25365700, 13707069150) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_278_86_42 : statsWU 278 86 42 = (456660, 72981750, 25476296, 13856613690) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_279_86_42 : statsWU 279 86 42 = (458595, 73521615, 25586892, 14007236025) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_280_86_42 : statsWU 280 86 42 = (460530, 74063415, 25697488, 14158940025) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_281_86_42 : statsWU 281 86 42 = (462465, 74607150, 25808084, 14311729560) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_282_86_42 : statsWU 282 86 42 = (464400, 75152820, 25918680, 14465608500) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
theorem scalarA_283_86_42 : statsWU 283 86 42 = (466335, 75700425, 26029276, 14620580715) :=
  statsWU_of_cached (by decide) baseStats_86_42 plateStats_86_42 (by decide +kernel)
private theorem baseStats_87_43 : tailBase 87 43 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_43 : tailPlate 87 43 = (1980, 114510) := by decide +kernel
theorem scalarA_269_87_43 : statsWU 269 87 43 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_43 plateStats_87_43 (by decide +kernel)
private theorem baseStats_88_40 : tailBase 88 40 = (88396, 5448408, 4469164, 363781684) := by decide +kernel
private theorem plateStats_88_40 : tailPlate 88 40 = (2009, 117096) := by decide +kernel
theorem scalarA_239_88_40 : statsWU 239 88 40 = (393764, 55376076, 22267756, 9114865144) :=
  statsWU_of_cached (by decide) baseStats_88_40 plateStats_88_40 (by decide +kernel)
private theorem baseStats_88_43 : tailBase 88 43 = (89056, 5491618, 4525708, 366717934) := by decide +kernel
private theorem plateStats_88_43 : tailPlate 88 43 = (2024, 118382) := by decide +kernel
theorem scalarA_284_88_43 : statsWU 284 88 43 = (487784, 79655026, 27846962, 15450598174) :=
  statsWU_of_cached (by decide) baseStats_88_43 plateStats_88_43 (by decide +kernel)
private theorem baseStats_89_42 : tailBase 89 42 = (91848, 5727944, 4712714, 386861024) := by decide +kernel
private theorem plateStats_89_42 : tailPlate 89 42 = (2064, 121948) := by decide +kernel
theorem scalarA_294_89_42 : statsWU 294 89 42 = (517032, 87150680, 29834002, 17482871888) :=
  statsWU_of_cached (by decide) baseStats_89_42 plateStats_89_42 (by decide +kernel)

end Koala7000.Anchor25QCert
