import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_55_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 809 1643 2504) (quad 4168 5881 7644 10202)) (n (quad 12830 15528 19010 22580) (quad 26237 30664 35194 39825))) (n (n (quad 45209 50708 56319 62663) (quad 69131 75719 83017 90445)) (n (quad 97998 106235 114605 123102) (quad 132255 141542 150958 161000)))) (n (n (n (quad 171178 181484 192388 203427) (quad 214596 226332 238205 250207)) (n (quad 262748 275425 288233 301549) (quad 315003 328587 342651 356852))) (n (n (quad 371185 385967 400888 415940) (quad 431413 447024 462768 478902)) (n (quad 495176 511582 528350 545257) (quad 562298 579670 597183 614829))))) (n (n (n (n (quad 632778 650867 669091 687587) (quad 706225 724997 744013 763170)) (n (quad 782463 801969 821618 841402) (quad 861371 881482 901730 922132))) (n (n (quad 942678 963360 984168 1005120) (quad 1026180 1047366 1068669 1090080)) (n (quad 1111591 1133194 1154881 1176645) (quad 1198479 1220376 1242330 1264335)))) (n (n (n (quad 1286385 1308475 1330600 1352755) (quad 1374936 1397139 1419360 1441596)) (n (quad 1463844 1486101 1508365 1530634) (quad 1552906 1575180 1597455 1619730))) (quadraticTree 4 1642005 22275 0)))) (quadraticTree 7 1998405 22275 0)) (quadraticTree 8 4849605 22275 0)) (quadraticTree 9 10552005 22275 0))
def tailRank_55_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17375)))) (n (n (n (quad 19539 21895 24451 27218) (quad 30204 33420 36874 40577)) (n (quad 44537 48765 53269 58060) (quad 63146 68538 74244 80275))) (n (n (quad 86639 93347 100407 107830) (quad 115624 123800 132366 141333)) (n (quad 150709 160505 170729 181392) (quad 192502 204070 216104 228615))))) (n (n (n (n (quad 241611 255103 269099 283610) (quad 298644 314212 330322 346985)) (n (quad 364209 382005 400381 419348) (quad 438914 459090 479884 501307))) (n (n (quad 523367 546075 569439 593469) (quad 618174 643563 669645 696429)) (n (quad 723923 752135 781073 810744) (quad 841155 872313 904224 936894)))) (n (n (n (quad 970329 1004534 1039514 1075274) (quad 1111818 1149150 1187274 1226193)) (n (quad 1265910 1306428 1347749 1389875) (quad 1432808 1476549 1521099 1566459))) (quadraticTree 4 1612629 46980 810)))) (quadraticTree 7 2461509 59940 810)) (quadraticTree 8 16717509 163620 810)) (quadraticTree 9 85042629 370980 810))
theorem rank_eq_55_26 : buildWUTables 55 26 = (baseRank_55_26, tailRank_55_26) := by
  decide +kernel
private theorem baseStats_55_26 : tailBase 55 26 = (22275, 852795, 702225, 35425755) := by decide +kernel
private theorem plateStats_55_26 : tailPlate 55 26 = (810, 29529) := by decide +kernel
theorem groupStats_179_55_26 : statsWU 179 55 26 = (123525, 12699045, 4393350, 1553264505) :=
  statsWU_of_cached (by decide) baseStats_55_26 plateStats_55_26 (by decide +kernel)
theorem groupStats_183_55_26 : statsWU 183 55 26 = (126765, 13287105, 4511466, 1660001445) :=
  statsWU_of_cached (by decide) baseStats_55_26 plateStats_55_26 (by decide +kernel)
theorem groupStats_184_55_26 : statsWU 184 55 26 = (127575, 13436145, 4540995, 1687424805) :=
  statsWU_of_cached (by decide) baseStats_55_26 plateStats_55_26 (by decide +kernel)

def baseRank_56_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 840 1707 2600) (quad 4329 6109 7938 10596)) (n (quad 13326 16125 19743 23451) (quad 27245 31845 36550 41355))) (n (n (quad 46950 52662 58485 65079) (quad 71799 78638 86226 93946)) (n (quad 101790 110358 119061 127890) (quad 137415 147075 156861 167314)))) (n (n (n (quad 177902 188616 199968 211455) (quad 223068 235290 247647 260130)) (n (quad 273193 286391 299715 313590) (quad 327600 341736 356394 371187))) (n (n (quad 386106 401518 417065 432738) (quad 448875 465147 481545 498378)) (n (quad 515346 532440 549940 567575) (quad 585336 603474 621747 640146))))) (n (n (n (n (quad 658893 677775 696783 716110) (quad 735572 755160 775038 795051)) (n (quad 815190 835590 856125 876786) (quad 897679 918707 939861 961218))) (n (n (quad 982710 1004328 1026120 1048047) (quad 1070100 1092298 1114631 1137090)) (n (quad 1159666 1182350 1205134 1228010) (quad 1250970 1274007 1297114 1320284)))) (n (n (n (quad 1343511 1366789 1390112 1413475) (quad 1436873 1460301 1483755 1507231)) (n (quad 1530725 1554234 1577755 1601285) (quad 1624822 1648364 1671909 1695456))) (quadraticTree 4 1719004 23548 0)))) (quadraticTree 7 2095772 23548 0)) (quadraticTree 8 5109916 23548 0)) (quadraticTree 9 11138204 23548 0))
def tailRank_56_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15399 17387)))) (n (n (n (quad 19559 21924 24492 27273) (quad 30276 33511 36988 40716)) (n (quad 44705 48965 53505 58335) (quad 63465 68904 74662 80749))) (n (n (quad 87174 93947 101078 108576) (quad 116451 124713 133371 142435)) (n (quad 151915 161820 172160 182945) (quad 194184 205887 218064 230724))))) (n (n (n (n (quad 243877 257533 271701 286391) (quad 301613 317376 333690 350565)) (n (quad 368010 386035 404650 423864) (quad 443687 464129 485199 506907))) (n (n (quad 529263 552276 575956 600313) (quad 625356 651095 677540 704700)) (n (quad 732584 761201 790559 820666) (quad 851530 883158 915557 948734)))) (n (n (n (quad 982695 1017446 1052993 1089341) (quad 1126495 1164460 1203240 1242839)) (n (quad 1283261 1324509 1366586 1409495) (quad 1453238 1497817 1543234 1589490))) (quadraticTree 4 1636586 47937 841)))) (quadraticTree 7 2504498 61393 841)) (quadraticTree 8 17198450 169041 841)) (quadraticTree 9 87923186 384337 841))
theorem rank_eq_56_29 : buildWUTables 56 29 = (baseRank_56_29, tailRank_56_29) := by
  decide +kernel
private theorem baseStats_56_29 : tailBase 56 29 = (23548, 918372, 757596, 38854200) := by decide +kernel
private theorem plateStats_56_29 : tailPlate 56 29 = (841, 31262) := by decide +kernel
theorem groupStats_179_56_29 : statsWU 179 56 29 = (127832, 13171742, 4634084, 1612239050) :=
  statsWU_of_cached (by decide) baseStats_56_29 plateStats_56_29 (by decide +kernel)

def baseRank_74_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1434 2901 4406) (quad 7336 10334 13401 17885)) (n (quad 22466 27147 33232 39442) (quad 45779 53505 61381 69408))) (n (n (quad 78806 88376 98118 109210) (quad 120493 131966 144765 157771)) (n (quad 170982 185492 200222 215169) (quad 231385 247831 264503 282411)))) (n (n (n (quad 300556 318933 338510 358328) (quad 378382 399598 421059 442758)) (n (quad 465582 488652 511964 536360) (quad 561006 585893 611827 638009))) (n (n (quad 664436 691867 719550 747476) (quad 776369 805512 834902 865216)) (n (quad 895784 926597 958297 990249) (quad 1022450 1055495 1088796 1122344))))) (n (n (n (n (quad 1156699 1191308 1226168 1261792) (quad 1297674 1333805 1370663 1407777)) (n (quad 1445144 1483195 1521506 1560068) (quad 1599277 1638744 1678466 1718792))) (n (n (quad 1759380 1800221 1841629 1883297) (quad 1925222 1967671 2010384 2053352)) (n (quad 2096807 2140524 2184500 2228920) (quad 2273606 2318549 2363899 2409513)))) (n (n (n (quad 2455388 2501627 2548134 2594900) (quad 2641993 2689352 2736974 2784880)) (n (quad 2833056 2881493 2930177 2979130) (quad 3028307 3077730 3127386 3177265))) (n (n (quad 3227354 3277676 3328185 3378904) (quad 3429821 3480925 3532205 3583650)) (n (quad 3635250 3686995 3738875 3790881) (quad 3843004 3895235 3947566 3999989)))))) (n (n (n (n (n (quad 4052496 4105080 4157734 4210451) (quad 4263225 4316050 4368920 4421830)) (n (quad 4474775 4527750 4580751 4633774) (quad 4686815 4739871 4792939 4846016))) (n (n (quad 4899100 4952189 5005281 5058375) (quad 5111470 5164565 5217660 5270755)) (n (quad 5323850 5376945 5430040 5483135) (quad 5536230 5589325 5642420 5695515)))) (quadraticTree 5 5748610 53095 0)) (quadraticTree 6 7447650 53095 0))) (quadraticTree 8 10845730 53095 0)) (quadraticTree 9 24438050 53095 0))
def tailRank_74_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41025)) (n (quad 45120 49510 54205 59220) (quad 64565 70255 76300 82716))) (n (n (quad 89512 96704 104302 112321) (quad 120771 129668 139021 148846)) (n (quad 159153 169957 181268 193102) (quad 205468 218382 231854 245899))))) (n (n (n (n (quad 260527 275754 291589 308048) (quad 325141 342883 361284 380360)) (n (quad 400120 420580 441750 463645) (quad 486275 509656 533797 558714))) (n (n (quad 584417 610921 638236 666378) (quad 695356 725186 755878 787447)) (n (quad 819903 853262 887533 922732) (quad 958869 995959 1034012 1073044)))) (n (n (n (quad 1113064 1154088 1196126 1239193) (quad 1283299 1328460 1374685 1421990)) (n (quad 1470385 1519885 1570500 1622245) (quad 1675130 1729169 1784373 1840755))) (n (n (quad 1898326 1957099 2017085 2078296) (quad 2140744 2204440 2269395 2335620)) (n (quad 2403125 2471920 2542015 2613419) (quad 2686141 2760190 2835574 2912301)))))) (n (n (n (n (n (quad 2990379 3069815 3150616 3232789) (quad 3316340 3401275 3487600 3575320)) (n (quad 3664440 3754965 3846899 3940246) (quad 4035010 4131194 4228801 4327834))) (n (n (quad 4428295 4530186 4633509 4738265) (quad 4844455 4952080 5061140 5171635)) (n (quad 5283565 5396930 5511730 5627965) (quad 5745635 5864740 5985280 6107255)))) (quadraticTree 5 6230665 124845 1435)) (quadraticTree 6 10937465 170765 1435))) (quadraticTree 8 24759385 262605 1435)) (quadraticTree 9 138824665 629965 1435))
theorem rank_eq_74_34 : buildWUTables 74 34 = (baseRank_74_34, tailRank_74_34) := by
  decide +kernel
private theorem baseStats_74_34 : tailBase 74 34 = (53095, 2746590, 2255680, 153989850) := by decide +kernel
private theorem plateStats_74_34 : tailPlate 74 34 = (1435, 70350) := by decide +kernel
theorem groupStats_186_74_34 : statsWU 186 74 34 = (215250, 23826740, 10205230, 3066942270) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_187_74_34 : statsWU 187 74 34 = (216685, 24095085, 10275580, 3117122785) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_188_74_34 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_189_74_34 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_190_74_34 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_191_74_34 : statsWU 191 74 34 = (222425, 25182815, 10556980, 3323254795) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_192_74_34 : statsWU 192 74 34 = (223860, 25458335, 10627330, 3376154635) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_193_74_34 : statsWU 193 74 34 = (225295, 25735290, 10697680, 3429606950) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_194_74_34 : statsWU 194 74 34 = (226730, 26013680, 10768030, 3483614610) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_195_74_34 : statsWU 195 74 34 = (228165, 26293505, 10838380, 3538180485) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_196_74_34 : statsWU 196 74 34 = (229600, 26574765, 10908730, 3593307445) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_197_74_34 : statsWU 197 74 34 = (231035, 26857460, 10979080, 3648998360) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_198_74_34 : statsWU 198 74 34 = (232470, 27141590, 11049430, 3705256100) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_199_74_34 : statsWU 199 74 34 = (233905, 27427155, 11119780, 3762083535) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_200_74_34 : statsWU 200 74 34 = (235340, 27714155, 11190130, 3819483535) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_201_74_34 : statsWU 201 74 34 = (236775, 28002590, 11260480, 3877458970) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_202_74_34 : statsWU 202 74 34 = (238210, 28292460, 11330830, 3936012710) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_203_74_34 : statsWU 203 74 34 = (239645, 28583765, 11401180, 3995147625) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_204_74_34 : statsWU 204 74 34 = (241080, 28876505, 11471530, 4054866585) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_205_74_34 : statsWU 205 74 34 = (242515, 29170680, 11541880, 4115172460) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_231_74_34 : statsWU 231 74 34 = (279825, 37322915, 13370980, 5898534495) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_232_74_34 : statsWU 232 74 34 = (281260, 37655835, 13441330, 5975771935) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_233_74_34 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_237_74_34 : statsWU 237 74 34 = (288435, 39341960, 13793080, 6372025660) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_239_74_34 : statsWU 239 74 34 = (291305, 40026455, 13933780, 6535278435) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_240_74_34 : statsWU 240 74 34 = (292740, 40370855, 14004130, 6617934435) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_241_74_34 : statsWU 241 74 34 = (294175, 40716690, 14074480, 6701280670) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_242_74_34 : statsWU 242 74 34 = (295610, 41063960, 14144830, 6785320010) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_243_74_34 : statsWU 243 74 34 = (297045, 41412665, 14215180, 6870055325) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_244_74_34 : statsWU 244 74 34 = (298480, 41762805, 14285530, 6955489485) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_245_74_34 : statsWU 245 74 34 = (299915, 42114380, 14355880, 7041625360) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_246_74_34 : statsWU 246 74 34 = (301350, 42467390, 14426230, 7128465820) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_247_74_34 : statsWU 247 74 34 = (302785, 42821835, 14496580, 7216013735) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_248_74_34 : statsWU 248 74 34 = (304220, 43177715, 14566930, 7304271975) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_249_74_34 : statsWU 249 74 34 = (305655, 43535030, 14637280, 7393243410) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_250_74_34 : statsWU 250 74 34 = (307090, 43893780, 14707630, 7482930910) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_251_74_34 : statsWU 251 74 34 = (308525, 44253965, 14777980, 7573337345) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_255_74_34 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_264_74_34 : statsWU 264 74 34 = (327180, 49066955, 15692530, 8815349935) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_265_74_34 : statsWU 265 74 34 = (328615, 49447230, 15762880, 8916122810) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_266_74_34 : statsWU 266 74 34 = (330050, 49828940, 15833230, 9017657670) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_267_74_34 : statsWU 267 74 34 = (331485, 50212085, 15903580, 9119957385) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_268_74_34 : statsWU 268 74 34 = (332920, 50596665, 15973930, 9223024825) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_269_74_34 : statsWU 269 74 34 = (334355, 50982680, 16044280, 9326862860) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_270_74_34 : statsWU 270 74 34 = (335790, 51370130, 16114630, 9431474360) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_271_74_34 : statsWU 271 74 34 = (337225, 51759015, 16184980, 9536862195) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)

def baseRank_75_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1481 2998 4551) (quad 7581 10680 13848 18486)) (n (quad 23223 28059 34355 40777) (quad 47325 55320 63465 71760))) (n (n (quad 81486 91383 101451 112931) (quad 124600 136458 149706 163158)) (n (quad 176814 191835 207072 222525) (quad 239315 256330 273570 292116)))) (n (n (n (quad 310893 329901 350181 370695) (quad 391443 413426 435643 458095)) (n (quad 481743 505625 529742 555017) (quad 580525 606269 633132 660228))) (n (n (quad 687560 715973 744618 773500) (quad 803424 833580 863973 895370)) (n (quad 926998 958864 991695 1024757) (quad 1058057 1092284 1126741 1161437))))) (n (n (n (n (quad 1197021 1232835 1268888 1305791) (quad 1342923 1380295 1418478 1456890)) (n (quad 1495542 1534967 1574620 1614514) (quad 1655142 1695998 1737095 1778888))) (n (n (quad 1820908 1863170 1906089 1949235) (quad 1992623 2036630 2080863 2125339)) (n (quad 2170395 2215677 2261202 2307269) (quad 2353561 2400097 2447136 2494400)))) (n (n (n (quad 2541908 2589881 2638078 2686520) (quad 2735388 2784480 2833817 2883542)) (n (quad 2933490 2983684 3034227 3084993) (quad 3136005 3187328 3238873 3290665))) (n (n (quad 3342729 3395015 3447548 3500315) (quad 3553304 3606503 3659900 3713484)) (n (quad 3767244 3821169 3875249 3929474) (quad 3983834 4038320 4092923 4147634)))))) (n (n (n (n (n (quad 4202445 4257348 4312335 4367399) (quad 4422533 4477730 4532984 4588289)) (n (quad 4643639 4699029 4754454 4809909) (quad 4865390 4920893 4976414 5031950))) (n (n (quad 5087498 5143055 5198619 5254188) (quad 5309760 5365334 5420909 5476484)) (n (quad 5532059 5587634 5643209 5698784) (quad 5754359 5809934 5865509 5921084)))) (quadraticTree 5 5976659 55575 0)) (quadraticTree 6 7755059 55575 0))) (quadraticTree 8 11311859 55575 0)) (quadraticTree 9 25539059 55575 0))
def tailRank_75_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54268 59308) (quad 64685 70411 76500 82964))) (n (n (quad 89816 97069 104736 112829) (quad 121362 130347 139797 149725)) (n (quad 160144 171066 182505 194473) (quad 206983 220048 233681 247894))))) (n (n (n (n (quad 262701 278114 294146 310810) (quad 328119 346085 364722 384042)) (n (quad 404058 424783 446230 468411) (quad 491340 515029 539491 564739))) (n (n (quad 590786 617644 645327 673847) (quad 703217 733450 764559 796556)) (n (quad 829455 863268 898008 933688) (quad 970321 1007919 1046496 1086064)))) (n (n (n (quad 1126636 1168225 1210844 1254505) (quad 1299222 1345007 1391873 1439833)) (n (quad 1488900 1539086 1590405 1642869) (quad 1696491 1751284 1807261 1864434))) (n (n (quad 1922817 1982422 2043262 2105350) (quad 2168698 2233318 2299222 2366421)) (n (quad 2434926 2504748 2575897 2648383) (quad 2722216 2797405 2873959 2951887)))))) (n (n (n (n (n (quad 3031197 3111897 3193995 3277498) (quad 3362413 3448747 3536506 3625696)) (n (quad 3716323 3808392 3901908 3996876) (quad 4093300 4191184 4290532 4391347))) (n (n (quad 4493632 4597390 4702623 4809333) (quad 4917522 5027191 5138341 5250973)) (n (quad 5365087 5480683 5597761 5716321) (quad 5836363 5957887 6080893 6205381)))) (quadraticTree 5 6331351 127452 1482)) (quadraticTree 6 11144887 174876 1482))) (quadraticTree 8 25324663 269724 1482)) (quadraticTree 9 142746487 649116 1482))
theorem rank_eq_75_37 : buildWUTables 75 37 = (baseRank_75_37, tailRank_75_37) := by
  decide +kernel
private theorem baseStats_75_37 : tailBase 75 37 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_37 : tailPlate 75 37 = (1482, 73853) := by decide +kernel
theorem groupStats_183_75_37 : statsWU 183 75 37 = (217113, 23753743, 10453534, 3013775687) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_184_75_37 : statsWU 184 75 37 = (218595, 24026431, 10527387, 3063950279) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_206_75_37 : statsWU 206 75 37 = (251199, 30400513, 12152153, 4311395621) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_207_75_37 : statsWU 207 75 37 = (252681, 30707287, 12226006, 4374897839) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_208_75_37 : statsWU 208 75 37 = (254163, 31015543, 12299859, 4439015087) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_209_75_37 : statsWU 209 75 37 = (255645, 31325281, 12373712, 4503750329) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_245_75_37 : statsWU 245 75 37 = (308997, 43462861, 15032420, 7270807349) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_248_75_37 : statsWU 248 75 37 = (313443, 44561023, 15253979, 7542056327) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_257_75_37 : statsWU 257 75 37 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_258_75_37 : statsWU 258 75 37 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_259_75_37 : statsWU 259 75 37 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_260_75_37 : statsWU 260 75 37 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_261_75_37 : statsWU 261 75 37 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_262_75_37 : statsWU 262 75 37 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_263_75_37 : statsWU 263 75 37 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_264_75_37 : statsWU 264 75 37 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_265_75_37 : statsWU 265 75 37 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_266_75_37 : statsWU 266 75 37 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_267_75_37 : statsWU 267 75 37 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_268_75_37 : statsWU 268 75 37 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_269_75_37 : statsWU 269 75 37 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_270_75_37 : statsWU 270 75 37 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_271_75_37 : statsWU 271 75 37 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_272_75_37 : statsWU 272 75 37 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_273_75_37 : statsWU 273 75 37 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_274_75_37 : statsWU 274 75 37 = (351975, 54637141, 17174157, 10179128609) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)

def baseRank_76_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1520 3077 4670) (quad 7779 10959 14208 18966)) (n (quad 23826 28785 35243 41831) (quad 48545 56745 65100 73605))) (n (n (quad 83580 93732 104055 115829) (quad 127799 139958 153546 167346)) (n (quad 181350 196758 212391 228240) (quad 245465 262925 280610 299640)))) (n (n (n (quad 318912 338415 359229 380289) (quad 401583 424151 446966 470015)) (n (quad 494299 518830 543595 569556) (quad 595764 622206 649805 677651))) (n (n (quad 705731 734929 764374 794053) (quad 824811 855816 887055 919334)) (n (quad 951860 984620 1018381 1052389) (quad 1086631 1121835 1157286 1192971))))) (n (n (n (n (quad 1229579 1266434 1303523 1341496) (quad 1379716 1418170 1457469 1497015)) (n (quad 1536795 1577381 1618214 1659281) (quad 1701115 1743196 1785511 1828554))) (n (n (quad 1871844 1915368 1959581 2004041) (quad 2048735 2094079 2139670 2185495)) (n (quad 2231931 2278614 2325531 2373020) (quad 2420756 2468726 2517229 2565979)))) (n (n (n (quad 2614963 2664441 2714166 2764125) (quad 2814539 2865200 2916095 2967406)) (n (quad 3018964 3070756 3122925 3175341) (quad 3227991 3280979 3334214 3387683))) (n (n (quad 3441451 3495466 3549715 3604224) (quad 3658980 3713970 3769182 3824604)) (n (quad 3880224 3936031 3992014 4048162) (quad 4104465 4160913 4217496 4274205)))))) (n (n (n (n (n (quad 4331031 4387965 4444999 4502125) (quad 4559335 4616622 4673979 4731399)) (n (quad 4788876 4846404 4903977 4961590) (quad 5019238 5076916 5134620 5192346))) (n (n (quad 5250090 5307849 5365620 5423400) (quad 5481187 5538979 5596774 5654571)) (n (quad 5712369 5770167 5827965 5885763) (quad 5943561 6001359 6059157 6116955)))) (quadraticTree 5 6174753 57798 0)) (quadraticTree 6 8024289 57798 0))) (quadraticTree 8 11723361 57798 0)) (quadraticTree 9 26519649 57798 0))
def tailRank_76_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49556 54275 59319) (quad 64701 70434 76531 83005))) (n (n (quad 89869 97136 104819 112931) (quad 121485 130494 139971 149929)) (n (quad 160381 171340 182819 194831) (quad 207389 220506 234195 248469))))) (n (n (n (n (quad 263341 278824 294931 311675) (quad 329069 347126 365859 385281)) (n (quad 405405 426244 447811 470119) (quad 493181 517010 541619 567021))) (n (n (quad 593229 620256 648115 676819) (quad 706381 736814 768131 800345)) (n (quad 833469 867516 902499 938431) (quad 975325 1013194 1052051 1091909)))) (n (n (n (quad 1132781 1174680 1217619 1261611) (quad 1306669 1352806 1400035 1448369)) (n (quad 1497821 1548404 1600131 1653015) (quad 1707069 1762306 1818739 1876381))) (n (n (quad 1935245 1995344 2056691 2119299) (quad 2183181 2248350 2314818 2382597)) (n (quad 2451699 2522135 2593916 2667053) (quad 2741556 2817435 2894700 2973360)))))) (n (n (n (n (n (quad 3053424 3134901 3217799 3302126) (quad 3387890 3475098 3563757 3653874)) (n (quad 3745455 3838506 3933033 4029041) (quad 4126535 4225520 4326000 4427979))) (n (n (quad 4531461 4636449 4742946 4850955) (quad 4960478 5071517 5184074 5298150)) (n (quad 5413746 5530863 5649501 5769660) (quad 5891340 6014541 6139263 6265506)))) (quadraticTree 5 6393270 129285 1521)) (quadraticTree 6 11284806 177957 1521))) (quadraticTree 8 25740390 275301 1521)) (quadraticTree 9 145862886 664677 1521))
theorem rank_eq_76_40 : buildWUTables 76 40 = (baseRank_76_40, tailRank_76_40) := by
  decide +kernel
private theorem baseStats_76_40 : tailBase 76 40 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_40 : tailPlate 76 40 = (1521, 76817) := by decide +kernel
theorem groupStats_251_76_40 : statsWU 251 76 40 = (325494, 46841223, 16053518, 8024113071) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_252_76_40 : statsWU 252 76 40 = (327015, 47224515, 16130335, 8120702655) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_253_76_40 : statsWU 253 76 40 = (328536, 47609328, 16207152, 8218060344) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_254_76_40 : statsWU 254 76 40 = (330057, 47995662, 16283969, 8316189180) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_255_76_40 : statsWU 255 76 40 = (331578, 48383517, 16360786, 8415092205) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_256_76_40 : statsWU 256 76 40 = (333099, 48772893, 16437603, 8514772461) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_257_76_40 : statsWU 257 76 40 = (334620, 49163790, 16514420, 8615232990) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_258_76_40 : statsWU 258 76 40 = (336141, 49556208, 16591237, 8716476834) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_259_76_40 : statsWU 259 76 40 = (337662, 49950147, 16668054, 8818507035) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_260_76_40 : statsWU 260 76 40 = (339183, 50345607, 16744871, 8921326635) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_261_76_40 : statsWU 261 76 40 = (340704, 50742588, 16821688, 9024938676) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_266_76_40 : statsWU 266 76 40 = (348309, 52750308, 17205773, 9554991966) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_267_76_40 : statsWU 267 76 40 = (349830, 53156415, 17282590, 9663422535) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_268_76_40 : statsWU 268 76 40 = (351351, 53564043, 17359407, 9772666839) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_269_76_40 : statsWU 269 76 40 = (352872, 53973192, 17436224, 9882727920) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_270_76_40 : statsWU 270 76 40 = (354393, 54383862, 17513041, 9993608820) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_271_76_40 : statsWU 271 76 40 = (355914, 54796053, 17589858, 10105312581) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_272_76_40 : statsWU 272 76 40 = (357435, 55209765, 17666675, 10217842245) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_273_76_40 : statsWU 273 76 40 = (358956, 55624998, 17743492, 10331200854) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_274_76_40 : statsWU 274 76 40 = (360477, 56041752, 17820309, 10445391450) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_275_76_40 : statsWU 275 76 40 = (361998, 56460027, 17897126, 10560417075) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)

def baseRank_93_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2235 4511 6836) (quad 11384 16019 20742 27680)) (n (quad 34742 41934 51325 60879) (quad 70598 82501 94600 106899))) (n (n (quad 121362 136053 150975 168039) (quad 185360 202940 222637 242617)) (n (quad 262881 285234 307893 330858) (quad 355881 381230 406904 434602)))) (n (n (n (quad 462643 491025 521394 552120) (quad 583200 616227 649622 683381)) (n (quad 719044 755083 791493 829761) (quad 868411 907437 948275 989499))) (n (n (quad 1031105 1074474 1118235 1162380) (quad 1208242 1254497 1301142 1349452)) (n (quad 1398161 1447259 1497976 1549090) (quad 1600599 1653672 1707148 1761016))))) (n (n (n (n (quad 1816402 1872188 1928372 1986019) (quad 2044072 2102520 2162385 2222653)) (n (quad 2283322 2345353 2407793 2470631) (quad 2534785 2599345 2664309 2730534))) (n (n (quad 2797171 2864209 2932462 3001124) (quad 3070193 3140422 3211066 3282114)) (n (quad 3354276 3426850 3499834 3573877) (quad 3648338 3723206 3799087 3875383)))) (n (n (n (quad 3952092 4029759 4107847 4186345) (quad 4265755 4345583 4425827 4506928)) (n (quad 4588453 4670391 4753140 4836310) (quad 4919899 5004244 5089016 5174204))) (n (n (quad 5260102 5346424 5433168 5520567) (quad 5608396 5696644 5785501 5874785)) (n (quad 5964494 6054757 6145453 6236571) (quad 6328197 6420253 6512737 6605674)))))) (n (n (n (n (n (quad 6699047 6792845 6887050 6981689) (quad 7076707 7172130 7267942 7364131)) (n (quad 7460680 7557617 7654886 7752514) (quad 7850486 7948789 8047407 8146369))) (n (n (quad 8245618 8345182 8445047 8545199) (quad 8645624 8746309 8847241 8948407)) (n (quad 9049795 9151393 9253189 9355172) (quad 9457331 9559655 9662134 9764758)))) (n (n (n (quad 9867517 9970402 10073404 10176514) (quad 10279724 10383026 10486412 10589875)) (n (quad 10693408 10797004 10900657 11004361) (quad 11108110 11211899 11315723 11419577))) (n (n (quad 11523457 11627359 11731279 11835214) (quad 11939161 12043117 12147080 12251048)) (n (quad 12355019 12458992 12562966 12666940) (quad 12770914 12874888 12978862 13082836))))) (quadraticTree 6 13186810 103974 0))) (quadraticTree 8 19841146 103974 0)) (quadraticTree 9 46458490 103974 0))
def tailRank_93_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113406) (quad 122090 131254 140910 151077)) (n (quad 161767 172999 184785 197145) (quad 210090 223641 237809 252614))))) (n (n (n (n (quad 268068 284191 300994 318498) (quad 336714 355662 375354 395810)) (n (quad 417041 439068 461902 485563) (quad 510063 535422 561651 588771))) (n (n (quad 616793 645737 675615 706447) (quad 738244 771027 804807 839604)) (n (quad 875430 912305 950240 989256) (quad 1029364 1070584 1112928 1156416)))) (n (n (n (quad 1201059 1246878 1293884 1342097) (quad 1391529 1442200 1494121 1547313)) (n (quad 1601787 1657563 1714653 1773077) (quad 1832846 1893981 1956493 2020402))) (n (n (quad 2085720 2152467 2220654 2290302) (quad 2361422 2434034 2508150 2583790)) (n (quad 2660965 2739696 2819994 2901879) (quad 2985363 3070466 3157199 3245583)))))) (n (n (n (n (n (quad 3335629 3427357 3520779 3615914) (quad 3712774 3811378 3911738 4013872)) (n (quad 4117793 4223518 4331060 4440436) (quad 4551659 4664745 4779708 4896563))) (n (n (quad 5015324 5136006 5258623 5383189) (quad 5509718 5638223 5768717 5901213)) (n (quad 6035723 6172259 6310833 6451456) (quad 6594139 6738893 6885728 7034654)))) (n (n (n (quad 7185681 7338818 7494074 7651458) (quad 7810978 7972642 8136458 8302433)) (n (quad 8470574 8640888 8813381 8988059) (quad 9164928 9343993 9525259 9708731))) (n (n (quad 9894413 10082309 10272423 10464758) (quad 10659317 10856103 11055118 11256364)) (n (quad 11459843 11665556 11873504 12083688) (quad 12296108 12510764 12727656 12946784))))) (quadraticTree 6 13168148 223600 2236))) (quadraticTree 8 31986324 366704 2236)) (quadraticTree 9 198845588 939120 2236))
theorem rank_eq_93_42 : buildWUTables 93 42 = (baseRank_93_42, tailRank_93_42) := by
  decide +kernel
private theorem baseStats_93_42 : tailBase 93 42 = (103974, 6776198, 5554396, 478331828) := by decide +kernel
private theorem plateStats_93_42 : tailPlate 93 42 = (2236, 137686) := by decide +kernel
theorem groupStats_326_93_42 : statsWU 326 93 42 = (627198, 116391626, 37772920, 25830191504) :=
  statsWU_of_cached (by decide) baseStats_93_42 plateStats_93_42 (by decide +kernel)
theorem groupStats_328_93_42 : statsWU 328 93 42 = (631670, 117856206, 38048292, 26309842572) :=
  statsWU_of_cached (by decide) baseStats_93_42 plateStats_93_42 (by decide +kernel)

def baseRank_94_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2299 4642 7032) (quad 11714 16484 21343 28486)) (n (quad 35757 43157 52830 62668) (quad 72672 84935 97397 110059))) (n (n (quad 124963 140097 155462 173049) (quad 190894 208998 229301 249887)) (n (quad 270757 293800 317148 340802) (quad 366600 392722 419169 447728)))) (n (n (n (quad 476627 505867 537184 568854) (quad 600878 634941 669367 704157)) (n (quad 740945 778103 815632 855115) (quad 894972 935204 977343 1019858))) (n (n (quad 1062750 1107502 1152630 1198138) (quad 1245456 1293152 1341227 1391065)) (n (quad 1441279 1491875 1544183 1596869) (quad 1649936 1704668 1759776 1815268))))) (n (n (n (n (quad 1872374 1929858 1987725 2047159) (quad 2106969 2167165 2228877 2290967)) (n (quad 2353442 2417386 2481706 2546414) (quad 2612540 2679044 2745935 2814197))) (n (n (quad 2882835 2951863 3022211 3092937) (quad 3164052 3236440 3309204 3382360)) (n (quad 3456738 3531494 3606641 3682963) (quad 3759661 3836753 3914969 3993563)))) (n (n (n (quad 4072550 4152614 4233054 4313890) (quad 4395752 4477992 4560627 4644241)) (n (quad 4728231 4812619 4897935 4983629) (quad 5069720 5156692 5244040 5331788))) (n (n (quad 5420366 5509322 5598677 5688815) (quad 5779329 5870245 5961893 6053919)) (n (quad 6146346 6239458 6332946 6426838) (quad 6521364 6616268 6711575 6807469)))))) (n (n (n (n (n (quad 6903739 7000415 7097627 7195217) (quad 7293212 7391696 7490556 7589824)) (n (quad 7689530 7789614 7890105 7990987) (quad 8092246 8193865 8295875 8398215))) (n (n (quad 8500915 8603960 8707335 8811025) (quad 8915016 9019294 9123845 9228656)) (n (quad 9333714 9439006 9544520 9650244) (quad 9756166 9862275 9968560 10075010)))) (n (n (n (quad 10181615 10288365 10395250 10502261) (quad 10609389 10716625 10823961 10931389)) (n (quad 11038901 11146490 11254149 11361871) (quad 11469650 11577480 11685355 11793270))) (n (n (quad 11901220 12009200 12117206 12225234) (quad 12333280 12441341 12549414 12657496)) (n (quad 12765585 12873679 12981776 13089875) (quad 13197975 13306075 13414175 13522275))))) (quadraticTree 6 13630375 108100 0))) (quadraticTree 8 20548775 108100 0)) (quadraticTree 9 48222375 108100 0))
def tailRank_94_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141126 151350)) (n (quad 162109 173417 185292 197748) (quad 210803 224471 238770 253714))))) (n (n (n (n (quad 269321 285605 302584 320272) (quad 338687 357843 377758 398446)) (n (quad 419925 442209 465316 489260) (quad 514059 539727 566282 593738))) (n (n (quad 622113 651421 681680 712904) (quad 745111 778315 812534 847782)) (n (quad 884077 921433 959868 999396) (quad 1040035 1081799 1124706 1168770)))) (n (n (n (quad 1214009 1260437 1308072 1356928) (quad 1407023 1458371 1510990 1564894)) (n (quad 1620101 1676625 1734484 1793692) (quad 1854267 1916223 1979578 2044346))) (n (n (quad 2110545 2178189 2247296 2317880) (quad 2389959 2463547 2538662 2615318)) (n (quad 2693533 2773321 2854700 2937684) (quad 3022291 3108535 3196434 3286002)))))) (n (n (n (n (n (quad 3377257 3470213 3564888 3661296) (quad 3759455 3859379 3961086 4064590)) (n (quad 4169909 4277057 4386052 4496908) (quad 4609642 4724269 4840805 4959265))) (n (n (quad 5079665 5202020 5326345 5452655) (quad 5580964 5711286 5843635 5978024)) (n (quad 6114466 6252974 6393560 6536236) (quad 6681014 6827905 6976920 7128070)))) (n (n (n (quad 7281365 7436815 7594430 7754219) (quad 7916191 8080355 8246719 8415291)) (n (quad 8586079 8759090 8934331 9111809) (quad 9291530 9473500 9657725 9844210))) (n (n (quad 10032960 10223980 10417274 10612846) (quad 10810700 11010839 11213266 11417984)) (n (quad 11624995 11834301 12045904 12259805) (quad 12476005 12694505 12915305 13138405))))) (quadraticTree 6 13363805 227700 2300))) (quadraticTree 8 32573405 374900 2300)) (quadraticTree 9 203619805 963700 2300))
theorem rank_eq_94_45 : buildWUTables 94 45 = (baseRank_94_45, tailRank_94_45) := by
  decide +kernel
private theorem baseStats_94_45 : tailBase 94 45 = (108100, 7124825, 5866495, 508458125) := by decide +kernel
private theorem plateStats_94_45 : tailPlate 94 45 = (2300, 143635) := by decide +kernel
theorem groupStats_264_94_45 : statsWU 264 94 45 = (501400, 77525525, 30428080, 14068524425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_265_94_45 : statsWU 265 94 45 = (503700, 78135025, 30571715, 14230041925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_266_94_45 : statsWU 266 94 45 = (506000, 78746825, 30715350, 14392780725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_267_94_45 : statsWU 267 94 45 = (508300, 79360925, 30858985, 14556745425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_268_94_45 : statsWU 268 94 45 = (510600, 79977325, 31002620, 14721940625) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_269_94_45 : statsWU 269 94 45 = (512900, 80596025, 31146255, 14888370925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_277_94_45 : statsWU 277 94 45 = (531300, 85628425, 32295335, 16264828925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_278_94_45 : statsWU 278 94 45 = (533600, 86267825, 32438970, 16442582125) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_279_94_45 : statsWU 279 94 45 = (535900, 86909525, 32582605, 16621616425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_280_94_45 : statsWU 280 94 45 = (538200, 87553525, 32726240, 16801936425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_281_94_45 : statsWU 281 94 45 = (540500, 88199825, 32869875, 16983546725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_286_94_45 : statsWU 286 94 45 = (552000, 91465825, 33588050, 17911113725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_287_94_45 : statsWU 287 94 45 = (554300, 92125925, 33731685, 18100562425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_288_94_45 : statsWU 288 94 45 = (556600, 92788325, 33875320, 18291333625) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_289_94_45 : statsWU 289 94 45 = (558900, 93453025, 34018955, 18483431925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_290_94_45 : statsWU 290 94 45 = (561200, 94120025, 34162590, 18676861925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_291_94_45 : statsWU 291 94 45 = (563500, 94789325, 34306225, 18871628225) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)

def baseRank_112_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3212 6473 9794) (quad 16312 22936 29667 39587)) (n (quad 49658 59889 73290 86892) (quad 100697 117657 134859 152310))) (n (n (quad 172893 193761 214917 239183) (quad 263771 288686 316684 345040)) (n (quad 373758 405530 437693 470250) (quad 505829 541829 578252 617662)))) (n (n (n (quad 657520 697827 741083 784811) (quad 829011 876119 923720 971813)) (n (quad 1022770 1074238 1126215 1181009) (quad 1236329 1292172 1350782 1409930))) (n (n (quad 1469612 1532008 1594951 1658436) (quad 1724580 1791278 1858526 1928376)) (n (quad 1998788 2069755 2143269 2217349) (quad 2291992 2369122 2446826 2525095))))) (n (n (n (n (quad 2605796 2687072 2768921 2853139) (quad 2937940 3023313 3111000 3199268)) (n (quad 3288116 3379212 3470897 3563158) (quad 3657612 3752651 3848274 3946023))) (n (n (quad 4044365 4143287 4244280 4345862) (quad 4448032 4552206 4656977 4762332)) (n (quad 4869636 4977533 5086022 5196393) (quad 5307365 5418925 5532312 5646296)))) (n (n (n (quad 5760876 5877216 5994161 6111698) (quad 6230940 6350783 6471226 6593307)) (n (quad 6715997 6839283 6964152 7089626) (quad 7215704 7343298 7471505 7600312))) (n (n (quad 7730580 7861457 7992942 8125821) (quad 8259317 8393417 8528856 8664908)) (n (quad 8801572 8939508 9078065 9217230) (quad 9357612 9498611 9640226 9782991)))))) (n (n (n (n (n (quad 9926381 10070383 10215480 10361198) (quad 10507536 10654902 10802897 10951508)) (n (quad 11101092 11251301 11402134 11553873) (quad 11706245 11859237 12013080 12167552))) (n (n (quad 12322652 12478536 12635057 12792202) (quad 12950076 13108583 13267722 13427523)) (n (quad 13587965 13749035 13910712 14073027) (quad 14235915 14399407 14563483 14728129)))) (n (n (n (quad 14893325 15059103 15225397 15392239) (quad 15559610 15727495 15895875 16064783)) (n (quad 16234152 16404015 16574354 16745153) (quad 16916394 17088111 17260236 17432803))) (n (n (quad 17605795 17779195 17952987 18127155) (quad 18301683 18476556 18651759 18827277)) (n (quad 19003096 19179202 19355581 19532220) (quad 19709106 19886226 20063568 20241120))))) (n (n (n (n (quad 20418870 20596807 20774920 20953198) (quad 21131631 21310209 21488922 21667761)) (n (quad 21846717 22025781 22204945 22384201) (quad 22563541 22742958 22922445 23101995))) (n (n (quad 23281602 23461260 23640963 23820706) (quad 24000484 24180292 24360126 24539982)) (n (quad 24719856 24899745 25079646 25259556) (quad 25439473 25619395 25799320 25979247)))) (quadraticTree 5 26159175 179928 0)))) (quadraticTree 8 31916871 179928 0)) (quadraticTree 9 77978439 179928 0))
def tailRank_112_50 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122264 131496 141238 151509)) (n (quad 162325 173705 185665 198225) (quad 211400 225211 239673 254807))))) (n (n (n (n (quad 270628 287158 304411 322410) (quad 341169 360711 381050 402210)) (n (quad 424204 447057 470782 495404) (quad 520936 547403 574818 603206))) (n (n (quad 632580 662965 694374 726832) (quad 760352 794959 830666 867498)) (n (quad 905468 944601 984910 1026420) (quad 1069144 1113107 1158322 1204814)))) (n (n (n (quad 1252596 1301693 1352118 1403896) (quad 1457040 1511575 1567514 1624882)) (n (quad 1683692 1743969 1805726 1868988) (quad 1933768 2000091 2067970 2137430))) (n (n (quad 2208484 2281157 2355462 2431424) (quad 2509056 2588383 2669418 2752186)) (n (quad 2836700 2922985 3011054 3100932) (quad 3192632 3286179 3381586 3478878)))))) (n (n (n (n (n (quad 3578068 3679181 3782230 3887240) (quad 3994224 4103207 4214202 4327234)) (n (quad 4442316 4559473 4678718 4800076) (quad 4923560 5049195 5176994 5306982))) (n (n (quad 5439172 5573589 5710246 5849168) (quad 5990368 6133871 6279690 6427850)) (n (quad 6578364 6731257 6886542 7044243) (quad 7204374 7366958 7532009 7699550)))) (n (n (n (quad 7869595 8042166 8217278 8394952) (quad 8575203 8758052 8943514 9131609)) (n (quad 9322353 9515765 9711861 9910660) (quad 10112178 10316433 10523442 10733222))) (n (n (quad 10945790 11161163 11379357 11600388) (quad 11824272 12051024 12280659 12513192)) (n (quad 12748637 12987008 13228319 13472583) (quad 13719813 13970022 14223222 14479425))))) (n (n (n (n (quad 14738643 15000887 15266168 15534497) (quad 15805884 16080339 16357872 16638492)) (n (quad 16922208 17209029 17498963 17792018) (quad 18088202 18387522 18689985 18995598))) (n (n (quad 19304367 19616298 19931397 20249669) (quad 20571119 20895752 21223572 21554583)) (n (quad 21888789 22226193 22566798 22910607) (quad 23257622 23607845 23961278 24317922)))) (quadraticTree 5 24677778 363069 3213)))) (quadraticTree 8 37889634 465885 3213)) (quadraticTree 9 262028514 1288413 3213))
theorem rank_eq_112_50 : buildWUTables 112 50 = (baseRank_112_50, tailRank_112_50) := by
  decide +kernel
private theorem baseStats_112_50 : tailBase 112 50 = (179928, 14144697, 11577986, 1203907887) := by decide +kernel
private theorem plateStats_112_50 : tailPlate 112 50 = (3213, 238153) := by decide +kernel
theorem groupStats_305_112_50 : statsWU 305 112 50 = (803250, 144107334, 57779668, 30256011324) :=
  statsWU_of_cached (by decide) baseStats_112_50 plateStats_112_50 (by decide +kernel)

def baseRank_114_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3362 6779 10252) (quad 17082 24020 31067 41463)) (n (quad 52017 62730 76781 91037) (quad 105499 123285 141320 159605))) (n (n (quad 181197 203079 225252 250712) (quad 276500 302617 331998 361742)) (n (quad 391850 425196 458937 493074) (quad 530420 568190 606385 647757)))) (n (n (n (quad 689579 731852 777267 823155) (quad 869517 918983 968942 1019395)) (n (quad 1072911 1126937 1181474 1239030) (quad 1297110 1355715 1417292 1479404))) (n (n (quad 1542052 1607622 1673735 1740392) (quad 1809918 1879992 1950615 2024051)) (n (quad 2098037 2172574 2249866 2327708) (quad 2406103 2487193 2568834 2651028))))) (n (n (n (n (quad 2735859 2821240 2907176 2995689) (quad 3084753 3174372 3266510 3359198)) (n (quad 3452443 3548147 3644402 3741214) (quad 3840427 3940190 4040512 4143175))) (n (n (quad 4246389 4350162 4456218 4562824) (quad 4669991 4779381 4889322 4999824)) (n (quad 5112491 5225708 5339488 5455373) (quad 5571809 5688808 5807854 5927450)))) (n (n (n (quad 6047611 6169759 6292458 6415722) (quad 6540915 6666658 6792968 6921147)) (n (quad 7049877 7179174 7310282 7441940) (quad 7574167 7708145 7842674 7977772))) (n (n (quad 8114563 8251904 8389816 8529361) (quad 8669457 8810124 8952366 9095158)) (n (quad 9238523 9383403 9528834 9674838) (quad 9822299 9970310 10118896 10268879)))))) (n (n (n (n (n (quad 10419413 10570522 10722970 10875968) (quad 11029543 11184397 11339802 11495784)) (n (quad 11652987 11810740 11969072 12128565) (quad 12288609 12449232 12610958 12773234))) (n (n (quad 12936091 13099991 13264442 13429474) (quad 13595491 13762058 13929208 14097283)) (n (quad 14265909 14435118 14605194 14775820) (quad 14947031 15119049 15291618 15464772)))) (n (n (n (quad 15638675 15813128 15988168 16163897) (quad 16340177 16517044 16694542 16872590)) (n (quad 17051227 17230435 17410194 17590542) (quad 17771403 17952815 18134759 18317216))) (n (n (quad 18500168 18683597 18867485 19051815) (quad 19236570 19421733 19607288 19793219)) (n (quad 19979510 20166146 20353112 20540393) (quad 20727975 20915844 21103986 21292388))))) (n (n (n (n (quad 21481037 21669920 21859025 22048340) (quad 22237853 22427553 22617429 22807470)) (n (quad 22997666 23188007 23378483 23569085) (quad 23759804 23950631 24141558 24332577))) (n (n (quad 24523680 24714860 24906110 25097423) (quad 25288793 25480214 25671680 25863186)) (n (quad 26054727 26246298 26437895 26629514) (quad 26821151 27012803 27204467 27396140)))) (n (n (n (quad 27587820 27779505 27971193 28162883) (quad 28354574 28546265 28737956 28929647)) (n (quad 29121338 29313029 29504720 29696411) (quad 29888102 30079793 30271484 30463175))) (quadraticTree 4 30654866 191691 0))))) (quadraticTree 8 33721922 191691 0)) (quadraticTree 9 82794818 191691 0))
def tailRank_114_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225440 239979 255204))))) (n (n (n (n (quad 271134 287789 305187 323349) (quad 342293 362039 382606 404014)) (n (quad 426281 449428 473473 498436) (quad 524336 551193 579025 607853))) (n (n (quad 637695 668571 700500 733502) (quad 767595 802800 839135 876620)) (n (quad 915274 955117 996167 1038445) (quad 1081969 1126759 1172834 1220214)))) (n (n (n (quad 1268917 1318964 1370373 1423164) (quad 1477356 1532969 1590021 1648533)) (n (quad 1708523 1770011 1833016 1897558) (quad 1963655 2031328 2100595 2171476))) (n (n (quad 2243990 2318157 2393995 2471525) (quad 2550765 2631735 2714454 2798942)) (n (quad 2885217 2973300 3063209 3154964) (quad 3248584 3344089 3441497 3540829)))))) (n (n (n (n (n (quad 3642103 3745339 3850556 3957774) (quad 4067011 4178288 4291623 4407036)) (n (quad 4524546 4644173 4765935 4889853) (quad 5015945 5144231 5274730 5407462))) (n (n (quad 5542445 5679700 5819245 5961100) (quad 6105284 6251817 6400717 6552005)) (n (quad 6705699 6861819 7020384 7181414) (quad 7344927 7510944 7679483 7850564)))) (n (n (n (quad 8024206 8200429 8379251 8560693) (quad 8744773 8931511 9120926 9313038)) (n (quad 9507865 9705428 9905745 10108836) (quad 10314720 10523416 10734943 10949320))) (n (n (quad 11166565 11386696 11609731 11835687) (quad 12064581 12296430 12531250 12769057)) (n (quad 13009867 13253695 13500556 13750465) (quad 14003436 14259483 14518620 14780860))))) (n (n (n (n (quad 15046216 15314701 15586327 15861106) (quad 16139050 16420170 16704477 16991982)) (n (quad 17282695 17576626 17873785 18174181) (quad 18477823 18784720 19094880 19408311))) (n (n (quad 19725021 20045017 20368306 20694895) (quad 21024790 21357997 21694522 22034370)) (n (quad 22377546 22724055 23073901 23427088) (quad 23783620 24143500 24506731 24873316)))) (n (n (n (quad 25243257 25616556 25993215 26373235) (quad 26756617 27143362 27533470 27926941)) (n (quad 28323775 28723972 29127532 29534455) (quad 29944741 30358390 30775402 31195777))) (quadraticTree 4 31619515 427101 3363))))) (quadraticTree 8 38856691 480909 3363)) (quadraticTree 9 271737715 1341837 3363))
theorem rank_eq_114_56 : buildWUTables 114 56 = (baseRank_114_56, tailRank_114_56) := by
  decide +kernel
private theorem baseStats_114_56 : tailBase 114 56 = (191691, 15350974, 12649421, 1330319846) := by decide +kernel
private theorem plateStats_114_56 : tailPlate 114 56 = (3363, 254999) := by decide +kernel
theorem groupStats_261_114_56 : statsWU 261 114 56 = (689415, 108674224, 50389273, 19736899952) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_262_114_56 : statsWU 262 114 56 = (692778, 109555330, 50644272, 19967749724) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_263_114_56 : statsWU 263 114 56 = (696141, 110439799, 50899271, 20200365071) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_264_114_56 : statsWU 264 114 56 = (699504, 111327631, 51154270, 20434752719) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_266_114_56 : statsWU 266 114 56 = (706230, 113113384, 51664268, 20908871822) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_267_114_56 : statsWU 267 114 56 = (709593, 114011305, 51919267, 21148616729) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_289_114_56 : statsWU 289 114 56 = (783579, 134616406, 57529245, 26890115294) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_290_114_56 : statsWU 290 114 56 = (786942, 135591676, 57784244, 27172943594) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_311_114_56 : statsWU 311 114 56 = (857565, 156849199, 63139223, 33574047527) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_347_114_56 : statsWU 347 114 56 = (978633, 196741105, 72319187, 46731495809) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_348_114_56 : statsWU 348 114 56 = (981996, 197911429, 72574186, 47138768561) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_349_114_56 : statsWU 349 114 56 = (985359, 199085116, 72829185, 47548385324) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)
theorem groupStats_350_114_56 : statsWU 350 114 56 = (988722, 200262166, 73084184, 47960352824) :=
  statsWU_of_cached (by decide) baseStats_114_56 plateStats_114_56 (by decide +kernel)

def baseRank_132_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4463 8986 13578) (quad 22620 31788 41083 54820)) (n (quad 68739 82847 101380 120154) (quad 139171 162598 186318 210336))) (n (n (quad 238743 267495 296595 330062) (quad 363922 398178 436776 475812)) (n (quad 515289 559080 603351 648105) (quad 697142 746698 796776 851103)))) (n (n (n (quad 905985 961425 1021077 1081317) (quad 1142148 1207151 1272772 1339014)) (n (quad 1409385 1480401 1552065 1627812) (quad 1704228 1781316 1862438 1944250))) (n (n (quad 2026755 2113242 2200437 2288343) (quad 2380176 2472732 2566014 2663165)) (n (quad 2761051 2859675 2962107 3065283) (quad 3169206 3276873 3385290 3494461))))) (n (n (n (n (quad 3607310 3720915 3835279 3953256) (quad 4071992 4191494 4314540 4438351)) (n (quad 4562930 4690988 4819811 4949409) (quad 5082414 5216190 5350740 5488632))) (n (n (quad 5627292 5766733 5909441 6052923) (quad 6197183 6344645 6492877 6641894)) (n (quad 6794038 6946958 7100660 7257424) (quad 7414960 7573285 7734597 7896687)))) (n (n (n (quad 8059563 8225361 8391933 8559298) (quad 8729510 8900502 9072284 9246848)) (n (quad 9422188 9598325 9777169 9956795) (quad 10137215 10320277 10504117 10688758))) (n (n (quad 10875966 11063958 11252748 11444040) (quad 11636112 11828989 12024293 12220383)) (n (quad 12417275 12616529 12816565 13017410) (quad 13220542 13424462 13629188 13836136)))))) (n (n (n (n (n (quad 14043868 14252413 14463105 14674587) (quad 14886879 15101253 15316413 15532390)) (n (quad 15750374 15969150 16188740 16410272) (quad 16632592 16855733 17080741 17306543))) (n (n (quad 17533163 17761585 17990797 18220834) (quad 18452598 18685158 18918540 19153584)) (n (quad 19389420 19626085 19864337 20103387) (quad 20343263 20584661 20826853 21069878)))) (n (n (n (quad 21314350 21559622 21805724 22053208) (quad 22301488 22550605 22801029 23052255)) (n (quad 23304315 23557617 23811717 24066658) (quad 24322766 24579678 24837428 25096280))) (n (n (quad 25355932 25616429 25877953 26140283) (quad 26403455 26667589 26932525 27198310)) (n (quad 27464982 27732462 28000788 28269936) (quad 28539889 28810623 29082177 29354471))))) (n (n (n (n (quad 29627544 29901373 30175940 30451222) (quad 30727259 31003970 31281395 31559512)) (n (quad 31838302 32117743 32397876 32678619) (quad 32960013 33242037 33524671 33807895))) (n (n (quad 34091689 34376034 34660911 34946301) (quad 35232186 35518548 35805369 36092632)) (n (quad 36380320 36668416 36956904 37245768) (quad 37534992 37824561 38114460 38404674)))) (n (n (n (quad 38695189 38985991 39277066 39568401) (quad 39859983 40151799 40443837 40736085)) (n (quad 41028531 41321164 41613973 41906947) (quad 42200076 42493350 42786759 43080294))) (n (n (quad 43373946 43667706 43961566 44255518) (quad 44549554 44843667 45137850 45432096)) (n (quad 45726399 46020753 46315152 46609591) (quad 46904065 47198569 47493099 47787651))))))) (n (n (n (n (n (n (quad 48082221 48376806 48671403 48966009) (quad 49260622 49555240 49849861 50144484)) (n (quad 50439108 50733732 51028356 51322980) (quad 51617604 51912228 52206852 52501476))) (quadraticTree 4 52796100 294624 0)) (quadraticTree 5 57510084 294624 0)) (quadraticTree 6 66938052 294624 0)) (quadraticTree 7 85793988 294624 0))) (quadraticTree 9 123505860 294624 0))
def tailRank_132_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255254))))) (n (n (n (n (quad 271213 287906 305355 323580) (quad 342604 362446 383130 404675)) (n (quad 427105 450439 474702 499912) (quad 526095 553269 581460 610686))) (n (n (quad 640974 672341 704815 738413) (quad 773162 809080 846194 884521)) (n (quad 924089 964915 1007026 1050440) (quad 1095184 1141275 1188741 1237599)))) (n (n (n (quad 1287876 1339590 1392768 1447427) (quad 1503595 1561289 1620536 1681354)) (n (quad 1743770 1807801 1873475 1940809) (quad 2009830 2080556 2153014 2227221))) (n (n (quad 2303205 2380983 2460582 2542020) (quad 2625324 2710511 2797609 2886635)) (n (quad 2977616 3070570 3165524 3262495) (quad 3361511 3462589 3565756 3671030)))))) (n (n (n (n (n (quad 3778438 3887997 3999735 4113669) (quad 4229826 4348224 4468890 4591841)) (n (quad 4717105 4844699 4974650 5106976) (quad 5241704 5378851 5518445 5660503))) (n (n (quad 5805052 5952110 6101704 6253851) (quad 6408579 6565905 6725856 6888450)) (n (quad 7053714 7221665 7392331 7565729) (quad 7741886 7920820 8102558 8287117)))) (n (n (n (quad 8474525 8664799 8857966 9054044) (quad 9253060 9455031 9659985 9867939)) (n (quad 10078920 10292946 10510044 10730231) (quad 10953535 11179973 11409572 11642350))) (n (n (quad 11878334 12117541 12359999 12605725) (quad 12854746 13107080 13362754 13621785)) (n (quad 13884201 14150019 14419266 14691960) (quad 14968127 15247785 15530960 15817670))))) (n (n (n (n (quad 16107940 16401789 16699241 17000315) (quad 17305035 17613420 17925493 18241274)) (n (quad 18560785 18884046 19211079 19541904) (quad 19876542 20215014 20557340 20903540))) (n (n (quad 21253634 21607641 21965580 22327470) (quad 22693329 23063175 23437026 23814899)) (n (quad 24196811 24582779 24972819 25366947) (quad 25765179 26167530 26574015 26984649)))) (n (n (n (quad 27399446 27818420 28241585 28668954) (quad 29100540 29536356 29976414 30420726)) (n (quad 30869304 31322159 31779302 32240744) (quad 32706495 33176565 33650964 34129701))) (n (n (quad 34612785 35100225 35592029 36088205) (quad 36588761 37093704 37603041 38116779)) (n (quad 38634924 39157482 39684459 40215860) (quad 40751690 41291954 41836656 42385800))))))) (n (n (n (n (n (n (quad 42939390 43497429 44059920 44626866) (quad 45198269 45774131 46354454 46939239)) (n (quad 47528487 48122199 48720375 49323015) (quad 49930119 50541687 51157719 51778215))) (quadraticTree 4 52403175 629424 4464)) (quadraticTree 5 63009639 700848 4464)) (quadraticTree 6 87650919 843696 4464)) (quadraticTree 7 150646887 1129392 4464))) (quadraticTree 9 331492455 1700784 4464))
theorem rank_eq_132_61 : buildWUTables 132 61 = (baseRank_132_61, tailRank_132_61) := by
  decide +kernel
private theorem baseStats_132_61 : tailBase 132 61 = (294624, 27341628, 22452618, 2745512148) := by decide +kernel
private theorem plateStats_132_61 : tailPlate 132 61 = (4464, 391065) := by decide +kernel
theorem groupStats_354_132_61 : statsWU 354 132 61 = (1290096, 269241324, 109660113, 65652374244) :=
  statsWU_of_cached (by decide) baseStats_132_61 plateStats_132_61 (by decide +kernel)

end Koala7000.Anchor25QCert
