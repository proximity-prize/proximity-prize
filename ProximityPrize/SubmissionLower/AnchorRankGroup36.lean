import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_54_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 767 1556 2374) (quad 3948 5570 7241 9660)) (n (quad 12145 14701 17990 21364) (quad 24825 29004 33282 37662))) (n (n (quad 42741 47931 53235 59216) (quad 65317 71541 78417 85419)) (n (quad 92550 100306 108192 116213) (quad 124830 133582 142472 151931)))) (n (n (n (quad 161526 171265 181541 191958) (quad 202519 213590 224800 236160)) (n (quad 247995 259974 272101 284676) (quad 297392 310262 323545 336974))) (n (n (quad 350555 364522 378632 392900) (quad 407519 422286 437209 452456)) (n (quad 467848 483402 499245 515238) (quad 531391 547806 564368 581096))))) (n (n (n (n (quad 598051 615158 632429 649900) (quad 667520 685310 703265 721374)) (n (quad 739651 758066 776633 795342) (quad 814187 833158 852270 871492))) (n (n (quad 890839 910302 929874 949546) (quad 969334 989206 1009178 1029242)) (n (quad 1049390 1069615 1089910 1110268) (quad 1130683 1151149 1171660 1192211)))) (n (n (n (quad 1212797 1233413 1254055 1274719) (quad 1295401 1316098 1336807 1357525)) (n (quad 1378250 1398980 1419713 1440448) (quad 1461184 1481920 1502656 1523392))) (quadraticTree 4 1544128 20736 0)))) (quadraticTree 7 1875904 20736 0)) (quadraticTree 8 4530112 20736 0)) (quadraticTree 9 9838528 20736 0))
def tailRank_54_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11919 13555 15350 17311)))) (n (n (n (quad 19449 21770 24286 27003) (quad 29933 33082 36463 40081)) (n (quad 43950 48075 52469 57138) (quad 62095 67345 72902 78771))) (n (n (quad 84965 91490 98359 105577) (quad 113158 121107 129437 138154)) (n (quad 147271 156793 166734 177099) (quad 187901 199146 210847 223009))))) (n (n (n (n (quad 235646 248763 262373 276482) (quad 291103 306241 321910 338115)) (n (quad 354869 372178 390054 408503) (quad 427537 447162 467389 488225))) (n (n (quad 509680 531761 554478 577838) (quad 601850 626522 651862 677878)) (n (quad 704578 731969 760058 788852) (quad 818357 848579 879524 911197)))) (n (n (n (quad 943603 976747 1010633 1045265) (quad 1080647 1116782 1153673 1191323)) (n (quad 1229734 1268908 1308847 1349552) (quad 1391024 1433264 1476272 1520048))) (quadraticTree 4 1564592 45312 768)))) (quadraticTree 7 2381744 57600 768)) (quadraticTree 8 15996848 155904 768)) (quadraticTree 9 80975792 352512 768))
theorem rank_eq_54_23 : buildWUTables 54 23 = (baseRank_54_23, tailRank_54_23) := by decide +kernel
private theorem baseStats_54_23 : tailBase 54 23 = (20736, 778304, 633964, 31725376) := by decide +kernel
private theorem plateStats_54_23 : tailPlate 54 23 = (768, 27268) := by decide +kernel
theorem groupStats_157_54_23 : statsWU 157 54 23 = (100608, 9204800, 3469836, 992705344) :=
  statsWU_of_cached (by decide) baseStats_54_23 plateStats_54_23 (by decide +kernel)
theorem groupStats_159_54_23 : statsWU 159 54 23 = (102144, 9448256, 3524372, 1031293504) :=
  statsWU_of_cached (by decide) baseStats_54_23 plateStats_54_23 (by decide +kernel)

def baseRank_74_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1434 2901 4406) (quad 7336 10334 13401 17885)) (n (quad 22466 27147 33232 39442) (quad 45779 53505 61381 69408))) (n (n (quad 78806 88376 98118 109210) (quad 120493 131966 144765 157771)) (n (quad 170982 185492 200222 215169) (quad 231385 247831 264503 282411)))) (n (n (n (quad 300556 318933 338510 358328) (quad 378382 399598 421059 442758)) (n (quad 465582 488652 511964 536360) (quad 561006 585893 611827 638009))) (n (n (quad 664436 691867 719550 747476) (quad 776369 805512 834902 865216)) (n (quad 895784 926597 958297 990249) (quad 1022450 1055495 1088796 1122344))))) (n (n (n (n (quad 1156699 1191308 1226168 1261792) (quad 1297674 1333805 1370663 1407777)) (n (quad 1445144 1483195 1521506 1560068) (quad 1599277 1638744 1678466 1718792))) (n (n (quad 1759380 1800221 1841629 1883297) (quad 1925222 1967671 2010384 2053352)) (n (quad 2096807 2140524 2184500 2228920) (quad 2273606 2318549 2363899 2409513)))) (n (n (n (quad 2455388 2501627 2548134 2594900) (quad 2641993 2689352 2736974 2784880)) (n (quad 2833056 2881493 2930177 2979130) (quad 3028307 3077730 3127386 3177265))) (n (n (quad 3227354 3277676 3328185 3378904) (quad 3429821 3480925 3532205 3583650)) (n (quad 3635250 3686995 3738875 3790881) (quad 3843004 3895235 3947566 3999989)))))) (n (n (n (n (n (quad 4052496 4105080 4157734 4210451) (quad 4263225 4316050 4368920 4421830)) (n (quad 4474775 4527750 4580751 4633774) (quad 4686815 4739871 4792939 4846016))) (n (n (quad 4899100 4952189 5005281 5058375) (quad 5111470 5164565 5217660 5270755)) (n (quad 5323850 5376945 5430040 5483135) (quad 5536230 5589325 5642420 5695515)))) (quadraticTree 5 5748610 53095 0)) (quadraticTree 6 7447650 53095 0))) (quadraticTree 8 10845730 53095 0)) (quadraticTree 9 24438050 53095 0))
def tailRank_74_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41025)) (n (quad 45120 49510 54205 59220) (quad 64565 70255 76300 82716))) (n (n (quad 89512 96704 104302 112321) (quad 120771 129668 139021 148846)) (n (quad 159153 169957 181268 193102) (quad 205468 218382 231854 245899))))) (n (n (n (n (quad 260527 275754 291589 308048) (quad 325141 342883 361284 380360)) (n (quad 400120 420580 441750 463645) (quad 486275 509656 533797 558714))) (n (n (quad 584417 610921 638236 666378) (quad 695356 725186 755878 787447)) (n (quad 819903 853262 887533 922732) (quad 958869 995959 1034012 1073044)))) (n (n (n (quad 1113064 1154088 1196126 1239193) (quad 1283299 1328460 1374685 1421990)) (n (quad 1470385 1519885 1570500 1622245) (quad 1675130 1729169 1784373 1840755))) (n (n (quad 1898326 1957099 2017085 2078296) (quad 2140744 2204440 2269395 2335620)) (n (quad 2403125 2471920 2542015 2613419) (quad 2686141 2760190 2835574 2912301)))))) (n (n (n (n (n (quad 2990379 3069815 3150616 3232789) (quad 3316340 3401275 3487600 3575320)) (n (quad 3664440 3754965 3846899 3940246) (quad 4035010 4131194 4228801 4327834))) (n (n (quad 4428295 4530186 4633509 4738265) (quad 4844455 4952080 5061140 5171635)) (n (quad 5283565 5396930 5511730 5627965) (quad 5745635 5864740 5985280 6107255)))) (quadraticTree 5 6230665 124845 1435)) (quadraticTree 6 10937465 170765 1435))) (quadraticTree 8 24759385 262605 1435)) (quadraticTree 9 138824665 629965 1435))
theorem rank_eq_74_34 : buildWUTables 74 34 = (baseRank_74_34, tailRank_74_34) := by decide +kernel
private theorem baseStats_74_34 : tailBase 74 34 = (53095, 2746590, 2255680, 153989850) := by decide +kernel
private theorem plateStats_74_34 : tailPlate 74 34 = (1435, 70350) := by decide +kernel
theorem groupStats_188_74_34 : statsWU 188 74 34 = (218120, 24364865, 10345930, 3167841425) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_189_74_34 : statsWU 189 74 34 = (219555, 24636080, 10416280, 3219101060) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_190_74_34 : statsWU 190 74 34 = (220990, 24908730, 10486630, 3270904560) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_191_74_34 : statsWU 191 74 34 = (222425, 25182815, 10556980, 3323254795) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_233_74_34 : statsWU 233 74 34 = (282695, 37990190, 13511680, 6053676650) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_234_74_34 : statsWU 234 74 34 = (284130, 38325980, 13582030, 6132251510) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_235_74_34 : statsWU 235 74 34 = (285565, 38663205, 13652380, 6211499385) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_241_74_34 : statsWU 241 74 34 = (294175, 40716690, 14074480, 6701280670) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_242_74_34 : statsWU 242 74 34 = (295610, 41063960, 14144830, 6785320010) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)
theorem groupStats_255_74_34 : statsWU 255 74 34 = (314265, 45709055, 15059380, 7942209835) :=
  statsWU_of_cached (by decide) baseStats_74_34 plateStats_74_34 (by decide +kernel)

def baseRank_75_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1481 2998 4551) (quad 7581 10680 13848 18486)) (n (quad 23223 28059 34355 40777) (quad 47325 55320 63465 71760))) (n (n (quad 81486 91383 101451 112931) (quad 124600 136458 149706 163158)) (n (quad 176814 191835 207072 222525) (quad 239315 256330 273570 292116)))) (n (n (n (quad 310893 329901 350181 370695) (quad 391443 413426 435643 458095)) (n (quad 481743 505625 529742 555017) (quad 580525 606269 633132 660228))) (n (n (quad 687560 715973 744618 773500) (quad 803424 833580 863973 895370)) (n (quad 926998 958864 991695 1024757) (quad 1058057 1092284 1126741 1161437))))) (n (n (n (n (quad 1197021 1232835 1268888 1305791) (quad 1342923 1380295 1418478 1456890)) (n (quad 1495542 1534967 1574620 1614514) (quad 1655142 1695998 1737095 1778888))) (n (n (quad 1820908 1863170 1906089 1949235) (quad 1992623 2036630 2080863 2125339)) (n (quad 2170395 2215677 2261202 2307269) (quad 2353561 2400097 2447136 2494400)))) (n (n (n (quad 2541908 2589881 2638078 2686520) (quad 2735388 2784480 2833817 2883542)) (n (quad 2933490 2983684 3034227 3084993) (quad 3136005 3187328 3238873 3290665))) (n (n (quad 3342729 3395015 3447548 3500315) (quad 3553304 3606503 3659900 3713484)) (n (quad 3767244 3821169 3875249 3929474) (quad 3983834 4038320 4092923 4147634)))))) (n (n (n (n (n (quad 4202445 4257348 4312335 4367399) (quad 4422533 4477730 4532984 4588289)) (n (quad 4643639 4699029 4754454 4809909) (quad 4865390 4920893 4976414 5031950))) (n (n (quad 5087498 5143055 5198619 5254188) (quad 5309760 5365334 5420909 5476484)) (n (quad 5532059 5587634 5643209 5698784) (quad 5754359 5809934 5865509 5921084)))) (quadraticTree 5 5976659 55575 0)) (quadraticTree 6 7755059 55575 0))) (quadraticTree 8 11311859 55575 0)) (quadraticTree 9 25539059 55575 0))
def tailRank_75_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54268 59308) (quad 64685 70411 76500 82964))) (n (n (quad 89816 97069 104736 112829) (quad 121362 130347 139797 149725)) (n (quad 160144 171066 182505 194473) (quad 206983 220048 233681 247894))))) (n (n (n (n (quad 262701 278114 294146 310810) (quad 328119 346085 364722 384042)) (n (quad 404058 424783 446230 468411) (quad 491340 515029 539491 564739))) (n (n (quad 590786 617644 645327 673847) (quad 703217 733450 764559 796556)) (n (quad 829455 863268 898008 933688) (quad 970321 1007919 1046496 1086064)))) (n (n (n (quad 1126636 1168225 1210844 1254505) (quad 1299222 1345007 1391873 1439833)) (n (quad 1488900 1539086 1590405 1642869) (quad 1696491 1751284 1807261 1864434))) (n (n (quad 1922817 1982422 2043262 2105350) (quad 2168698 2233318 2299222 2366421)) (n (quad 2434926 2504748 2575897 2648383) (quad 2722216 2797405 2873959 2951887)))))) (n (n (n (n (n (quad 3031197 3111897 3193995 3277498) (quad 3362413 3448747 3536506 3625696)) (n (quad 3716323 3808392 3901908 3996876) (quad 4093300 4191184 4290532 4391347))) (n (n (quad 4493632 4597390 4702623 4809333) (quad 4917522 5027191 5138341 5250973)) (n (quad 5365087 5480683 5597761 5716321) (quad 5836363 5957887 6080893 6205381)))) (quadraticTree 5 6331351 127452 1482)) (quadraticTree 6 11144887 174876 1482))) (quadraticTree 8 25324663 269724 1482)) (quadraticTree 9 142746487 649116 1482))
theorem rank_eq_75_37 : buildWUTables 75 37 = (baseRank_75_37, tailRank_75_37) := by decide +kernel
private theorem baseStats_75_37 : tailBase 75 37 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_37 : tailPlate 75 37 = (1482, 73853) := by decide +kernel
theorem groupStats_230_75_37 : statsWU 230 75 37 = (286767, 38172121, 13924625, 6011196269) :=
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
theorem groupStats_275_75_37 : statsWU 275 75 37 = (353457, 55044691, 17248010, 10291204859) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_276_75_37 : statsWU 276 75 37 = (354939, 55453723, 17321863, 10404097691) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)
theorem groupStats_277_75_37 : statsWU 277 75 37 = (356421, 55864237, 17395716, 10517810069) :=
  statsWU_of_cached (by decide) baseStats_75_37 plateStats_75_37 (by decide +kernel)

def baseRank_76_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1520 3077 4670) (quad 7779 10959 14208 18966)) (n (quad 23826 28785 35243 41831) (quad 48545 56745 65100 73605))) (n (n (quad 83580 93732 104055 115829) (quad 127799 139958 153546 167346)) (n (quad 181350 196758 212391 228240) (quad 245465 262925 280610 299640)))) (n (n (n (quad 318912 338415 359229 380289) (quad 401583 424151 446966 470015)) (n (quad 494299 518830 543595 569556) (quad 595764 622206 649805 677651))) (n (n (quad 705731 734929 764374 794053) (quad 824811 855816 887055 919334)) (n (quad 951860 984620 1018381 1052389) (quad 1086631 1121835 1157286 1192971))))) (n (n (n (n (quad 1229579 1266434 1303523 1341496) (quad 1379716 1418170 1457469 1497015)) (n (quad 1536795 1577381 1618214 1659281) (quad 1701115 1743196 1785511 1828554))) (n (n (quad 1871844 1915368 1959581 2004041) (quad 2048735 2094079 2139670 2185495)) (n (quad 2231931 2278614 2325531 2373020) (quad 2420756 2468726 2517229 2565979)))) (n (n (n (quad 2614963 2664441 2714166 2764125) (quad 2814539 2865200 2916095 2967406)) (n (quad 3018964 3070756 3122925 3175341) (quad 3227991 3280979 3334214 3387683))) (n (n (quad 3441451 3495466 3549715 3604224) (quad 3658980 3713970 3769182 3824604)) (n (quad 3880224 3936031 3992014 4048162) (quad 4104465 4160913 4217496 4274205)))))) (n (n (n (n (n (quad 4331031 4387965 4444999 4502125) (quad 4559335 4616622 4673979 4731399)) (n (quad 4788876 4846404 4903977 4961590) (quad 5019238 5076916 5134620 5192346))) (n (n (quad 5250090 5307849 5365620 5423400) (quad 5481187 5538979 5596774 5654571)) (n (quad 5712369 5770167 5827965 5885763) (quad 5943561 6001359 6059157 6116955)))) (quadraticTree 5 6174753 57798 0)) (quadraticTree 6 8024289 57798 0))) (quadraticTree 8 11723361 57798 0)) (quadraticTree 9 26519649 57798 0))
def tailRank_76_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45149 49556 54275 59319) (quad 64701 70434 76531 83005))) (n (n (quad 89869 97136 104819 112931) (quad 121485 130494 139971 149929)) (n (quad 160381 171340 182819 194831) (quad 207389 220506 234195 248469))))) (n (n (n (n (quad 263341 278824 294931 311675) (quad 329069 347126 365859 385281)) (n (quad 405405 426244 447811 470119) (quad 493181 517010 541619 567021))) (n (n (quad 593229 620256 648115 676819) (quad 706381 736814 768131 800345)) (n (quad 833469 867516 902499 938431) (quad 975325 1013194 1052051 1091909)))) (n (n (n (quad 1132781 1174680 1217619 1261611) (quad 1306669 1352806 1400035 1448369)) (n (quad 1497821 1548404 1600131 1653015) (quad 1707069 1762306 1818739 1876381))) (n (n (quad 1935245 1995344 2056691 2119299) (quad 2183181 2248350 2314818 2382597)) (n (quad 2451699 2522135 2593916 2667053) (quad 2741556 2817435 2894700 2973360)))))) (n (n (n (n (n (quad 3053424 3134901 3217799 3302126) (quad 3387890 3475098 3563757 3653874)) (n (quad 3745455 3838506 3933033 4029041) (quad 4126535 4225520 4326000 4427979))) (n (n (quad 4531461 4636449 4742946 4850955) (quad 4960478 5071517 5184074 5298150)) (n (quad 5413746 5530863 5649501 5769660) (quad 5891340 6014541 6139263 6265506)))) (quadraticTree 5 6393270 129285 1521)) (quadraticTree 6 11284806 177957 1521))) (quadraticTree 8 25740390 275301 1521)) (quadraticTree 9 145862886 664677 1521))
theorem rank_eq_76_40 : buildWUTables 76 40 = (baseRank_76_40, tailRank_76_40) := by decide +kernel
private theorem baseStats_76_40 : tailBase 76 40 = (57798, 3072927, 2533726, 177006375) := by decide +kernel
private theorem plateStats_76_40 : tailPlate 76 40 = (1521, 76817) := by decide +kernel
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
theorem groupStats_262_76_40 : statsWU 262 76 40 = (342225, 51141090, 16898505, 9129346200) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_263_76_40 : statsWU 263 76 40 = (343746, 51541113, 16975322, 9234552249) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_264_76_40 : statsWU 264 76 40 = (345267, 51942657, 17052139, 9340559865) :=
  statsWU_of_cached (by decide) baseStats_76_40 plateStats_76_40 (by decide +kernel)
theorem groupStats_265_76_40 : statsWU 265 76 40 = (346788, 52345722, 17128956, 9447372090) :=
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

def baseRank_94_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2299 4642 7032) (quad 11714 16484 21343 28486)) (n (quad 35757 43157 52830 62668) (quad 72672 84935 97397 110059))) (n (n (quad 124963 140097 155462 173049) (quad 190894 208998 229301 249887)) (n (quad 270757 293800 317148 340802) (quad 366600 392722 419169 447728)))) (n (n (n (quad 476627 505867 537184 568854) (quad 600878 634941 669367 704157)) (n (quad 740945 778103 815632 855115) (quad 894972 935204 977343 1019858))) (n (n (quad 1062750 1107502 1152630 1198138) (quad 1245456 1293152 1341227 1391065)) (n (quad 1441279 1491875 1544183 1596869) (quad 1649936 1704668 1759776 1815268))))) (n (n (n (n (quad 1872374 1929858 1987725 2047159) (quad 2106969 2167165 2228877 2290967)) (n (quad 2353442 2417386 2481706 2546414) (quad 2612540 2679044 2745935 2814197))) (n (n (quad 2882835 2951863 3022211 3092937) (quad 3164052 3236440 3309204 3382360)) (n (quad 3456738 3531494 3606641 3682963) (quad 3759661 3836753 3914969 3993563)))) (n (n (n (quad 4072550 4152614 4233054 4313890) (quad 4395752 4477992 4560627 4644241)) (n (quad 4728231 4812619 4897935 4983629) (quad 5069720 5156692 5244040 5331788))) (n (n (quad 5420366 5509322 5598677 5688815) (quad 5779329 5870245 5961893 6053919)) (n (quad 6146346 6239458 6332946 6426838) (quad 6521364 6616268 6711575 6807469)))))) (n (n (n (n (n (quad 6903739 7000415 7097627 7195217) (quad 7293212 7391696 7490556 7589824)) (n (quad 7689530 7789614 7890105 7990987) (quad 8092246 8193865 8295875 8398215))) (n (n (quad 8500915 8603960 8707335 8811025) (quad 8915016 9019294 9123845 9228656)) (n (quad 9333714 9439006 9544520 9650244) (quad 9756166 9862275 9968560 10075010)))) (n (n (n (quad 10181615 10288365 10395250 10502261) (quad 10609389 10716625 10823961 10931389)) (n (quad 11038901 11146490 11254149 11361871) (quad 11469650 11577480 11685355 11793270))) (n (n (quad 11901220 12009200 12117206 12225234) (quad 12333280 12441341 12549414 12657496)) (n (quad 12765585 12873679 12981776 13089875) (quad 13197975 13306075 13414175 13522275))))) (quadraticTree 6 13630375 108100 0))) (quadraticTree 8 20548775 108100 0)) (quadraticTree 9 48222375 108100 0))
def tailRank_94_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141126 151350)) (n (quad 162109 173417 185292 197748) (quad 210803 224471 238770 253714))))) (n (n (n (n (quad 269321 285605 302584 320272) (quad 338687 357843 377758 398446)) (n (quad 419925 442209 465316 489260) (quad 514059 539727 566282 593738))) (n (n (quad 622113 651421 681680 712904) (quad 745111 778315 812534 847782)) (n (quad 884077 921433 959868 999396) (quad 1040035 1081799 1124706 1168770)))) (n (n (n (quad 1214009 1260437 1308072 1356928) (quad 1407023 1458371 1510990 1564894)) (n (quad 1620101 1676625 1734484 1793692) (quad 1854267 1916223 1979578 2044346))) (n (n (quad 2110545 2178189 2247296 2317880) (quad 2389959 2463547 2538662 2615318)) (n (quad 2693533 2773321 2854700 2937684) (quad 3022291 3108535 3196434 3286002)))))) (n (n (n (n (n (quad 3377257 3470213 3564888 3661296) (quad 3759455 3859379 3961086 4064590)) (n (quad 4169909 4277057 4386052 4496908) (quad 4609642 4724269 4840805 4959265))) (n (n (quad 5079665 5202020 5326345 5452655) (quad 5580964 5711286 5843635 5978024)) (n (quad 6114466 6252974 6393560 6536236) (quad 6681014 6827905 6976920 7128070)))) (n (n (n (quad 7281365 7436815 7594430 7754219) (quad 7916191 8080355 8246719 8415291)) (n (quad 8586079 8759090 8934331 9111809) (quad 9291530 9473500 9657725 9844210))) (n (n (quad 10032960 10223980 10417274 10612846) (quad 10810700 11010839 11213266 11417984)) (n (quad 11624995 11834301 12045904 12259805) (quad 12476005 12694505 12915305 13138405))))) (quadraticTree 6 13363805 227700 2300))) (quadraticTree 8 32573405 374900 2300)) (quadraticTree 9 203619805 963700 2300))
theorem rank_eq_94_45 : buildWUTables 94 45 = (baseRank_94_45, tailRank_94_45) := by decide +kernel
private theorem baseStats_94_45 : tailBase 94 45 = (108100, 7124825, 5866495, 508458125) := by decide +kernel
private theorem plateStats_94_45 : tailPlate 94 45 = (2300, 143635) := by decide +kernel
theorem groupStats_259_94_45 : statsWU 259 94 45 = (489900, 74512525, 29709905, 13279095425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_260_94_45 : statsWU 260 94 45 = (492200, 75110525, 29853540, 13434575425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_261_94_45 : statsWU 261 94 45 = (494500, 75710825, 29997175, 13591253725) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_262_94_45 : statsWU 262 94 45 = (496800, 76313425, 30140810, 13749134925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_264_94_45 : statsWU 264 94 45 = (501400, 77525525, 30428080, 14068524425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_265_94_45 : statsWU 265 94 45 = (503700, 78135025, 30571715, 14230041925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_275_94_45 : statsWU 275 94 45 = (526700, 84356525, 32008065, 15913147425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_276_94_45 : statsWU 276 94 45 = (529000, 84991325, 32151700, 16088352225) :=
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
theorem groupStats_282_94_45 : statsWU 282 94 45 = (542800, 88848425, 33013510, 17166451925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_283_94_45 : statsWU 283 94 45 = (545100, 89499325, 33157145, 17350656625) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_284_94_45 : statsWU 284 94 45 = (547400, 90152525, 33300780, 17536165425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_285_94_45 : statsWU 285 94 45 = (549700, 90808025, 33444415, 17722982925) :=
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
theorem groupStats_292_94_45 : statsWU 292 94 45 = (565800, 95460925, 34449860, 19067735425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_293_94_45 : statsWU 293 94 45 = (568100, 96134825, 34593495, 19265188125) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_294_94_45 : statsWU 294 94 45 = (570400, 96811025, 34737130, 19463990925) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)
theorem groupStats_295_94_45 : statsWU 295 94 45 = (572700, 97489525, 34880765, 19664148425) :=
  statsWU_of_cached (by decide) baseStats_94_45 plateStats_94_45 (by decide +kernel)

end Koala7000.Anchor25QCert
