import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_51_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 695 1412 2155) (quad 3585 5060 6581 8781)) (n (quad 11044 13372 16367 19441) (quad 22596 26403 30302 34295))) (n (n (quad 38922 43651 48484 53930) (quad 59485 65151 71406 77774)) (n (quad 84257 91303 98464 105744) (quad 113559 121492 129545 138107)))) (n (n (n (quad 146786 155589 164870 174271) (quad 183795 193771 203865 214086)) (n (quad 224728 235491 246380 257664) (quad 269067 280600 292497 304516))) (n (n (quad 316664 329150 341756 354495) (quad 367541 380710 394011 407593)) (n (quad 421296 435135 449224 463437) (quad 477785 492357 507051 521884))))) (n (n (n (n (quad 536910 552061 567350 582806) (quad 598385 614106 629963 645946)) (n (quad 662070 678304 694663 711138) (quad 727722 744406 761206 778090))) (n (n (quad 795074 812150 829310 846547) (quad 863854 881224 898651 916129)) (n (quad 933652 951215 968813 986441) (quad 1004095 1021771 1039465 1057174)))) (n (n (n (quad 1074895 1092625 1110362 1128104) (quad 1145849 1163596 1181344 1199092)) (n (quad 1216840 1234588 1252336 1270084) (quad 1287832 1305580 1323328 1341076))) (quadraticTree 4 1358824 17748 0)))) (quadraticTree 7 1642792 17748 0)) (quadraticTree 8 3914536 17748 0)) (quadraticTree 9 8458024 17748 0))
def tailRank_51_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11919 13555 15350 17311)))) (n (n (n (quad 19449 21770 24286 27003) (quad 29932 33080 36458 40072)) (n (quad 43934 48050 52431 57084) (quad 62020 67245 72771 78604))) (n (n (quad 84755 91231 98043 105197) (quad 112705 120573 128812 137429)) (n (quad 146435 155836 165644 175865) (quad 186510 197586 209104 221070))))) (n (n (n (n (quad 233496 246388 259757 273610) (quad 287958 302807 318169 334050)) (n (quad 350461 367409 384904 402953) (quad 421566 440750 460514 480866))) (n (n (quad 501814 523366 545530 568313) (quad 591722 615764 640445 665771)) (n (quad 691748 718381 745675 773635) (quad 802265 831569 861551 892214)))) (n (n (n (quad 923561 955595 988318 1021732) (quad 1055839 1090640 1126136 1162328)) (n (quad 1199216 1236800 1275080 1314056) (quad 1353728 1394096 1435160 1476920))) (quadraticTree 4 1519376 43152 696)))) (quadraticTree 7 2293328 54288 696)) (quadraticTree 8 14899280 143376 696)) (quadraticTree 9 74320976 321552 696))
theorem rank_eq_51_23 : buildWUTables 51 23 = (baseRank_51_23, tailRank_51_23) := by decide +kernel
private theorem baseStats_51_23 : tailBase 51 23 = (17748, 628952, 515956, 24200500) := by decide +kernel
private theorem plateStats_51_23 : tailPlate 51 23 = (696, 23452) := by decide +kernel
theorem groupStats_185_51_23 : statsWU 185 51 23 = (111708, 11716232, 3681976, 1475193460) :=
  statsWU_of_cached (by decide) baseStats_51_23 plateStats_51_23 (by decide +kernel)

def baseRank_53_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 755 1535 2340) (quad 3896 5499 7149 9543)) (n (quad 12003 14529 17789 21131) (quad 24555 28700 32940 37275))) (n (n (quad 42315 47460 52710 58646) (quad 64694 70854 77678 84618)) (n (quad 91674 99369 107181 115110) (quad 123651 132308 141083 150442)))) (n (n (n (quad 159917 169510 179660 189925) (quad 200309 211222 222250 233397)) (n (quad 245046 256809 268692 281049) (quad 293520 306111 319149 332300))) (n (n (quad 345572 359263 373067 386992) (quad 401309 415738 430289 445204)) (n (quad 460231 475380 490866 506463) (quad 522183 538212 554352 570615))))) (n (n (n (n (quad 587160 603815 620594 637627) (quad 654770 672037 689531 707134)) (n (quad 724862 742789 760825 778986) (quad 797319 815760 834327 853038))) (n (n (quad 871857 890802 909864 929034) (quad 948304 967666 987112 1006635)) (n (quad 1026228 1045884 1065597 1085361) (quad 1105170 1125019 1144903 1164817)))) (n (n (n (quad 1184757 1204719 1224699 1244694) (quad 1264701 1284717 1304740 1324768)) (n (quad 1344799 1364832 1384866 1404900) (quad 1424934 1444968 1465002 1485036))) (quadraticTree 4 1505070 20034 0)))) (quadraticTree 7 1825614 20034 0)) (quadraticTree 8 4389966 20034 0)) (quadraticTree 9 9518670 20034 0))
def tailRank_53_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17374)))) (n (n (n (quad 19537 21890 24442 27203) (quad 30181 33386 36827 40513)) (n (quad 44453 48657 53133 57891) (quad 62940 68289 73947 79924))) (n (n (quad 86228 92869 99856 107198) (quad 114904 122984 131446 140300)) (n (quad 149555 159220 169304 179817) (quad 190767 202164 214017 226335))))) (n (n (n (n (quad 239127 252403 266171 280441) (quad 295222 310523 326353 342722)) (n (quad 359638 377111 395150 413764) (quad 432962 452754 473148 494154))) (n (n (quad 515781 538038 560934 584478) (quad 608678 633542 659078 685293)) (n (quad 712194 739788 768081 797079) (quad 826788 857213 888359 920231)))) (n (n (n (quad 952833 986169 1020243 1055058) (quad 1090617 1126923 1163978 1201784)) (n (quad 1240343 1279656 1319724 1360548) (quad 1402128 1444464 1487556 1531404))) (quadraticTree 4 1576008 45360 756)))) (quadraticTree 7 2392488 57456 756)) (quadraticTree 8 15891624 154224 756)) (quadraticTree 9 80048808 347760 756))
theorem rank_eq_53_29 : buildWUTables 53 29 = (baseRank_53_29, tailRank_53_29) := by decide +kernel
private theorem baseStats_53_29 : tailBase 53 29 = (20034, 738738, 609336, 29559348) := by decide +kernel
private theorem plateStats_53_29 : tailPlate 53 29 = (756, 26586) := by decide +kernel
theorem groupStats_146_53_29 : statsWU 146 53 29 = (91098, 7809606, 3108420, 785431584) :=
  statsWU_of_cached (by decide) baseStats_53_29 plateStats_53_29 (by decide +kernel)
theorem groupStats_147_53_29 : statsWU 147 53 29 = (91854, 7920738, 3135006, 801767988) :=
  statsWU_of_cached (by decide) baseStats_53_29 plateStats_53_29 (by decide +kernel)
theorem groupStats_148_53_29 : statsWU 148 53 29 = (92610, 8032626, 3161592, 818327412) :=
  statsWU_of_cached (by decide) baseStats_53_29 plateStats_53_29 (by decide +kernel)

def baseRank_71_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1329 2691 4088) (quad 6808 9593 12444 16610)) (n (quad 20870 25224 30882 36660) (quad 42557 49744 57074 64545))) (n (n (quad 73289 82196 91263 101583) (quad 112083 122759 134665 146765)) (n (quad 159054 172547 186245 200142) (quad 215214 230499 245990 262624)))) (n (n (n (quad 279476 296538 314708 333098) (quad 351700 371373 391268 411375)) (n (quad 432517 453880 475457 498030) (quad 520826 543835 567804 591995))) (n (n (quad 616401 641728 667279 693044) (quad 719694 746567 773656 801591)) (n (quad 829751 858126 887311 916720) (quad 946346 976743 1007366 1038205))))) (n (n (n (n (quad 1069779 1101578 1133595 1166308) (quad 1199248 1232405 1266222 1300265)) (n (quad 1334527 1369410 1404521 1439850) (quad 1475764 1511905 1548266 1585173))) (n (n (quad 1622309 1659664 1697529 1735622) (quad 1773936 1812721 1851736 1890971)) (n (quad 1930641 1970540 2010661 2051178) (quad 2091926 2132895 2174224 2215783)))) (n (n (n (quad 2257565 2299668 2342003 2384560) (quad 2427402 2470475 2513772 2557315)) (n (quad 2601091 2645090 2689299 2733741) (quad 2778370 2823209 2868246 2913470))) (n (n (quad 2958870 3004435 3050155 3096020) (quad 3142020 3188146 3234389 3280740)) (n (quad 3327191 3373734 3420361 3467065) (quad 3513839 3560676 3607570 3654515)))))) (n (n (n (n (n (quad 3701505 3748535 3795600 3842695) (quad 3889816 3936959 3984120 4031296)) (n (quad 4078484 4125681 4172885 4220094) (quad 4267306 4314520 4361735 4408950))) (quadraticTree 4 4456165 47215 0)) (quadraticTree 5 5211605 47215 0)) (quadraticTree 6 6722485 47215 0))) (quadraticTree 8 9744245 47215 0)) (quadraticTree 9 21831285 47215 0))
def tailRank_71_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41025)) (n (quad 45120 49510 54205 59219) (quad 64563 70250 76291 82700))) (n (n (quad 89487 96666 104248 112246) (quad 120671 129537 138854 148636)) (n (quad 158894 169641 180888 192649) (quad 204934 217757 231129 245063))))) (n (n (n (n (quad 259570 274664 290355 306657) (quad 323581 341140 359345 378210)) (n (quad 397745 417964 438878 460500) (quad 482841 505915 529732 554306))) (n (n (quad 579648 605771 632686 660407) (quad 688944 718311 748519 779581)) (n (quad 811508 844314 878009 912607) (quad 948119 984558 1021935 1060264)))) (n (n (n (quad 1099555 1139822 1181076 1223330) (quad 1266595 1310885 1356210 1402584)) (n (quad 1450018 1498525 1548116 1598804) (quad 1650600 1703516 1757564 1812755))) (n (n (quad 1869100 1926610 1985295 2045165) (quad 2106230 2168499 2231981 2296685)) (n (quad 2362619 2429791 2498209 2567880) (quad 2638811 2711009 2784480 2859230)))))) (n (n (n (n (n (quad 2935265 3012590 3091210 3171130) (quad 3252354 3334886 3418730 3503889)) (n (quad 3590366 3678164 3767285 3857731) (quad 3949504 4042605 4137035 4232795))) (quadraticTree 4 4329885 98420 1330)) (quadraticTree 5 6064205 119700 1330)) (quadraticTree 6 10554285 162260 1330))) (quadraticTree 8 23620205 247380 1330)) (quadraticTree 9 130360685 587860 1330))
theorem rank_eq_71_34 : buildWUTables 71 34 = (baseRank_71_34, tailRank_71_34) := by decide +kernel
private theorem baseStats_71_34 : tailBase 71 34 = (47215, 2342795, 1929725, 125987575) := by decide +kernel
private theorem plateStats_71_34 : tailPlate 71 34 = (1330, 62685) := by decide +kernel
theorem groupStats_183_71_34 : statsWU 183 71 34 = (197505, 21429625, 9013130, 2709923545) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_184_71_34 : statsWU 184 71 34 = (198835, 21674345, 9075815, 2754952025) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_185_71_34 : statsWU 185 71 34 = (200165, 21920395, 9138500, 2800471275) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)
theorem groupStats_186_71_34 : statsWU 186 71 34 = (201495, 22167775, 9201185, 2846483955) :=
  statsWU_of_cached (by decide) baseStats_71_34 plateStats_71_34 (by decide +kernel)

def baseRank_90_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2106 4253 6446) (quad 10736 15110 19569 26117)) (n (quad 32786 39579 48448 57474) (quad 66659 77905 89341 100968))) (n (n (quad 114638 128528 142638 158770) (quad 175149 191774 210397 229291)) (n (quad 248454 269588 291014 312729) (quad 336385 360351 384623 410803)))) (n (n (n (quad 437308 464133 492830 521864) (quad 551229 582427 613971 645854)) (n (quad 679528 713554 747924 784040) (quad 820512 857331 895851 934729))) (n (n (quad 973958 1014840 1056084 1097679) (quad 1140882 1184446 1228365 1273841)) (n (quad 1319682 1365876 1413582 1461651) (quad 1510077 1559964 1610218 1660827))))) (n (n (n (n (quad 1712852 1765242 1817991 1872105) (quad 1926588 1981428 2037588 2094115)) (n (quad 2151003 2209160 2267688 2326575) (quad 2386686 2447166 2508009 2570025))) (n (n (quad 2632414 2695164 2759042 2823291) (quad 2887905 2953596 3019662 3086091)) (n (quad 3153552 3221386 3289587 3358769) (quad 3428328 3498252 3569112 3640347)))) (n (n (n (quad 3711951 3784440 3857308 3930543) (quad 4004618 4079070 4153893 4229505)) (n (quad 4305498 4381860 4458966 4536451) (quad 4614309 4692860 4771794 4851099))) (n (n (quad 4931052 5011386 5092095 5173401) (quad 5255092 5337156 5419772 5502771)) (n (quad 5586147 5670024 5754288 5838927) (quad 5924022 6009502 6095361 6181625)))))) (n (n (n (n (n (quad 6268278 6355308 6442698 6530476) (quad 6618586 6707055 6795868 6885012)) (n (quad 6974471 7064274 7154364 7244769) (quad 7335475 7426468 7517734 7609260))) (n (n (quad 7701033 7793040 7885269 7977708) (quad 8070345 8163169 8256169 8349334)) (n (quad 8442654 8536119 8629719 8723445) (quad 8817288 8911239 9005290 9099433)))) (n (n (n (quad 9193660 9287964 9382338 9476775) (quad 9571269 9665814 9760404 9855034)) (n (quad 9949699 10044394 10139115 10233858) (quad 10328619 10423395 10518183 10612980))) (n (n (quad 10707784 10802593 10897405 10992219) (quad 11087034 11181849 11276664 11371479)) (n (quad 11466294 11561109 11655924 11750739) (quad 11845554 11940369 12035184 12129999))))) (quadraticTree 6 12224814 94815 0))) (quadraticTree 8 18292974 94815 0)) (quadraticTree 9 42565614 94815 0))
def tailRank_90_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113406) (quad 122090 131254 140910 151077)) (n (quad 161767 172998 184783 197140) (quad 210081 223625 237784 252576))))) (n (n (n (n (quad 268014 284116 300894 318367) (quad 336547 355452 375095 395494)) (n (quad 416661 438615 461368 484938) (quad 509338 534586 560694 587681))) (n (n (quad 615559 644346 674055 704704) (quad 736305 768877 802432 836988)) (n (quad 872558 909160 946806 985515) (quad 1025299 1066176 1108159 1151266)))) (n (n (n (quad 1195509 1240907 1287472 1335222) (quad 1384170 1434334 1485726 1538365)) (n (quad 1592263 1647438 1703903 1761676) (quad 1820769 1881201 1942984 2006136))) (n (n (quad 2070670 2136604 2203950 2272727) (quad 2342947 2414628 2487783 2562430)) (n (quad 2638581 2716255 2795464 2876226) (quad 2958554 3042466 3127974 3215097)))))) (n (n (n (n (n (quad 3303847 3394242 3486295 3580023) (quad 3675439 3772560 3871399 3971972)) (n (quad 4074293 4178377 4284238 4391891) (quad 4501350 4612629 4725742 4840702))) (n (n (quad 4957522 5076215 5196793 5319268) (quad 5443652 5569956 5698191 5828368)) (n (quad 5960497 6094588 6230651 6368695) (quad 6508729 6650762 6794802 6940857)))) (n (n (n (quad 7088935 7239043 7391188 7545377) (quad 7701616 7859911 8020268 8182692)) (n (quad 8347188 8513761 8682415 8853154) (quad 9025982 9200902 9377917 9557030))) (n (n (quad 9738243 9921558 10106977 10294501) (quad 10484131 10675868 10869712 11065663)) (n (quad 11263721 11463886 11666158 11870537) (quad 12077023 12285616 12496316 12709123))))) (quadraticTree 6 12924037 217021 2107))) (quadraticTree 8 31061093 351869 2107)) (quadraticTree 9 189912037 891261 2107))
theorem rank_eq_90_42 : buildWUTables 90 42 = (baseRank_90_42, tailRank_90_42) := by decide +kernel
private theorem baseStats_90_42 : tailBase 90 42 = (94815, 5979666, 4915932, 408425094) := by decide +kernel
private theorem plateStats_90_42 : tailPlate 90 42 = (2107, 125818) := by decide +kernel
theorem groupStats_254_90_42 : statsWU 254 90 42 = (442470, 65776326, 25675902, 11482163924) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_255_90_42 : statsWU 255 90 42 = (444577, 66313611, 25801720, 11619171599) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_256_90_42 : statsWU 256 90 42 = (446684, 66853003, 25927538, 11757255951) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_257_90_42 : statsWU 257 90 42 = (448791, 67394502, 26053356, 11896421194) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_258_90_42 : statsWU 258 90 42 = (450898, 67938108, 26179174, 12036671542) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_259_90_42 : statsWU 259 90 42 = (453005, 68483821, 26304992, 12178011209) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_260_90_42 : statsWU 260 90 42 = (455112, 69031641, 26430810, 12320444409) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_261_90_42 : statsWU 261 90 42 = (457219, 69581568, 26556628, 12463975356) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_262_90_42 : statsWU 262 90 42 = (459326, 70133602, 26682446, 12608608264) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_263_90_42 : statsWU 263 90 42 = (461433, 70687743, 26808264, 12754347347) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_264_90_42 : statsWU 264 90 42 = (463540, 71243991, 26934082, 12901196819) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_265_90_42 : statsWU 265 90 42 = (465647, 71802346, 27059900, 13049160894) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_266_90_42 : statsWU 266 90 42 = (467754, 72362808, 27185718, 13198243786) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_267_90_42 : statsWU 267 90 42 = (469861, 72925377, 27311536, 13348449709) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_268_90_42 : statsWU 268 90 42 = (471968, 73490053, 27437354, 13499782877) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_269_90_42 : statsWU 269 90 42 = (474075, 74056836, 27563172, 13652247504) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_270_90_42 : statsWU 270 90 42 = (476182, 74625726, 27688990, 13805847804) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_271_90_42 : statsWU 271 90 42 = (478289, 75196723, 27814808, 13960587991) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_272_90_42 : statsWU 272 90 42 = (480396, 75769827, 27940626, 14116472279) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_273_90_42 : statsWU 273 90 42 = (482503, 76345038, 28066444, 14273504882) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_274_90_42 : statsWU 274 90 42 = (484610, 76922356, 28192262, 14431690014) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_275_90_42 : statsWU 275 90 42 = (486717, 77501781, 28318080, 14591031889) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_276_90_42 : statsWU 276 90 42 = (488824, 78083313, 28443898, 14751534721) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_277_90_42 : statsWU 277 90 42 = (490931, 78666952, 28569716, 14913202724) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_278_90_42 : statsWU 278 90 42 = (493038, 79252698, 28695534, 15076040112) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_279_90_42 : statsWU 279 90 42 = (495145, 79840551, 28821352, 15240051099) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_280_90_42 : statsWU 280 90 42 = (497252, 80430511, 28947170, 15405239899) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_281_90_42 : statsWU 281 90 42 = (499359, 81022578, 29072988, 15571610726) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_282_90_42 : statsWU 282 90 42 = (501466, 81616752, 29198806, 15739167794) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_283_90_42 : statsWU 283 90 42 = (503573, 82213033, 29324624, 15907915317) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_284_90_42 : statsWU 284 90 42 = (505680, 82811421, 29450442, 16077857509) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_285_90_42 : statsWU 285 90 42 = (507787, 83411916, 29576260, 16248998584) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_286_90_42 : statsWU 286 90 42 = (509894, 84014518, 29702078, 16421342756) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_287_90_42 : statsWU 287 90 42 = (512001, 84619227, 29827896, 16594894239) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_288_90_42 : statsWU 288 90 42 = (514108, 85226043, 29953714, 16769657247) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_289_90_42 : statsWU 289 90 42 = (516215, 85834966, 30079532, 16945635994) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_290_90_42 : statsWU 290 90 42 = (518322, 86445996, 30205350, 17122834694) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_291_90_42 : statsWU 291 90 42 = (520429, 87059133, 30331168, 17301257561) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_292_90_42 : statsWU 292 90 42 = (522536, 87674377, 30456986, 17480908809) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_293_90_42 : statsWU 293 90 42 = (524643, 88291728, 30582804, 17661792652) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_294_90_42 : statsWU 294 90 42 = (526750, 88911186, 30708622, 17843913304) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_295_90_42 : statsWU 295 90 42 = (528857, 89532751, 30834440, 18027274979) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_296_90_42 : statsWU 296 90 42 = (530964, 90156423, 30960258, 18211881891) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_297_90_42 : statsWU 297 90 42 = (533071, 90782202, 31086076, 18397738254) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_298_90_42 : statsWU 298 90 42 = (535178, 91410088, 31211894, 18584848282) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)
theorem groupStats_299_90_42 : statsWU 299 90 42 = (537285, 92040081, 31337712, 18773216189) :=
  statsWU_of_cached (by decide) baseStats_90_42 plateStats_90_42 (by decide +kernel)

def baseRank_91_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2161 4366 6615) (quad 11021 15512 20088 26814)) (n (quad 33663 40635 49747 59017) (quad 68445 80000 91745 103680))) (n (n (quad 117726 131991 146475 163051) (quad 179872 196938 216074 235478)) (n (quad 255150 276867 298872 321165) (quad 345475 370090 395010 421916)))) (n (n (n (quad 449141 476685 506181 536007) (quad 566163 598234 630643 663390)) (n (quad 698012 732977 768285 805425) (quad 842910 880740 920356 960317))) (n (n (quad 1000623 1042669 1085059 1127795) (quad 1172224 1216997 1262116 1308882)) (n (quad 1355991 1403447 1452503 1501902) (quad 1551648 1602948 1654590 1706580))))) (n (n (n (n (quad 1760077 1813916 1868103 1923751) (quad 1979740 2036078 2093830 2151923)) (n (quad 2210365 2270175 2330325 2390825) (quad 2452646 2514807 2577318 2641104))) (n (n (quad 2705229 2769705 2835409 2901452) (quad 2967846 3035422 3103336 3171602)) (n (quad 3241003 3310742 3380833 3452013) (quad 3523530 3595400 3668312 3741561)))) (n (n (n (quad 3815163 3889761 3964695 4039983) (quad 4116220 4192793 4269720 4347550)) (n (quad 4425715 4504235 4583611 4663322) (quad 4743388 4824264 4905474 4987040))) (n (n (quad 5069369 5152032 5235051 5318787) (quad 5402856 5487282 5572378 5657807)) (n (quad 5743593 5830003 5916745 6003845) (quad 6091522 6179531 6267898 6356796)))))) (n (n (n (n (n (quad 6446025 6535613 6625685 6716088) (quad 6806850 6898050 6989580 7081470)) (n (quad 7173751 7266362 7359333 7452649) (quad 7546295 7640256 7734518 7829067))) (n (n (quad 7923889 8018971 8114300 8209863) (quad 8305648 8401643 8497836 8594216)) (n (quad 8690772 8787493 8884369 8981390) (quad 9078546 9175828 9273227 9370734)))) (n (n (n (quad 9468341 9566040 9663823 9761683) (quad 9859613 9957606 10055656 10153757)) (n (quad 10251903 10350089 10448310 10546561) (quad 10644838 10743137 10841454 10939786))) (n (n (quad 11038130 11136483 11234843 11333208) (quad 11431576 11529946 11628317 11726688)) (n (quad 11825059 11923430 12021801 12120172) (quad 12218543 12316914 12415285 12513656))))) (quadraticTree 6 12612027 98371 0))) (quadraticTree 8 18907771 98371 0)) (quadraticTree 9 44090747 98371 0))
def tailRank_91_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105247 113494) (quad 122210 131410 141110 151325)) (n (quad 162071 173363 185217 197648) (quad 210672 224304 238560 253455))))) (n (n (n (n (quad 269005 285225 302131 319738) (quad 338062 357118 376922 397489)) (n (quad 418835 440975 463925 487700) (quad 512316 537788 564132 591363))) (n (n (quad 619497 648549 678535 709470) (quad 741370 774250 808126 843013)) (n (quad 878927 915883 953897 992984) (quad 1033160 1074440 1116840 1160375)))) (n (n (n (quad 1205061 1250913 1297947 1346178) (quad 1395622 1446294 1498210 1551385)) (n (quad 1605835 1661575 1718621 1776988) (quad 1836692 1897748 1960172 2023979))) (n (n (quad 2089185 2155805 2223855 2293350) (quad 2364306 2436738 2510662 2586093)) (n (quad 2663047 2741539 2821585 2903200) (quad 2986400 3071200 3157616 3245663)))))) (n (n (n (n (n (quad 3335357 3426713 3519747 3614474) (quad 3710910 3809070 3908970 4010625)) (n (quad 4114051 4219263 4326277 4435108) (quad 4545771 4658281 4772652 4888898))) (n (n (quad 5007033 5127070 5249022 5372902) (quad 5498722 5626494 5756230 5887941)) (n (quad 6021638 6157332 6295033 6434751) (quad 6576496 6720277 6866103 7013983)))) (n (n (n (quad 7163925 7315937 7470027 7626202) (quad 7784469 7944835 8107306 8271888)) (n (quad 8438587 8607408 8778356 8951436) (quad 9126652 9304008 9483508 9665155))) (n (n (quad 9848952 10034902 10223007 10413269) (quad 10605690 10800271 10997013 11195917)) (n (quad 11396983 11600211 11805601 12013153) (quad 12222867 12434743 12648781 12864981))))) (quadraticTree 6 13083343 220524 2162))) (quadraticTree 8 31555471 358892 2162)) (quadraticTree 9 193999503 912364 2162))
theorem rank_eq_91_45 : buildWUTables 91 45 = (baseRank_91_45, tailRank_91_45) := by decide +kernel
private theorem baseStats_91_45 : tailBase 91 45 = (98371, 6275205, 5172585, 433443165) := by decide +kernel
private theorem plateStats_91_45 : tailPlate 91 45 = (2162, 130801) := by decide +kernel
theorem groupStats_273_91_45 : statsWU 273 91 45 = (494017, 78282777, 29109168, 14642937373) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_274_91_45 : statsWU 274 91 45 = (496179, 78875165, 29239969, 14805251685) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_275_91_45 : statsWU 275 91 45 = (498341, 79469715, 29370770, 14968752935) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_276_91_45 : statsWU 276 91 45 = (500503, 80066427, 29501571, 15133445447) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_277_91_45 : statsWU 277 91 45 = (502665, 80665301, 29632372, 15299333545) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_278_91_45 : statsWU 278 91 45 = (504827, 81266337, 29763173, 15466421553) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_279_91_45 : statsWU 279 91 45 = (506989, 81869535, 29893974, 15634713795) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_280_91_45 : statsWU 280 91 45 = (509151, 82474895, 30024775, 15804214595) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_281_91_45 : statsWU 281 91 45 = (511313, 83082417, 30155576, 15974928277) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_282_91_45 : statsWU 282 91 45 = (513475, 83692101, 30286377, 16146859165) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_283_91_45 : statsWU 283 91 45 = (515637, 84303947, 30417178, 16320011583) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_284_91_45 : statsWU 284 91 45 = (517799, 84917955, 30547979, 16494389855) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_285_91_45 : statsWU 285 91 45 = (519961, 85534125, 30678780, 16669998305) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_286_91_45 : statsWU 286 91 45 = (522123, 86152457, 30809581, 16846841257) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_287_91_45 : statsWU 287 91 45 = (524285, 86772951, 30940382, 17024923035) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_288_91_45 : statsWU 288 91 45 = (526447, 87395607, 31071183, 17204247963) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_289_91_45 : statsWU 289 91 45 = (528609, 88020425, 31201984, 17384820365) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_290_91_45 : statsWU 290 91 45 = (530771, 88647405, 31332785, 17566644565) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_291_91_45 : statsWU 291 91 45 = (532933, 89276547, 31463586, 17749724887) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_292_91_45 : statsWU 292 91 45 = (535095, 89907851, 31594387, 17934065655) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_293_91_45 : statsWU 293 91 45 = (537257, 90541317, 31725188, 18119671193) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)
theorem groupStats_297_91_45 : statsWU 297 91 45 = (545905, 93096801, 32248392, 18874827525) :=
  statsWU_of_cached (by decide) baseStats_91_45 plateStats_91_45 (by decide +kernel)

end Koala7000.Anchor25QCert
