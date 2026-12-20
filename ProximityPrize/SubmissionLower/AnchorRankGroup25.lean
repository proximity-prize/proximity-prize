import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_53_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 743 1508 2301) (quad 3827 5400 7021 9367)) (n (quad 11778 14258 17449 20723) (quad 24082 28137 32289 36540))) (n (n (quad 41469 46506 51653 57457) (quad 63377 69415 76086 82878)) (n (quad 89793 97315 104961 112735) (quad 121088 129569 138180 147344)))) (n (n (n (quad 156636 166063 176012 186093) (quad 196308 207019 217859 228838)) (n (quad 240280 251855 263567 275716) (quad 287995 300416 313241 326200))) (n (n (quad 339299 352776 366384 380137) (quad 394235 408468 422844 437539)) (n (quad 452366 467341 482602 497999) (quad 513542 529345 545281 561368))))) (n (n (n (n (quad 577682 594133 610733 627534) (quad 644469 661558 678815 696210)) (n (quad 713757 731446 749271 767222) (quad 785314 803516 821843 840286))) (n (n (quad 858838 877490 896258 915110) (quad 934062 953106 972234 991439)) (n (quad 1010714 1030052 1049447 1068893) (quad 1088384 1107915 1127481 1147077)))) (n (n (n (quad 1166699 1186343 1206005 1225682) (quad 1245371 1265069 1284774 1304484)) (n (quad 1324197 1343912 1363628 1383344) (quad 1403060 1422776 1442492 1462208))) (quadraticTree 4 1481924 19716 0)))) (quadraticTree 7 1797380 19716 0)) (quadraticTree 8 4321028 19716 0)) (quadraticTree 9 9368324 19716 0))
def tailRank_53_23 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7874 9087 10432) (quad 11919 13555 15350 17311)))) (n (n (n (quad 19449 21770 24286 27003) (quad 29933 33082 36463 40081)) (n (quad 43949 48073 52465 57131) (quad 62084 67329 72879 78740))) (n (n (quad 84924 91437 98292 105494) (quad 113056 120984 129290 137980)) (n (quad 147067 156556 166460 176785) (quad 187543 198740 210389 222495))))) (n (n (n (n (quad 235071 248123 261663 275697) (quad 290238 305291 320869 336978)) (n (quad 353630 370831 388593 406922) (quad 425829 445321 465408 486097))) (n (n (quad 507398 529318 551866 575050) (quad 598878 623358 648498 674305)) (n (quad 700786 727948 755797 784339) (quad 813580 843525 874179 905547)))) (n (n (n (quad 937633 970441 1003975 1038238) (quad 1073233 1108963 1145430 1182636)) (n (quad 1220583 1259272 1298704 1338880) (quad 1379800 1421464 1463872 1507024))) (quadraticTree 4 1550920 44640 744)))) (quadraticTree 7 2354440 56544 744)) (quadraticTree 8 15639304 151776 744)) (quadraticTree 9 78778120 342240 744))
theorem rank_eq_53_23 : buildWUTables 53 23 = (baseRank_53_23, tailRank_53_23) := by
  decide +kernel
private theorem baseStats_53_23 : tailBase 53 23 = (19716, 726268, 593088, 29051464) := by decide +kernel
private theorem plateStats_53_23 : tailPlate 53 23 = (744, 25972) := by decide +kernel
theorem groupStats_162_53_23 : statsWU 162 53 23 = (101556, 9524068, 3450008, 1057330144) :=
  statsWU_of_cached (by decide) baseStats_53_23 plateStats_53_23 (by decide +kernel)
theorem groupStats_202_53_23 : statsWU 202 53 23 = (131316, 14955268, 4488888, 2052489664) :=
  statsWU_of_cached (by decide) baseStats_53_23 plateStats_53_23 (by decide +kernel)

def baseRank_54_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 782 1589 2422) (quad 4032 5690 7397 9873)) (n (quad 12417 15030 18401 21857) (quad 25399 29685 34070 38555))) (n (n (quad 43767 49089 54522 60662) (quad 66920 73297 80358 87542)) (n (quad 94850 102816 110907 119124) (quad 127971 136943 146043 155743)))) (n (n (n (quad 165569 175523 186049 196700) (quad 207481 218804 230253 241832)) (n (quad 253925 266143 278493 291327) (quad 304287 317379 330927 344600))) (n (n (quad 358407 372640 386999 401492) (quad 416383 431399 446551 462071)) (n (quad 477717 493499 509621 525868) (quad 542253 558948 575769 592728))))) (n (n (n (n (quad 609969 627335 644841 662599) (quad 680483 698507 716755 735128)) (n (quad 753643 772352 791187 810164) (quad 829307 848575 867987 887535))) (n (n (quad 907209 927027 946953 967005) (quad 987174 1007451 1027828 1048297)) (n (quad 1068850 1089480 1110180 1130943) (quad 1151763 1172634 1193550 1214506)))) (n (n (n (quad 1235497 1256518 1277565 1298634) (quad 1319721 1340823 1361937 1383060)) (n (quad 1404190 1425325 1446463 1467603) (quad 1488744 1509885 1531026 1552167))) (quadraticTree 4 1573308 21141 0)))) (quadraticTree 7 1911564 21141 0)) (quadraticTree 8 4617612 21141 0)) (quadraticTree 9 10029708 21141 0))
def tailRank_54_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11934 13582 15392 17375)))) (n (n (n (quad 19539 21894 24449 27214) (quad 30197 33409 36858 40554)) (n (quad 44506 48724 53216 57993) (quad 63063 68436 74121 80128))) (n (n (quad 86465 93143 100170 107556) (quad 115310 123442 131960 140875)) (n (quad 150195 159930 170089 180682) (quad 191717 203205 215154 227574))))) (n (n (n (n (quad 240474 253864 267752 282149) (quad 297063 312504 328481 345004)) (n (quad 362081 379723 397938 416736) (quad 436126 456118 476720 497943))) (n (n (quad 519795 542286 565425 589221) (quad 613683 638820 664640 691151)) (n (quad 718361 746277 774906 804255) (quad 834330 865137 896682 928970)))) (n (n (n (quad 962006 995795 1030341 1065648) (quad 1101720 1138560 1176171 1214556)) (n (quad 1253717 1293656 1334375 1375875) (quad 1418157 1461222 1505070 1549701))) (quadraticTree 4 1595115 46197 783)))) (quadraticTree 7 2428227 58725 783)) (quadraticTree 8 16309251 158949 783)) (quadraticTree 9 82557315 359397 783))
theorem rank_eq_54_26 : buildWUTables 54 26 = (baseRank_54_26, tailRank_54_26) := by
  decide +kernel
private theorem baseStats_54_26 : tailBase 54 26 = (21141, 794484, 654876, 32396886) := by decide +kernel
private theorem plateStats_54_26 : tailPlate 54 26 = (783, 28044) := by decide +kernel
theorem groupStats_180_54_26 : statsWU 180 54 26 = (120582, 12429081, 4216464, 1527293439) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_181_54_26 : statsWU 181 54 26 = (121365, 12570804, 4244508, 1552945302) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_182_54_26 : statsWU 182 54 26 = (122148, 12713310, 4272552, 1578881394) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_183_54_26 : statsWU 183 54 26 = (122931, 12856599, 4300596, 1605103281) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_185_54_26 : statsWU 185 54 26 = (124497, 13145526, 4356684, 1658410704) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_204_54_26 : statsWU 204 54 26 = (139374, 16046541, 4889520, 2224554939) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_209_54_26 : statsWU 209 54 26 = (143289, 16856946, 5029740, 2392316604) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)
theorem groupStats_210_54_26 : statsWU 210 54 26 = (144072, 17021376, 5057784, 2426846904) :=
  statsWU_of_cached (by decide) baseStats_54_26 plateStats_54_26 (by decide +kernel)

def baseRank_55_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 811 1648 2511) (quad 4181 5900 7668 10236)) (n (quad 12873 15579 19075 22657) (quad 26325 30770 35315 39960))) (n (n (quad 45366 50883 56511 62881) (quad 69370 75978 83306 90758)) (n (quad 98334 106605 115002 123525) (quad 132715 142031 151473 161554)))) (n (n (n (quad 171760 182093 193036 204104) (quad 215299 227076 238977 251006)) (n (quad 263588 276294 289128 302487) (quad 315969 329580 343687 357917))) (n (n (quad 372276 387103 402052 417131) (quad 432649 448289 464059 480240)) (n (quad 496542 512975 529790 546726) (quad 563793 581214 598755 616428))))) (n (n (n (n (quad 634426 652544 670794 689341) (quad 708007 726806 745873 765059)) (n (quad 784378 803937 823614 843425) (quad 863447 883587 903861 924318))) (n (n (quad 944892 965601 986464 1007444) (quad 1028559 1049800 1071158 1092624)) (n (quad 1114190 1135848 1157590 1179409) (quad 1201298 1223250 1245259 1267319)))) (n (n (n (quad 1289424 1311569 1333749 1355959) (quad 1378195 1400453 1422729 1445020)) (n (quad 1467323 1489635 1511954 1534278) (quad 1556605 1578934 1601264 1623594))) (quadraticTree 4 1645924 22330 0)))) (quadraticTree 7 2003204 22330 0)) (quadraticTree 8 4861444 22330 0)) (quadraticTree 9 10577924 22330 0))
def tailRank_55_29 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13584 15397 17383)))) (n (n (n (quad 19552 21913 24476 27250) (quad 30245 33470 36935 40649)) (n (quad 44622 48863 53382 58188) (quad 63291 68700 74425 80475))) (n (n (quad 86860 93589 100672 108118) (quad 115937 124138 132731 141725)) (n (quad 151130 160955 171210 181904) (quad 193047 204648 216717 229263))))) (n (n (n (n (quad 242296 255825 269860 284410) (quad 299485 315094 331247 347953)) (n (quad 365222 383063 401486 420500) (quad 440115 460340 481185 502659))) (n (n (quad 524772 547533 570952 595038) (quad 619801 645250 671394 698242)) (n (quad 725802 754082 783090 812833) (quad 843318 874552 906541 939291)))) (n (n (n (quad 972808 1007097 1042163 1078011) (quad 1114645 1152069 1190287 1229302)) (n (quad 1269117 1309735 1351158 1393388) (quad 1436427 1480276 1524936 1570408))) (quadraticTree 4 1616692 47096 812)))) (quadraticTree 7 2467668 60088 812)) (quadraticTree 8 16758868 164024 812)) (quadraticTree 9 85252692 371896 812))
theorem rank_eq_55_29 : buildWUTables 55 29 = (baseRank_55_29, tailRank_55_29) := by
  decide +kernel
private theorem baseStats_55_29 : tailBase 55 29 = (22330, 855036, 705222, 35520534) := by decide +kernel
private theorem plateStats_55_29 : tailPlate 55 29 = (812, 29638) := by decide +kernel
theorem groupStats_184_55_29 : statsWU 184 55 29 = (127890, 13469456, 4558162, 1691598594) :=
  statsWU_of_cached (by decide) baseStats_55_29 plateStats_55_29 (by decide +kernel)

def baseRank_73_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1399 2831 4300) (quad 7160 10087 13082 17460)) (n (quad 21934 26506 32449 38515) (quad 44706 52253 59947 67790))) (n (n (quad 76971 86320 95839 106675) (quad 117697 128907 141410 154114)) (n (quad 167021 181194 195580 210181) (quad 226018 242077 258360 275846)))) (n (n (n (quad 293560 311504 330615 349957) (quad 369533 390238 411177 432352)) (n (quad 454619 477120 499861 523653) (quad 547682 571950 597232 622749))) (n (n (quad 648509 675241 702211 729423) (quad 757570 785953 814582 844104)) (n (quad 873865 903871 934733 965832) (quad 997180 1029342 1061744 1094394))))) (n (n (n (n (quad 1127821 1161486 1195403 1230055) (quad 1264948 1300092 1335934 1372015)) (n (quad 1408351 1445343 1482577 1520065) (quad 1558172 1596519 1635124 1674306))) (n (n (quad 1713731 1753413 1793635 1834098) (quad 1874822 1916044 1957510 1999236)) (n (quad 2041423 2083852 2126545 2169657) (quad 2213014 2256634 2300636 2344881)))) (n (n (n (quad 2389393 2434245 2479343 2524707) (quad 2570374 2616285 2662466 2708908)) (n (quad 2755597 2802555 2849737 2897165) (quad 2944826 2992710 3040804 3089131))) (n (n (quad 3137645 3186369 3235291 3284400) (quad 3333685 3383135 3432740 3482490)) (n (quad 3532375 3582386 3632514 3682750) (quad 3733086 3783514 3834026 3884615)))))) (n (n (n (n (n (quad 3935274 3985996 4036775 4087605) (quad 4138480 4189395 4240345 4291325)) (n (quad 4342331 4393359 4444405 4495466) (quad 4546539 4597621 4648710 4699804))) (n (n (quad 4750901 4802000 4853100 4904200) (quad 4955300 5006400 5057500 5108600)) (n (quad 5159700 5210800 5261900 5313000) (quad 5364100 5415200 5466300 5517400)))) (quadraticTree 5 5568500 51100 0)) (quadraticTree 6 7203700 51100 0))) (quadraticTree 8 10474100 51100 0)) (quadraticTree 9 23555700 51100 0))
def tailRank_73_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33667 37211 41025)) (n (quad 45120 49510 54205 59220) (quad 64565 70255 76300 82715))) (n (n (quad 89510 96700 104295 112310) (quad 120755 129645 138990 148805)) (n (quad 159100 169890 181185 193000) (quad 205345 218235 231680 245695))))) (n (n (n (n (quad 260290 275480 291275 307690) (quad 324735 342425 360770 379785)) (n (quad 399480 419870 440965 462780) (quad 485325 508615 532660 557475))) (n (n (quad 583070 609460 636655 664670) (quad 693515 723205 753750 785165)) (n (quad 817460 850650 884745 919760) (quad 955705 992595 1030440 1069255)))) (n (n (n (quad 1109050 1149840 1191635 1234450) (quad 1278295 1323185 1369130 1416145)) (n (quad 1464240 1513430 1563725 1615139) (quad 1667683 1721370 1776211 1832219))) (n (n (quad 1889405 1947781 2007359 2068150) (quad 2130165 2193415 2257910 2323660)) (n (quad 2390675 2458964 2528536 2599400) (quad 2671564 2745036 2819824 2895935)))))) (n (n (n (n (n (quad 2973376 3052154 3132275 3213745) (quad 3296570 3380755 3466305 3553225)) (n (quad 3641519 3731191 3822245 3914684) (quad 4008511 4103729 4200340 4298346))) (n (n (quad 4397749 4498550 4600750 4704350) (quad 4809350 4915750 5023550 5132750)) (n (quad 5243350 5355350 5468750 5583550) (quad 5699750 5817350 5936350 6056750)))) (quadraticTree 5 6178550 123200 1400)) (quadraticTree 6 10815350 168000 1400))) (quadraticTree 8 24389750 257600 1400)) (quadraticTree 9 136031350 616000 1400))
theorem rank_eq_73_34 : buildWUTables 73 34 = (baseRank_73_34, tailRank_73_34) := by
  decide +kernel
private theorem baseStats_73_34 : tailBase 73 34 = (51100, 2607500, 2143890, 144202800) := by decide +kernel
private theorem plateStats_73_34 : tailPlate 73 34 = (1400, 67760) := by decide +kernel
theorem groupStats_176_73_34 : statsWU 176 73 34 = (196700, 20734700, 9190930, 2532261200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_177_73_34 : statsWU 177 73 34 = (198100, 20982500, 9258690, 2576121800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_182_73_34 : statsWU 182 73 34 = (205100, 22242500, 9597490, 2802935800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_190_73_34 : statsWU 190 73 34 = (216300, 24331300, 10139570, 3192555800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_192_73_34 : statsWU 192 73 34 = (219100, 24867500, 10275090, 3295238800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_193_73_34 : statsWU 193 73 34 = (220500, 25137700, 10342850, 3347387400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_195_73_34 : statsWU 195 73 34 = (223300, 25682300, 10478370, 3453312800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_196_73_34 : statsWU 196 73 34 = (224700, 25956700, 10546130, 3507095200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_200_73_34 : statsWU 200 73 34 = (230300, 27068300, 10817170, 3727754800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_202_73_34 : statsWU 202 73 34 = (233100, 27632500, 10952690, 3841441800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_203_73_34 : statsWU 203 73 34 = (234500, 27916700, 11020450, 3899134400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_204_73_34 : statsWU 204 73 34 = (235900, 28202300, 11088210, 3957396800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_234_73_34 : statsWU 234 73 34 = (277900, 37421300, 13121010, 5984113800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_235_73_34 : statsWU 235 73 34 = (279300, 37750300, 13188770, 6061428800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_236_73_34 : statsWU 236 73 34 = (280700, 38080700, 13256530, 6139403200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_237_73_34 : statsWU 237 73 34 = (282100, 38412500, 13324290, 6218039800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_238_73_34 : statsWU 238 73 34 = (283500, 38745700, 13392050, 6297341400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_239_73_34 : statsWU 239 73 34 = (284900, 39080300, 13459810, 6377310800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_240_73_34 : statsWU 240 73 34 = (286300, 39416300, 13527570, 6457950800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_241_73_34 : statsWU 241 73 34 = (287700, 39753700, 13595330, 6539264200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_242_73_34 : statsWU 242 73 34 = (289100, 40092500, 13663090, 6621253800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_243_73_34 : statsWU 243 73 34 = (290500, 40432700, 13730850, 6703922400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_244_73_34 : statsWU 244 73 34 = (291900, 40774300, 13798610, 6787272800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_245_73_34 : statsWU 245 73 34 = (293300, 41117300, 13866370, 6871307800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_246_73_34 : statsWU 246 73 34 = (294700, 41461700, 13934130, 6956030200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_247_73_34 : statsWU 247 73 34 = (296100, 41807500, 14001890, 7041442800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_248_73_34 : statsWU 248 73 34 = (297500, 42154700, 14069650, 7127548400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_249_73_34 : statsWU 249 73 34 = (298900, 42503300, 14137410, 7214349800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_250_73_34 : statsWU 250 73 34 = (300300, 42853300, 14205170, 7301849800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_251_73_34 : statsWU 251 73 34 = (301700, 43204700, 14272930, 7390051200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_263_73_34 : statsWU 263 73 34 = (318500, 47530700, 15086050, 8504196400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_264_73_34 : statsWU 264 73 34 = (319900, 47900300, 15153810, 8601770800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_265_73_34 : statsWU 265 73 34 = (321300, 48271300, 15221570, 8700085800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_266_73_34 : statsWU 266 73 34 = (322700, 48643700, 15289330, 8799144200) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_267_73_34 : statsWU 267 73 34 = (324100, 49017500, 15357090, 8898948800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_268_73_34 : statsWU 268 73 34 = (325500, 49392700, 15424850, 8999502400) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_269_73_34 : statsWU 269 73 34 = (326900, 49769300, 15492610, 9100807800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)
theorem groupStats_270_73_34 : statsWU 270 73 34 = (328300, 50147300, 15560370, 9202867800) :=
  statsWU_of_cached (by decide) baseStats_73_34 plateStats_73_34 (by decide +kernel)

def baseRank_74_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1443 2922 4436) (quad 7389 10411 13500 18021)) (n (quad 22641 27357 33495 39759) (quad 46145 53940 61885 69975))) (n (n (quad 79458 89112 98931 110124) (quad 121506 133070 145986 159106)) (n (quad 172422 187065 201924 216990) (quad 233355 249945 266750 284823)))) (n (n (n (quad 303127 321651 341409 361401) (quad 381615 403026 424671 446538)) (n (quad 469564 492824 516306 540909) (quad 565746 590805 616947 643323))) (n (n (quad 669921 697564 725441 753540) (quad 782646 811986 841548 872079)) (n (quad 902844 933831 965749 997901) (quad 1030275 1063542 1097043 1130766))))) (n (n (n (n (quad 1165344 1200156 1235190 1271041) (quad 1307126 1343433 1380519 1417839)) (n (quad 1455381 1493664 1532181 1570920) (quad 1610362 1650038 1689936 1730499))) (n (n (quad 1771296 1812315 1853961 1895841) (quad 1937943 1980634 2023559 2066706)) (n (quad 2110404 2154336 2198490 2243157) (quad 2288058 2333181 2378779 2424611)))) (n (n (n (quad 2470665 2517156 2563881 2610828) (quad 2658174 2705754 2753556 2801719)) (n (quad 2850116 2898735 2947677 2996853) (quad 3046251 3095934 3145851 3195990))) (n (n (quad 3246376 3296996 3347838 3398890) (quad 3450140 3501577 3553190 3604968)) (n (quad 3656901 3708979 3761192 3813531) (quad 3865987 3918551 3971215 4023971)))))) (n (n (n (n (n (quad 4076811 4129728 4182715 4235765) (quad 4288872 4342030 4395233 4448476)) (n (quad 4501754 4555062 4608396 4661752) (quad 4715126 4768515 4821916 4875326))) (n (n (quad 4928743 4982165 5035590 5089017) (quad 5142445 5195873 5249301 5302729)) (n (quad 5356157 5409585 5463013 5516441) (quad 5569869 5623297 5676725 5730153)))) (quadraticTree 5 5783581 53428 0)) (quadraticTree 6 7493277 53428 0))) (quadraticTree 8 10912669 53428 0)) (quadraticTree 9 24590237 53428 0))
def tailRank_74_37 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45146 49550 54264 59301) (quad 64674 70395 76477 82933))) (n (n (quad 89775 97016 104669 112746) (quad 121260 130224 139650 149551)) (n (quad 159940 170829 182231 194159) (quad 206625 219642 233223 247380))))) (n (n (n (n (quad 262126 277474 293436 310025) (quad 327254 345135 363681 382905)) (n (quad 402819 423436 444769 466830) (quad 489632 513188 537510 562611))) (n (n (quad 588504 615201 642715 671059) (quad 700245 730286 761195 792984)) (n (quad 825666 859254 893760 929197) (quad 965578 1002915 1041221 1080509)))) (n (n (n (quad 1120791 1162080 1204389 1247730) (quad 1292116 1337560 1384074 1431671)) (n (quad 1480364 1530165 1581087 1633143) (quad 1686345 1740706 1796239 1852956))) (n (n (quad 1910870 1969994 2030340 2091920) (quad 2154746 2218829 2284180 2350810)) (n (quad 2418729 2487947 2558474 2630319) (quad 2703491 2777999 2853851 2931055)))))) (n (n (n (n (n (quad 3009619 3089550 3170855 3253541) (quad 3337614 3423080 3509945 3598214)) (n (quad 3687892 3778984 3871494 3965426) (quad 4060784 4157571 4255790 4355444))) (n (n (quad 4456535 4559065 4663036 4768449) (quad 4875305 4983605 5093349 5204537)) (n (quad 5317169 5431245 5546765 5663729) (quad 5782137 5901989 6023285 6146025)))) (quadraticTree 5 6270209 125628 1444)) (quadraticTree 6 11006529 171836 1444))) (quadraticTree 8 24915137 264252 1444)) (quadraticTree 9 139695809 633916 1444))
theorem rank_eq_74_37 : buildWUTables 74 37 = (baseRank_74_37, tailRank_74_37) := by
  decide +kernel
private theorem baseStats_74_37 : tailBase 74 37 = (53428, 2764899, 2279829, 155034699) := by decide +kernel
private theorem plateStats_74_37 : tailPlate 74 37 = (1444, 71003) := by decide +kernel
theorem groupStats_185_74_37 : statsWU 185 74 37 = (215156, 23708675, 10232165, 3036299883) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_186_74_37 : statsWU 186 74 37 = (216600, 23977259, 10303168, 3086256507) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_187_74_37 : statsWU 187 74 37 = (218044, 24247287, 10374171, 3136751743) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_188_74_37 : statsWU 188 74 37 = (219488, 24518759, 10445174, 3187788479) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_189_74_37 : statsWU 189 74 37 = (220932, 24791675, 10516177, 3239369603) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_190_74_37 : statsWU 190 74 37 = (222376, 25066035, 10587180, 3291498003) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_191_74_37 : statsWU 191 74 37 = (223820, 25341839, 10658183, 3344176567) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_192_74_37 : statsWU 192 74 37 = (225264, 25619087, 10729186, 3397408183) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_193_74_37 : statsWU 193 74 37 = (226708, 25897779, 10800189, 3451195739) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_194_74_37 : statsWU 194 74 37 = (228152, 26177915, 10871192, 3505542123) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_195_74_37 : statsWU 195 74 37 = (229596, 26459495, 10942195, 3560450223) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_196_74_37 : statsWU 196 74 37 = (231040, 26742519, 11013198, 3615922927) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_197_74_37 : statsWU 197 74 37 = (232484, 27026987, 11084201, 3671963123) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_198_74_37 : statsWU 198 74 37 = (233928, 27312899, 11155204, 3728573699) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_201_74_37 : statsWU 201 74 37 = (238260, 28179299, 11368213, 3901856587) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_202_74_37 : statsWU 202 74 37 = (239704, 28470987, 11439216, 3960777563) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_203_74_37 : statsWU 203 74 37 = (241148, 28764119, 11510219, 4020283359) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_231_74_37 : statsWU 231 74 37 = (281580, 37558079, 13498303, 5935607847) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_232_74_37 : statsWU 232 74 37 = (283024, 37893087, 13569306, 6013329703) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_239_74_37 : statsWU 239 74 37 = (293132, 40278575, 14066327, 6576345303) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_240_74_37 : statsWU 240 74 37 = (294576, 40625135, 14137330, 6659519703) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_241_74_37 : statsWU 241 74 37 = (296020, 40973139, 14208333, 6743388667) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_242_74_37 : statsWU 242 74 37 = (297464, 41322587, 14279336, 6827955083) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_244_74_37 : statsWU 244 74 37 = (300352, 42025815, 14421342, 6999191823) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_245_74_37 : statsWU 245 74 37 = (301796, 42379595, 14492345, 7085867923) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_246_74_37 : statsWU 246 74 37 = (303240, 42734819, 14563348, 7173253027) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_247_74_37 : statsWU 247 74 37 = (304684, 43091487, 14634351, 7261350023) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_248_74_37 : statsWU 248 74 37 = (306128, 43449599, 14705354, 7350161799) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_250_74_37 : statsWU 250 74 37 = (309016, 44170155, 14847360, 7529941243) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_266_74_37 : statsWU 266 74 37 = (332120, 50142539, 15983408, 9074293467) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_267_74_37 : statsWU 267 74 37 = (333564, 50528087, 16054411, 9177234783) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)
theorem groupStats_268_74_37 : statsWU 268 74 37 = (335008, 50915079, 16125414, 9280948639) :=
  statsWU_of_cached (by decide) baseStats_74_37 plateStats_74_37 (by decide +kernel)

def baseRank_75_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1481 2998 4551) (quad 7581 10680 13848 18486)) (n (quad 23223 28059 34355 40777) (quad 47325 55320 63465 71760))) (n (n (quad 81486 91383 101451 112931) (quad 124600 136458 149706 163158)) (n (quad 176814 191835 207072 222525) (quad 239315 256330 273570 292116)))) (n (n (n (quad 310893 329901 350181 370695) (quad 391443 413426 435643 458095)) (n (quad 481743 505625 529742 555017) (quad 580525 606269 633132 660228))) (n (n (quad 687560 715973 744618 773500) (quad 803424 833580 863973 895370)) (n (quad 926998 958864 991695 1024757) (quad 1058057 1092284 1126741 1161437))))) (n (n (n (n (quad 1197021 1232835 1268888 1305791) (quad 1342923 1380295 1418478 1456890)) (n (quad 1495542 1534967 1574620 1614514) (quad 1655142 1695998 1737095 1778888))) (n (n (quad 1820908 1863170 1906089 1949235) (quad 1992623 2036630 2080863 2125339)) (n (quad 2170395 2215677 2261202 2307269) (quad 2353561 2400097 2447136 2494400)))) (n (n (n (quad 2541908 2589881 2638078 2686520) (quad 2735388 2784480 2833817 2883542)) (n (quad 2933490 2983684 3034227 3084993) (quad 3136005 3187328 3238873 3290665))) (n (n (quad 3342729 3395015 3447548 3500315) (quad 3553304 3606503 3659900 3713484)) (n (quad 3767244 3821169 3875249 3929474) (quad 3983834 4038320 4092923 4147634)))))) (n (n (n (n (n (quad 4202445 4257348 4312335 4367399) (quad 4422533 4477730 4532984 4588289)) (n (quad 4643639 4699029 4754454 4809909) (quad 4865390 4920893 4976414 5031950))) (n (n (quad 5087498 5143055 5198619 5254188) (quad 5309760 5365334 5420909 5476484)) (n (quad 5532059 5587634 5643209 5698784) (quad 5754359 5809934 5865509 5921084)))) (quadraticTree 5 5976659 55575 0)) (quadraticTree 6 7755059 55575 0))) (quadraticTree 8 11311859 55575 0)) (quadraticTree 9 25539059 55575 0))
def tailRank_75_40 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41040)) (n (quad 45147 49552 54268 59308) (quad 64685 70411 76500 82964))) (n (n (quad 89816 97069 104736 112829) (quad 121362 130347 139797 149725)) (n (quad 160144 171066 182505 194473) (quad 206983 220048 233681 247894))))) (n (n (n (n (quad 262701 278114 294146 310810) (quad 328119 346085 364722 384042)) (n (quad 404058 424783 446230 468411) (quad 491340 515029 539491 564739))) (n (n (quad 590786 617644 645327 673847) (quad 703217 733450 764559 796556)) (n (quad 829455 863268 898008 933688) (quad 970321 1007919 1046496 1086064)))) (n (n (n (quad 1126636 1168225 1210844 1254505) (quad 1299222 1345007 1391873 1439833)) (n (quad 1488900 1539086 1590405 1642869) (quad 1696491 1751284 1807261 1864434))) (n (n (quad 1922817 1982422 2043262 2105350) (quad 2168698 2233318 2299222 2366421)) (n (quad 2434926 2504748 2575897 2648383) (quad 2722216 2797405 2873959 2951887)))))) (n (n (n (n (n (quad 3031197 3111897 3193995 3277498) (quad 3362413 3448747 3536506 3625696)) (n (quad 3716323 3808392 3901908 3996876) (quad 4093300 4191184 4290532 4391347))) (n (n (quad 4493632 4597390 4702623 4809333) (quad 4917522 5027191 5138341 5250973)) (n (quad 5365087 5480683 5597761 5716321) (quad 5836363 5957887 6080893 6205381)))) (quadraticTree 5 6331351 127452 1482)) (quadraticTree 6 11144887 174876 1482))) (quadraticTree 8 25324663 269724 1482)) (quadraticTree 9 142746487 649116 1482))
theorem rank_eq_75_40 : buildWUTables 75 40 = (baseRank_75_40, tailRank_75_40) := by
  decide +kernel
private theorem baseStats_75_40 : tailBase 75 40 = (55575, 2915341, 2403557, 165699209) := by decide +kernel
private theorem plateStats_75_40 : tailPlate 75 40 = (1482, 73853) := by decide +kernel
theorem groupStats_257_75_40 : statsWU 257 75 40 = (326781, 47935537, 15918656, 8395897289) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_258_75_40 : statsWU 258 75 40 = (328263, 48317893, 15992509, 8494545137) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_259_75_40 : statsWU 259 75 40 = (329745, 48701731, 16066362, 8593959179) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_260_75_40 : statsWU 260 75 40 = (331227, 49087051, 16140215, 8694142379) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_261_75_40 : statsWU 261 75 40 = (332709, 49473853, 16214068, 8795097701) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_262_75_40 : statsWU 262 75 40 = (334191, 49862137, 16287921, 8896828109) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_263_75_40 : statsWU 263 75 40 = (335673, 50251903, 16361774, 8999336567) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_264_75_40 : statsWU 264 75 40 = (337155, 50643151, 16435627, 9102626039) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_265_75_40 : statsWU 265 75 40 = (338637, 51035881, 16509480, 9206699489) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_266_75_40 : statsWU 266 75 40 = (340119, 51430093, 16583333, 9311559881) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_267_75_40 : statsWU 267 75 40 = (341601, 51825787, 16657186, 9417210179) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_268_75_40 : statsWU 268 75 40 = (343083, 52222963, 16731039, 9523653347) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_269_75_40 : statsWU 269 75 40 = (344565, 52621621, 16804892, 9630892349) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_270_75_40 : statsWU 270 75 40 = (346047, 53021761, 16878745, 9738930149) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_271_75_40 : statsWU 271 75 40 = (347529, 53423383, 16952598, 9847769711) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_272_75_40 : statsWU 272 75 40 = (349011, 53826487, 17026451, 9957413999) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)
theorem groupStats_273_75_40 : statsWU 273 75 40 = (350493, 54231073, 17100304, 10067865977) :=
  statsWU_of_cached (by decide) baseStats_75_40 plateStats_75_40 (by decide +kernel)

def baseRank_92_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2192 4425 6706) (quad 11168 15716 20351 27159)) (n (quad 34090 41149 50366 59744) (quad 69285 80969 92847 104922))) (n (n (quad 119121 133545 148197 164951) (quad 181958 199221 218561 238179)) (n (quad 258078 280026 302274 324825) (quad 349394 374282 399492 426686)))) (n (n (n (quad 454215 482082 511896 542058) (quad 572571 604991 637769 670908)) (n (quad 705911 741279 777015 814569) (quad 852493 890790 930859 971301))) (n (n (quad 1012122 1054666 1097588 1140891) (quad 1185871 1231229 1276974 1324344)) (n (quad 1372097 1420236 1469954 1520052) (quad 1570542 1622557 1674957 1727747))))) (n (n (n (n (quad 1782016 1836667 1891714 1948186) (quad 2005045 2062298 2120930 2179946)) (n (quad 2239362 2300103 2361233 2422761) (quad 2485568 2548761 2612358 2677180))) (n (n (quad 2742393 2808008 2874802 2941984) (quad 3009574 3078289 3147397 3216911)) (n (quad 3287504 3358487 3429882 3502302) (quad 3575117 3648342 3722546 3797142)))) (n (n (n (quad 3872154 3948091 4024425 4101173) (quad 4178800 4256821 4335262 4414528)) (n (quad 4494193 4574276 4655138 4736396) (quad 4818078 4900485 4983293 5066523))) (n (n (quad 5150432 5234739 5319474 5404834) (quad 5490597 5576786 5663554 5750722)) (n (quad 5838322 5926447 6014977 6103937) (quad 6193376 6283217 6373494 6464196)))))) (n (n (n (n (n (quad 6555305 6646848 6738770 6831097) (quad 6923813 7016906 7110359 7204200)) (n (quad 7298373 7392905 7487781 7582988) (quad 7678510 7774376 7870529 7966997))) (n (n (quad 8063766 8160822 8258151 8355740) (quad 8453576 8551646 8649938 8748440)) (n (quad 8847140 8946027 9045090 9144318) (quad 9243701 9343229 9442892 9542681)))) (n (n (n (quad 9642587 9742601 9842715 9942921) (quad 10043211 10143578 10244015 10344515)) (n (quad 10445072 10545680 10646333 10747026) (quad 10847754 10948512 11049296 11150102))) (n (n (quad 11250926 11351765 11452616 11553476) (quad 11654343 11755215 11856090 11956967)) (n (quad 12057845 12158723 12259601 12360479) (quad 12461357 12562235 12663113 12763991))))) (quadraticTree 6 12864869 100878 0))) (quadraticTree 8 19321061 100878 0)) (quadraticTree 9 45145829 100878 0))
def tailRank_92_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113406) (quad 122090 131254 140910 151077)) (n (quad 161767 172999 184785 197145) (quad 210090 223640 237807 252610))))) (n (n (n (n (quad 268061 284180 300978 318475) (quad 336683 355621 375301 395743)) (n (quad 416958 438966 461779 485416) (quad 509889 535218 561414 588497))) (n (n (quad 616479 645379 675209 705989) (quad 737730 770452 804167 838894)) (n (quad 874645 911440 949290 988215) (quad 1028227 1069345 1111581 1154955)))) (n (n (n (quad 1199478 1245170 1292043 1340116) (quad 1389401 1439918 1491678 1544701)) (n (quad 1598999 1654591 1711489 1769713) (quad 1829274 1890192 1952479 2016154))) (n (n (quad 2081229 2147724 2215650 2285027) (quad 2355867 2428189 2502005 2577335)) (n (quad 2654190 2732590 2812547 2894080) (quad 2977201 3061930 3148278 3236265)))))) (n (n (n (n (n (quad 3325903 3417211 3510201 3604892) (quad 3701296 3799431 3899310 4000950)) (n (quad 4104364 4209569 4316578 4425407) (quad 4536070 4648582 4762957 4879210))) (n (n (quad 4997355 5117406 5239377 5363281) (quad 5489131 5616940 5746720 5878483)) (n (quad 6012241 6148005 6285786 6425595) (quad 6567442 6711337 6857290 7005310)))) (n (n (n (quad 7155406 7307587 7461861 7618236) (quad 7776720 7937320 8100043 8264896)) (n (quad 8431885 8601016 8772295 8945727) (quad 9121317 9299070 9478990 9661081))) (n (n (quad 9845347 10031791 10220416 10411225) (quad 10604220 10799403 10996776 11196340)) (n (quad 11398096 11602045 11808187 12016522) (quad 12227050 12439771 12654685 12871792))))) (quadraticTree 6 13091092 221493 2193))) (quadraticTree 8 31687732 361845 2193)) (quadraticTree 9 195899572 923253 2193))
theorem rank_eq_92_42 : buildWUTables 92 42 = (baseRank_92_42, tailRank_92_42) := by
  decide +kernel
private theorem baseStats_92_42 : tailBase 92 42 = (100878, 6503707, 5336730, 454138867) := by decide +kernel
private theorem plateStats_92_42 : tailPlate 92 42 = (2193, 133687) := by decide +kernel
theorem groupStats_325_92_42 : statsWU 325 92 42 = (614040, 113497984, 36619488, 25103961064) :=
  statsWU_of_cached (by decide) baseStats_92_42 plateStats_92_42 (by decide +kernel)
theorem groupStats_326_92_42 : statsWU 326 92 42 = (616233, 114212902, 36753175, 25337024332) :=
  statsWU_of_cached (by decide) baseStats_92_42 plateStats_92_42 (by decide +kernel)

def baseRank_93_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2253 4550 6893) (quad 11483 16160 20925 27929)) (n (quad 35060 42318 51804 61454) (quad 71267 83294 95519 107940))) (n (n (quad 122558 137405 152478 169728) (quad 187235 204995 224909 245105)) (n (quad 265578 288179 311084 334287) (quad 359589 385214 411155 439163)))) (n (n (n (quad 467510 496188 526898 557960) (quad 589365 622764 656525 690638)) (n (quad 726704 763139 799932 838634) (quad 877709 917145 958443 1000116))) (n (n (quad 1042151 1086001 1130226 1174815) (quad 1221169 1267900 1314994 1363806)) (n (quad 1412994 1462547 1513768 1565367) (quad 1617330 1670914 1724875 1779202))))) (n (n (n (n (quad 1835100 1891377 1948019 2006185) (quad 2064729 2123640 2184025 2244790)) (n (quad 2305921 2368479 2431416 2494721) (quad 2559403 2624466 2689896 2756656))) (n (n (quad 2823796 2891305 2960094 3029265) (quad 3098804 3169576 3240729 3312252)) (n (quad 3384958 3458047 3531505 3606099) (quad 3681075 3756422 3832855 3909672)))) (n (n (n (quad 3986859 4065085 4143694 4222675) (quad 4302645 4383000 4463726 4545394)) (n (quad 4627446 4709871 4793188 4876891) (quad 4960966 5045886 5131191 5216870))) (n (n (quad 5303344 5390205 5477439 5565421) (quad 5653789 5742532 5831973 5921802)) (n (quad 6012005 6102859 6194100 6285717) (quad 6377935 6470542 6563524 6657060)))))) (n (n (n (n (n (quad 6750984 6845285 6940090 7035285) (quad 7130856 7226884 7323301 7420096)) (n (quad 7517298 7614891 7712861 7811191) (quad 7909912 8008963 8108374 8208130))) (n (n (quad 8308216 8408617 8509319 8610308) (quad 8711570 8813092 8914861 9016864)) (n (quad 9119089 9221524 9324157 9426977) (quad 9529973 9633134 9736450 9839911)))) (n (n (n (quad 9943507 10047229 10151068 10255015) (quad 10359062 10463201 10567424 10671724)) (n (quad 10776094 10880527 10985017 11089558) (quad 11194144 11298770 11403431 11508122))) (n (n (quad 11612839 11717578 11822335 11927107) (quad 12031891 12136684 12241484 12346289)) (n (quad 12451097 12555907 12660718 12765529) (quad 12870340 12975151 13079962 13184773))))) (quadraticTree 6 13289584 104811 0))) (quadraticTree 8 19997488 104811 0)) (quadraticTree 9 46829104 104811 0))
def tailRank_93_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83163))) (n (n (quad 90097 97453 105248 113496) (quad 122215 131419 141125 151348)) (n (quad 162105 173410 185281 197732) (quad 210780 224440 238729 253661))))) (n (n (n (n (quad 269254 285522 302482 320149) (quad 338540 357669 377554 398209)) (n (quad 419651 441895 464958 488854) (quad 513601 539213 565707 593098))) (n (n (quad 621403 650636 680815 711954) (quad 744070 777178 811295 846435)) (n (quad 882616 919852 958160 997555) (quad 1038054 1079671 1122424 1166327)))) (n (n (n (quad 1211397 1257649 1305100 1353764) (quad 1403659 1454799 1507201 1560880)) (n (quad 1615853 1672134 1729741 1788688) (quad 1848992 1910668 1973733 2038201))) (n (n (quad 2104090 2171414 2240190 2310433) (quad 2382160 2455385 2530126 2606397)) (n (quad 2684215 2763595 2844554 2927106) (quad 3011269 3097057 3184487 3273574)))))) (n (n (n (n (n (quad 3364335 3456784 3550939 3646814) (quad 3744426 3843790 3944923 4047839)) (n (quad 4152556 4259088 4367452 4477663) (quad 4589737 4703689 4819535 4937290))) (n (n (quad 5056969 5178587 5302158 5427696) (quad 5555215 5684728 5816248 5949788)) (n (quad 6085360 6222976 6362648 6504387) (quad 6648204 6794110 6942115 7092229)))) (n (n (n (quad 7244462 7398823 7555321 7713965) (quad 7874763 8037723 8202853 8370160)) (n (quad 8539651 8711333 8885212 9061294) (quad 9239585 9420090 9602814 9787762))) (n (n (quad 9974938 10164346 10355990 10549873) (quad 10745998 10944368 11144985 11347851)) (n (quad 11552968 11760337 11969959 12181835) (quad 12395965 12612349 12830987 13051879))))) (quadraticTree 6 13275025 225400 2254))) (quadraticTree 8 32244689 369656 2254)) (quadraticTree 9 200447185 946680 2254))
theorem rank_eq_93_45 : buildWUTables 93 45 = (baseRank_93_45, tailRank_93_45) := by
  decide +kernel
private theorem baseStats_93_45 : tailBase 93 45 = (104811, 6834128, 5629894, 482493494) := by decide +kernel
private theorem plateStats_93_45 : tailPlate 93 45 = (2254, 139311) := by decide +kernel
theorem groupStats_265_93_45 : statsWU 265 93 45 = (494753, 76633746, 29730697, 13949140464) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_266_93_45 : statsWU 266 93 45 = (497007, 77233310, 29870008, 14108624488) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_267_93_45 : statsWU 267 93 45 = (499261, 77835128, 30009319, 14269309894) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_268_93_45 : statsWU 268 93 45 = (501515, 78439200, 30148630, 14431201190) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_269_93_45 : statsWU 269 93 45 = (503769, 79045526, 30287941, 14594302884) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_271_93_45 : statsWU 271 93 45 = (508277, 80264940, 30566563, 14924155498) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_272_93_45 : statsWU 272 93 45 = (510531, 80878028, 30705874, 15090915434) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_273_93_45 : statsWU 273 93 45 = (512785, 81493370, 30845185, 15258903800) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_274_93_45 : statsWU 274 93 45 = (515039, 82110966, 30984496, 15428125104) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_275_93_45 : statsWU 275 93 45 = (517293, 82730816, 31123807, 15598583854) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_276_93_45 : statsWU 276 93 45 = (519547, 83352920, 31263118, 15770284558) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_277_93_45 : statsWU 277 93 45 = (521801, 83977278, 31402429, 15943231724) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_278_93_45 : statsWU 278 93 45 = (524055, 84603890, 31541740, 16117429860) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_279_93_45 : statsWU 279 93 45 = (526309, 85232756, 31681051, 16292883474) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_280_93_45 : statsWU 280 93 45 = (528563, 85863876, 31820362, 16469597074) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_281_93_45 : statsWU 281 93 45 = (530817, 86497250, 31959673, 16647575168) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_282_93_45 : statsWU 282 93 45 = (533071, 87132878, 32098984, 16826822264) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_283_93_45 : statsWU 283 93 45 = (535325, 87770760, 32238295, 17007342870) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_284_93_45 : statsWU 284 93 45 = (537579, 88410896, 32377606, 17189141494) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_285_93_45 : statsWU 285 93 45 = (539833, 89053286, 32516917, 17372222644) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_286_93_45 : statsWU 286 93 45 = (542087, 89697930, 32656228, 17556590828) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_287_93_45 : statsWU 287 93 45 = (544341, 90344828, 32795539, 17742250554) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_288_93_45 : statsWU 288 93 45 = (546595, 90993980, 32934850, 17929206330) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_297_93_45 : statsWU 297 93 45 = (566881, 96937778, 34188649, 19670874384) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_325_93_45 : statsWU 325 93 45 = (629993, 116597166, 38089357, 25798891804) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_326_93_45 : statsWU 326 93 45 = (632247, 117331970, 38228668, 26038437908) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)
theorem groupStats_327_93_45 : statsWU 327 93 45 = (634501, 118069028, 38367979, 26279455874) :=
  statsWU_of_cached (by decide) baseStats_93_45 plateStats_93_45 (by decide +kernel)

def baseRank_112_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3239 6530 9878) (quad 16456 23140 29931 39944)) (n (quad 50111 60435 73968 87702) (quad 101639 118770 136146 153768))) (n (n (quad 174566 195650 217020 241545) (quad 266394 291566 319869 348531)) (n (quad 377550 409673 442187 475089) (quad 511065 547461 584273 624126)))) (n (n (n (quad 664425 705165 748910 793124) (quad 837801 885444 933576 982190)) (n (quad 1033728 1085772 1138314 1193735) (quad 1249676 1306128 1365411 1425225))) (n (n (quad 1485560 1548675 1612329 1676511) (quad 1743419 1810871 1878855 1949509)) (n (quad 2020710 2092447 2166796 2241696) (quad 2317133 2395126 2473670 2552755))))) (n (n (n (n (quad 2634335 2716470 2799144 2884257) (quad 2969923 3056132 3144718 3233861)) (n (quad 3323545 3415550 3508110 3601215) (quad 3696579 3792502 3888968 3987637))) (n (n (quad 4086863 4186636 4288550 4391025) (quad 4494045 4599150 4704814 4811027)) (n (quad 4919263 5028062 5137408 5248721) (quad 5360595 5473020 5587350 5702245)))) (n (n (n (quad 5817689 5934982 6052838 6171247) (quad 6291443 6412206 6533520 6656565)) (n (quad 6780175 6904340 7030174 7156577) (quad 7283533 7412102 7541238 7670931))) (n (n (quad 7802175 7933990 8066360 8200225) (quad 8334659 8469652 8606078 8743077)) (n (quad 8880633 9019566 9159070 9299135) (quad 9440515 9582470 9724984 9868757)))))) (n (n (n (n (n (quad 10013103 10158012 10304118 10450801) (quad 10598045 10746430 10895390 11044915)) (n (quad 11195519 11346702 11498448 11651217) (quad 11804563 11958476 12113350 12268805))) (n (n (quad 12424825 12581750 12739254 12897327) (quad 13056243 13215742 13375808 13536661)) (n (quad 13698095 13860100 14022830 14186145) (quad 14350029 14514582 14679718 14845427)))) (n (n (n (quad 15011743 15178646 15346120 15514145) (quad 15682756 15851882 16021558 16191765)) (n (quad 16362486 16533702 16705449 16877655) (quad 17050356 17223534 17397171 17571250))) (n (n (quad 17745754 17920666 18095970 18271650) (quad 18447690 18624075 18800790 18977820)) (n (quad 19155151 19332769 19510660 19688811) (quad 19867209 20045841 20224695 20403759))))) (n (n (n (n (quad 20583021 20762470 20942095 21121885) (quad 21301830 21481920 21662145 21842496)) (n (quad 22022964 22203540 22384216 22564984) (quad 22745836 22926765 23107764 23288826))) (n (n (quad 23469945 23651115 23832330 24013585) (quad 24194875 24376195 24557541 24738909)) (n (quad 24920295 25101696 25283109 25464531) (quad 25645960 25827394 26008831 26190270)))) (quadraticTree 5 26371710 181440 0)))) (quadraticTree 8 32177790 181440 0)) (quadraticTree 9 78626430 181440 0))
def tailRank_112_53 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151524)) (n (quad 162352 173747 185729 198315) (quad 211525 225376 239889 255080))))) (n (n (n (n (quad 270971 287578 304923 323022) (quad 341897 361564 382045 403356)) (n (quad 425519 448550 472471 497298) (quad 523053 549752 577417 606064))) (n (n (quad 635715 666386 698099 730870) (quad 764721 799668 835733 872932)) (n (quad 911287 950814 991535 1033466) (quad 1076629 1121040 1166721 1213688)))) (n (n (n (quad 1261963 1311562 1362507 1414814) (quad 1468505 1523596 1580109 1638060)) (n (quad 1697471 1758358 1820743 1884642) (quad 1950077 2017064 2085625 2155776))) (n (n (quad 2227539 2300930 2375971 2452678) (quad 2531073 2611172 2692997 2776564)) (n (quad 2861895 2949006 3037919 3128650) (quad 3221221 3315648 3411953 3510152)))))) (n (n (n (n (n (quad 3610267 3712314 3816315 3922286) (quad 4030249 4140220 4252221 4366268)) (n (quad 4482383 4600582 4720887 4843314) (quad 4967885 5094616 5223529 5354640))) (n (n (quad 5487971 5623538 5761363 5901462) (quad 6043857 6188564 6335605 6484996)) (n (quad 6636759 6790910 6947471 7106458) (quad 7267893 7431792 7598177 7767064)))) (n (n (n (quad 7938475 8112426 8288939 8468030) (quad 8649720 8834026 9020968 9210563)) (n (quad 9402831 9597789 9795456 9995850) (quad 10198989 10404891 10613574 10825055))) (n (n (quad 11039351 11256479 11476455 11699295) (quad 11925015 12153630 12385155 12619605)) (n (quad 12856994 13097336 13340645 13586934) (quad 13836216 14088504 14343810 14602146))))) (n (n (n (n (quad 14863524 15127955 15395450 15666020) (quad 15939675 16216425 16496280 16779249)) (n (quad 17065341 17354565 17646929 17942441) (quad 18241109 18542940 18847941 19156119))) (n (n (quad 19467480 19782030 20099775 20420720) (quad 20744870 21072230 21402804 21736596)) (n (quad 22073610 22413849 22757316 23104014) (quad 23453945 23807111 24163514 24523155)))) (quadraticTree 5 24886035 366120 3240)))) (quadraticTree 8 38208915 469800 3240)) (quadraticTree 9 264231315 1299240 3240))
theorem rank_eq_112_53 : buildWUTables 112 53 = (baseRank_112_53, tailRank_112_53) := by
  decide +kernel
private theorem baseStats_112_53 : tailBase 112 53 = (181440, 14270850, 11740860, 1214833950) := by decide +kernel
private theorem plateStats_112_53 : tailPlate 112 53 = (3240, 241065) := by decide +kernel
theorem groupStats_302_112_53 : statsWU 302 112 53 = (800280, 142370730, 57784275, 29612782710) :=
  statsWU_of_cached (by decide) baseStats_112_53 plateStats_112_53 (by decide +kernel)
theorem groupStats_375_112_53 : statsWU 375 112 53 = (1036800, 222551010, 75382020, 56898912510) :=
  statsWU_of_cached (by decide) baseStats_112_53 plateStats_112_53 (by decide +kernel)

def baseRank_113_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 3305 6665 10080) (quad 16796 23619 30549 40773)) (n (quad 51153 61689 75509 89531) (quad 103755 121250 138990 156975))) (n (n (quad 178215 199740 221550 246596) (quad 271964 297654 326558 355818)) (n (quad 385434 418239 451431 485010) (quad 521750 558905 596475 637175)))) (n (n (n (quad 678315 719895 764571 809709) (quad 855309 903968 953108 1002729)) (n (quad 1055369 1108506 1162140 1218750) (quad 1275870 1333500 1394060 1455140))) (n (n (quad 1516740 1581221 1646229 1711764) (quad 1780128 1849023 1918449 1990649)) (n (quad 2063381 2136645 2212626 2289138) (quad 2366183 2445887 2526122 2606890))))) (n (n (n (n (quad 2690260 2774160 2858594 2945572) (quad 3033080 3121122 3211651 3302709)) (n (quad 3394302 3488324 3582875 3677961) (quad 3775419 3873405 3971927 4072763))) (n (n (quad 4174127 4276027 4380184 4484868) (quad 4590089 4697509 4805456 4913940)) (n (quad 5024566 5135718 5247408 5361182) (quad 5475482 5590320 5707185 5824575)))) (n (n (n (quad 5942504 6062402 6182825 6303787) (quad 6426661 6550059 6673997 6799789)) (n (quad 6926105 7052961 7181614 7310790) (quad 7440507 7571963 7703942 7836462))) (n (n (quad 7970664 8105388 8240654 8377544) (quad 8514956 8652910 8792431 8932473)) (n (quad 9073058 9215152 9357767 9500925) (quad 9645535 9790665 9936339 10083407)))))) (n (n (n (n (n (quad 10230995 10379127 10528596 10678584) (quad 10829117 10980929 11133260 11286136)) (n (quad 11440234 11594850 11750012 11906338) (quad 12063182 12220572 12379069 12538083))) (n (n (quad 12697644 12858254 13019381 13181055) (quad 13343721 13506903 13670633 13835297)) (n (quad 14000477 14166205 14332810 14499930) (quad 14667599 14836087 15005090 15174642)))) (n (n (n (quad 15344956 15515784 15687162 15859244) (quad 16031840 16204986 16378779 16553085)) (n (quad 16727942 16903388 17079347 17255857) (quad 17432899 17610454 17788504 17967031))) (n (n (quad 18146017 18325445 18505298 18685559) (quad 18866212 19047241 19228630 19410364)) (n (quad 19592428 19774807 19957487 20140454) (quad 20323694 20507194 20690941 20874922))))) (n (n (n (n (quad 21059125 21243538 21428149 21612947) (quad 21797921 21983060 22168354 22353793)) (n (quad 22539367 22725067 22910884 23096809) (quad 23282834 23468951 23655152 23841430))) (n (n (quad 24027778 24214189 24400657 24587176) (quad 24773740 24960344 25146983 25333652)) (n (quad 25520347 25707064 25893799 26080549) (quad 26267311 26454082 26640860 26827643)))) (n (n (n (quad 27014429 27201217 27388006 27574795) (quad 27761584 27948373 28135162 28321951)) (n (quad 28508740 28695529 28882318 29069107) (quad 29255896 29442685 29629474 29816263))) (quadraticTree 4 30003052 186789 0))))) (quadraticTree 8 32991676 186789 0)) (quadraticTree 9 80809660 186789 0))
def tailRank_113_56 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185744 198342) (quad 211567 225439 239977 255200))))) (n (n (n (n (quad 271127 287778 305171 323326) (quad 342262 361998 382553 403947)) (n (quad 426198 449326 473350 498289) (quad 524162 550989 578788 607579))) (n (n (quad 637381 668213 700094 733044) (quad 767081 802225 838495 875910)) (n (quad 914489 954252 995217 1037404) (quad 1080832 1125520 1171487 1218753)))) (n (n (n (quad 1267336 1317256 1368532 1421183) (quad 1475228 1530687 1587578 1645921)) (n (quad 1705735 1767039 1829852 1894194) (quad 1960083 2027539 2096581 2167228))) (n (n (quad 2239499 2313414 2388991 2466250) (quad 2545210 2625890 2708309 2792487)) (n (quad 2878442 2966194 3055762 3147165) (quad 3240422 3335553 3432576 3531511)))))) (n (n (n (n (n (quad 3632377 3735193 3839978 3946752) (quad 4055533 4166341 4279195 4394114)) (n (quad 4511117 4630224 4751453 4874824) (quad 5000356 5128068 5257979 5390109))) (n (n (quad 5524476 5661100 5800000 5941195) (quad 6084704 6230547 6378742 6529309)) (n (quad 6682267 6837635 6995432 7155678) (quad 7318391 7483591 7651297 7821528)))) (n (n (n (quad 7994303 8169642 8347563 8528086) (quad 8711230 8897014 9085457 9276579)) (n (quad 9470398 9666934 9866206 10068233) (quad 10273034 10480628 10691033 10904267))) (n (n (quad 11120348 11339293 11561119 11785843) (quad 12013481 12244049 12477563 12714038)) (n (quad 12953489 13195931 13441378 13689844) (quad 13941343 14195888 14453492 14714168))))) (n (n (n (n (quad 14977928 15244784 15514748 15787831) (quad 16064044 16343398 16625903 16911569)) (n (quad 17200406 17492423 17787629 18086033) (quad 18387643 18692467 19000513 19311788))) (n (n (quad 19626299 19944053 20265056 20589314) (quad 20916833 21247618 21581674 21919006)) (n (quad 22259618 22603514 22950698 23301173) (quad 23654942 24012008 24372373 24736039)))) (n (n (n (quad 25103008 25473281 25846859 26223743) (quad 26603933 26987429 27374231 27764339)) (n (quad 28157753 28554473 28954499 29357831) (quad 29764469 30174413 30587663 31004219))) (quadraticTree 4 31424081 423168 3306))))) (quadraticTree 8 38591489 476064 3306)) (quadraticTree 9 268371713 1322400 3306))
theorem rank_eq_113_56 : buildWUTables 113 56 = (baseRank_113_56, tailRank_113_56) := by
  decide +kernel
private theorem baseStats_113_56 : tailBase 113 56 = (186789, 14826308, 12218976, 1273519688) := by decide +kernel
private theorem plateStats_113_56 : tailPlate 113 56 = (3306, 248501) := by decide +kernel
theorem groupStats_260_113_56 : statsWU 260 113 56 = (676077, 106078520, 48997124, 19185130148) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_262_113_56 : statsWU 262 113 56 = (682689, 107807558, 49494126, 19637275238) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_263_113_56 : statsWU 263 113 56 = (685995, 108677036, 49742627, 19865947952) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_322_113_56 : statsWU 322 113 56 = (881049, 165827858, 64404186, 36667704458) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_344_113_56 : statsWU 344 113 56 = (953781, 190083980, 69871208, 44760048608) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_347_113_56 : statsWU 347 113 56 = (963699, 193515608, 70616711, 45947398508) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)
theorem groupStats_364_113_56 : statsWU 364 113 56 = (1019901, 213523520, 74841228, 53071564028) :=
  statsWU_of_cached (by decide) baseStats_113_56 plateStats_113_56 (by decide +kernel)

def baseRank_131_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 4401 8862 13391) (quad 22309 31352 40521 54071)) (n (quad 67802 81720 100003 118525) (quad 137288 160401 183805 207504))) (n (n (quad 235533 263904 292620 325644) (quad 359058 392864 430953 469477)) (n (quad 508437 551652 595344 639513) (quad 687906 736815 786239 839853)))) (n (n (n (quad 894019 948735 1007604 1067058) (quad 1127094 1191243 1256007 1321382)) (n (quad 1390827 1460914 1531638 1606386) (quad 1681800 1757874 1837923 1918659))) (n (n (quad 2000075 2085414 2171458 2258199) (quad 2348808 2440137 2532177 2628027)) (n (quad 2724609 2821913 2922966 3024760) (quad 3127284 3233493 3340449 3448141))))) (n (n (n (n (quad 3559452 3671516 3784320 3900678) (quad 4017792 4135652 4256997 4379104)) (n (quad 4501958 4628232 4755268 4883057) (quad 5014194 5146099 5278755 5414694))) (n (n (quad 5551398 5688859 5829529 5970970) (quad 6113165 6258504 6404611 6551478)) (n (quad 6701415 6852126 7003594 7158067) (quad 7313311 7469318 7628256 7787971)))) (n (n (n (quad 7948446 8111787 8275902 8440783) (quad 8608456 8776909 8946125 9118068)) (n (quad 9290788 9464277 9640419 9817344) (quad 9995035 10175314 10356373 10538204))) (n (n (quad 10722549 10907680 11093580 11281929) (quad 11471061 11660968 11853250 12046321)) (n (quad 12240164 12436317 12633256 12830973) (quad 13030926 13231671 13433191 13636882)))))) (n (n (n (n (n (quad 13841362 14046623 14253981 14462134) (quad 14671065 14882028 15093783 15306322)) (n (quad 15520819 15736114 15952190 16170159) (quad 16388923 16608474 16829844 17052015))) (n (n (quad 17274970 17499679 17725186 17951483) (quad 18179460 18408241 18637809 18868992)) (n (quad 19100976 19333753 19568071 19803196) (quad 20039111 20276502 20514697 20753688)))) (n (n (n (quad 20994081 21235284 21477280 21720613) (quad 21964753 22209692 22455894 22702909)) (n (quad 22950720 23199729 23449548 23700169) (quad 23951914 24204475 24457835 24712254))) (n (n (quad 24967486 25223523 25480545 25738386) (quad 25997029 26256592 26516971 26778158)) (n (quad 27040191 27303046 27566706 27831147) (quad 28096408 28362409 28629189 28896725))))) (n (n (n (n (quad 29164999 29433988 29703732 29974150) (quad 30245282 30517106 30789603 31062751)) (n (quad 31336591 31611041 31886142 32161873) (quad 32438214 32715145 32992646 33270698))) (n (n (quad 33549282 33828379 34107971 34388040) (quad 34668568 34949538 35230933 35512736)) (n (quad 35794931 36077502 36360433 36643709) (quad 36927315 37211236 37495458 37779967)))) (n (n (n (quad 38064749 38349791 38635080 38920603) (quad 39206348 39492303 39778456 40064796)) (n (quad 40351312 40637993 40924829 41211810) (quad 41498926 41786168 42073527 42360994))) (n (n (quad 42648561 42936220 43223963 43511783) (quad 43799673 44087626 44375636 44663697)) (n (quad 44951803 45239949 45528130 45816341) (quad 46104578 46392837 46681114 46969406))))))) (n (n (n (n (n (n (quad 47257710 47546023 47834343 48122668) (quad 48410996 48699326 48987657 49275988)) (n (quad 49564319 49852650 50140981 50429312) (quad 50717643 51005974 51294305 51582636))) (quadraticTree 4 51870967 288331 0)) (quadraticTree 5 56484263 288331 0)) (quadraticTree 6 65710855 288331 0)) (quadraticTree 7 84164039 288331 0))) (quadraticTree 9 121070407 288331 0))
def tailRank_131_61 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97461 105264 113526) (quad 122265 131499 141246 151525)) (n (quad 162355 173755 185745 198345) (quad 211575 225456 240009 255254))))) (n (n (n (n (quad 271213 287906 305355 323580) (quad 342604 362446 383130 404675)) (n (quad 427105 450439 474702 499912) (quad 526095 553269 581460 610686))) (n (n (quad 640974 672341 704814 738411) (quad 773158 809073 846183 884505)) (n (quad 924066 964884 1006985 1050387) (quad 1095117 1141192 1188639 1237476)))) (n (n (n (quad 1287729 1339416 1392564 1447190) (quad 1503321 1560975 1620178 1680948)) (n (quad 1743312 1807287 1872900 1940169) (quad 2009120 2079771 2152149 2226271))) (n (n (quad 2302164 2379846 2459343 2540673) (quad 2623863 2708930 2795901 2884794)) (n (quad 2975635 3068442 3163242 3260052) (quad 3358899 3459801 3562784 3667866)))))) (n (n (n (n (n (quad 3775074 3884425 3995946 4109655) (quad 4225578 4343733 4464147 4586837)) (n (quad 4711830 4839144 4968805 5100831) (quad 5235249 5372076 5511339 5653056))) (n (n (quad 5797253 5943948 6093168 6244930) (quad 6399261 6556179 6715710 6877872)) (n (quad 7042692 7210187 7380384 7553301) (quad 7728964 7907391 8088609 8272635)))) (n (n (n (quad 8459496 8649210 8841803 9037293) (quad 9235707 9437062 9641385 9848694)) (n (quad 10059015 10272366 10488774 10708256) (quad 10930839 11156541 11385388 11617398))) (n (n (quad 11852598 12091005 12332646 12577539) (quad 12825710 13077177 13331967 13590097)) (n (quad 13851594 14116476 14384769 14656491) (quad 14931668 15210318 15492466 15778131))))) (n (n (n (n (quad 16067337 16360103 16656453 16956406) (quad 17259985 17567210 17878103 18192684)) (n (quad 18510975 18832996 19158768 19488312) (quad 19821648 20158796 20499776 20844607))) (n (n (quad 21193308 21545898 21902395 22262817) (quad 22627182 22995507 23367809 23744105)) (n (quad 24124411 24508743 24897117 25289548) (quad 25686051 26086641 26491332 26900138)))) (n (n (n (quad 27313073 27730150 28151382 28576782) (quad 29006362 29440134 29878110 30320301)) (n (quad 30766718 31217372 31672273 32131431) (quad 32594856 33062557 33534543 34010823))) (n (n (quad 34491405 34976297 35465507 35959042) (quad 36456909 36959115 37465666 37976568)) (n (quad 38491827 39011448 39535436 40063796) (quad 40596532 41133648 41675148 42221035))))))) (n (n (n (n (n (n (quad 42771312 43325982 43885047 44448509) (quad 45016370 45588631 46165293 46746357)) (n (quad 47331823 47921691 48515961 49114633) (quad 49717707 50325183 50937061 51553341))) (quadraticTree 4 52174023 625084 4402)) (quadraticTree 5 62703607 695516 4402)) (quadraticTree 6 87143511 836380 4402)) (quadraticTree 7 149546263 1118108 4402))) (quadraticTree 9 328443543 1681564 4402))
theorem rank_eq_131_61 : buildWUTables 131 61 = (baseRank_131_61, tailRank_131_61) := by
  decide +kernel
private theorem baseStats_131_61 : tailBase 131 61 = (288331, 26555065, 21820125, 2646273305) := by decide +kernel
private theorem plateStats_131_61 : tailPlate 131 61 = (4402, 382881) := by decide +kernel
theorem groupStats_351_131_61 : statsWU 351 131 61 = (1261173, 261009987, 106436826, 63109376447) :=
  statsWU_of_cached (by decide) baseStats_131_61 plateStats_131_61 (by decide +kernel)

end Koala7000.Anchor25QCert
