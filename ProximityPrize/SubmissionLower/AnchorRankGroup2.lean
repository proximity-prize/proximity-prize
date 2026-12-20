import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_59_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 909 1842 2807) (quad 4669 6584 8553 11411)) (n (quad 14342 17352 21235 25213) (quad 29288 34221 39265 44424))) (n (n (quad 50421 56544 62796 69864) (quad 77070 84416 92553 100837)) (n (quad 109269 118464 127812 137314) (quad 147549 157943 168495 179751)))) (n (n (n (quad 191169 202751 215004 227425) (quad 240011 253239 266635 280202)) (n (quad 294375 308722 323238 338331) (quad 353595 369034 385012 401167))) (n (n (quad 417494 434331 451342 468531) (quad 486192 504033 522049 540508)) (n (quad 559144 577961 597183 616588) (quad 636171 656130 676269 696592))))) (n (n (n (n (quad 717253 738100 759128 780465) (quad 801985 823692 845670 867837)) (n (quad 890188 912781 935560 958529) (quad 981702 1005067 1028619 1052346))) (n (n (quad 1076263 1100338 1124586 1148996) (quad 1173562 1198273 1223145 1248145)) (n (quad 1273289 1298567 1323972 1349494) (quad 1375150 1400906 1426779 1452760)))) (n (n (n (quad 1478841 1505014 1531271 1557605) (quad 1584009 1610476 1637000 1663575)) (n (quad 1690195 1716855 1743550 1770275) (quad 1797026 1823799 1850590 1877396))) (n (n (quad 1904214 1931041 1957875 1984714) (quad 2011556 2038400 2065245 2092090)) (n (quad 2118935 2145780 2172625 2199470) (quad 2226315 2253160 2280005 2306850)))))) (quadraticTree 7 2333695 26845 0)) (quadraticTree 8 5769855 26845 0)) (quadraticTree 9 12642175 26845 0))
def tailRank_59_25 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10439) (quad 11932 13577 15384 17361)))) (n (n (n (quad 19519 21865 24411 27164) (quad 30136 33334 36771 40453)) (n (quad 44394 48600 53085 57855) (quad 62925 68300 73995 80016))) (n (n (quad 86377 93084 100152 107586) (quad 115401 123603 132206 141216)) (n (quad 150648 160507 170808 181557) (quad 192768 204447 216609 229259))))) (n (n (n (n (quad 242412 256074 270259 284973) (quad 300231 316038 332409 349350)) (n (quad 366875 384990 403710 423040) (quad 442995 463581 484812 506694))) (n (n (quad 529241 552459 576361 600954) (quad 626250 652256 678984 706441)) (n (quad 734638 763583 793286 823755) (quad 855000 887029 919851 953475)))) (n (n (n (quad 987909 1023161 1059239 1096150) (quad 1133901 1172499 1211950 1252260)) (n (quad 1293435 1335480 1378400 1422200) (quad 1466884 1512456 1558920 1606279))) (n (n (quad 1654536 1703694 1753755 1804721) (quad 1856594 1909375 1963065 2017665)) (n (quad 2073175 2129595 2186925 2245165) (quad 2304315 2364375 2425345 2487225)))))) (quadraticTree 7 2550015 63700 910)) (quadraticTree 8 18100095 180180 910)) (quadraticTree 9 93928575 413140 910))
theorem rank_eq_59_25 : buildWUTables 59 25 = (baseRank_59_25, tailRank_59_25) := by decide +kernel
private theorem baseStats_59_25 : tailBase 59 25 = (26845, 1102465, 897195, 49151375) := by decide +kernel
private theorem plateStats_59_25 : tailPlate 59 25 = (910, 35295) := by decide +kernel
theorem groupStats_164_59_25 : statsWU 164 59 25 = (123305, 11857755, 4638465, 1338676885) :=
  statsWU_of_cached (by decide) baseStats_59_25 plateStats_59_25 (by decide +kernel)
theorem groupStats_165_59_25 : statsWU 165 59 25 = (124215, 12007905, 4673760, 1363451635) :=
  statsWU_of_cached (by decide) baseStats_59_25 plateStats_59_25 (by decide +kernel)

def baseRank_79_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1627 3289 4992) (quad 8312 11705 15172 20248)) (n (quad 25428 30716 37599 44617) (quad 51772 60507 69404 78465))) (n (n (quad 89088 99897 110894 123432) (quad 136177 149131 163602 178298)) (n (quad 193221 209634 226287 243182) (quad 261537 280144 299005 319293)))) (n (n (n (quad 339842 360654 382857 405327) (quad 428066 452157 476519 501154)) (n (quad 527102 553323 579822 607592) (quad 635639 663965 693523 723357))) (n (n (quad 753475 784780 816365 848232) (quad 881247 914539 948118 982799)) (n (quad 1017761 1053008 1089318 1125906) (quad 1162784 1200679 1238856 1277321))))) (n (n (n (n (quad 1316764 1356486 1396501 1437448) (quad 1478678 1520199 1562613 1605307)) (n (quad 1648297 1692134 1736255 1780670) (quad 1825893 1871397 1917200 1963765))) (n (n (quad 2010615 2057762 2105632 2153784) (quad 2202238 2251369 2300786 2350503)) (n (quad 2400858 2451496 2502439 2553974) (quad 2605796 2657921 2710599 2763561)))) (n (n (n (quad 2816831 2870608 2924673 2979044) (quad 3033883 3089007 3144442 3200299)) (n (quad 3256445 3312900 3369738 3426862) (quad 3484300 3542075 3600140 3658517))) (n (n (quad 3717192 3776155 3835391 3894924) (quad 3954706 4014760 4075073 4135634)) (n (quad 4196429 4257483 4318747 4380245) (quad 4441965 4503895 4566023 4628338)))))) (n (n (n (n (n (quad 4690829 4753485 4816296 4879252) (quad 4942343 5005560 5068894 5132336)) (n (quad 5195878 5259512 5323230 5387025) (quad 5450890 5514818 5578803 5642839))) (n (n (quad 5706920 5771041 5835197 5899383) (quad 5963595 6027829 6092081 6156348)) (n (quad 6220627 6284915 6349210 6413510) (quad 6477813 6542118 6606424 6670730)))) (quadraticTree 5 6735036 64306 0)) (quadraticTree 6 8792828 64306 0))) (quadraticTree 8 12908412 64306 0)) (quadraticTree 9 29370748 64306 0))
def tailRank_79_36 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37218 41038)) (n (quad 45142 49544 54255 59290) (quad 64660 70380 76461 82919))) (n (n (quad 89764 97013 104676 112770) (quad 121305 130298 139759 149705)) (n (quad 160146 171099 182574 194588) (quad 207151 220280 233985 248283))))) (n (n (n (n (quad 263184 278705 294856 311654) (quad 329109 347238 366051 385565)) (n (quad 405790 426743 448434 470880) (quad 494091 518084 542869 568463))) (n (n (quad 594876 622125 650220 679178) (quad 709009 739730 771351 803889)) (n (quad 837354 871763 907126 943460) (quad 980775 1019088 1058409 1098755)))) (n (n (n (quad 1140136 1182569 1226064 1270638) (quad 1316301 1363070 1410955 1459973)) (n (quad 1510134 1561455 1613946 1667624) (quad 1722499 1778588 1835901 1894455))) (n (n (quad 1954260 2015332 2077682 2141325) (quad 2206272 2272538 2340134 2409074)) (n (quad 2479370 2551035 2624081 2698521) (quad 2774367 2851631 2930325 3010460)))))) (n (n (n (n (n (quad 3092047 3175097 3259620 3345626) (quad 3433125 3522126 3612638 3704670)) (n (quad 3798230 3893326 3989966 4088157) (quad 4187906 4289220 4392105 4496567))) (n (n (quad 4602612 4710245 4819471 4930295) (quad 5042721 5156753 5272395 5389650)) (n (quad 5508521 5629011 5751122 5874856) (quad 6000215 6127200 6255812 6386052)))) (quadraticTree 5 6517920 133496 1628)) (quadraticTree 6 11597280 185592 1628))) (quadraticTree 8 26757216 289784 1628)) (quadraticTree 9 154079840 706552 1628))
theorem rank_eq_79_36 : buildWUTables 79 36 = (baseRank_79_36, tailRank_79_36) := by decide +kernel
private theorem baseStats_79_36 : tailBase 79 36 = (64306, 3553924, 2916266, 212835766) := by decide +kernel
private theorem plateStats_79_36 : tailPlate 79 36 = (1628, 85174) := by decide +kernel
theorem groupStats_207_79_36 : statsWU 207 79 36 = (274318, 33585640, 13903712, 4798587794) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_272_79_36 : statsWU 272 79 36 = (380138, 58982440, 19440022, 10931068434) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_273_79_36 : statsWU 273 79 36 = (381766, 59426884, 19525196, 11052401646) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_274_79_36 : statsWU 274 79 36 = (383394, 59872956, 19610370, 11174625374) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_275_79_36 : statsWU 275 79 36 = (385022, 60320656, 19695544, 11297742874) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_276_79_36 : statsWU 276 79 36 = (386650, 60769984, 19780718, 11421757402) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_277_79_36 : statsWU 277 79 36 = (388278, 61220940, 19865892, 11546672214) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_278_79_36 : statsWU 278 79 36 = (389906, 61673524, 19951066, 11672490566) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_279_79_36 : statsWU 279 79 36 = (391534, 62127736, 20036240, 11799215714) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_280_79_36 : statsWU 280 79 36 = (393162, 62583576, 20121414, 11926850914) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_281_79_36 : statsWU 281 79 36 = (394790, 63041044, 20206588, 12055399422) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_282_79_36 : statsWU 282 79 36 = (396418, 63500140, 20291762, 12184864494) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)
theorem groupStats_283_79_36 : statsWU 283 79 36 = (398046, 63960864, 20376936, 12315249386) :=
  statsWU_of_cached (by decide) baseStats_79_36 plateStats_79_36 (by decide +kernel)

def baseRank_80_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1679 3396 5152) (quad 8582 12086 15665 20910)) (n (quad 26262 31722 38837 46089) (quad 53479 62510 71705 81065))) (n (n (quad 92049 103221 114582 127547) (quad 140721 154105 169070 184262)) (n (quad 199682 216657 233874 251334) (quad 270320 289560 309055 330044)))) (n (n (n (quad 351296 372812 395787 419031) (quad 442545 467480 492687 518167)) (n (quad 545027 572160 599567 628313) (quad 657331 686625 717215 748078))) (n (n (quad 779217 811611 844277 877221) (quad 911377 945806 980513 1016391)) (n (quad 1052541 1088971 1126529 1164360) (quad 1202471 1241669 1281139 1320891))))) (n (n (n (n (quad 1361687 1402756 1444107 1486461) (quad 1529087 1571997 1615867 1660010)) (n (quad 1704437 1749783 1795401 1841305) (quad 1888085 1935138 1982477 2030651))) (n (n (quad 2079097 2127831 2177357 2227156) (quad 2277243 2328081 2379191 2430591)) (n (quad 2482699 2535080 2587751 2641089) (quad 2694699 2748601 2803127 2857926)))) (n (n (n (quad 2913017 2968691 3024637 3080877) (quad 3137657 3194710 3252057 3309903)) (n (quad 3368021 3426435 3485305 3544448) (quad 3603887 3663741 3723867 3784291))) (n (n (quad 3845087 3906156 3967523 4029221) (quad 4091191 4153461 4216019 4278850)) (n (quad 4341981 4405359 4469010 4532921) (quad 4597079 4661471 4726085 4790909)))))) (n (n (n (n (n (quad 4855931 4921140 4986525 5052075) (quad 5117780 5183630 5249615 5315726)) (n (quad 5381954 5448290 5514726 5581254) (quad 5647866 5714555 5781314 5848136))) (n (n (quad 5915015 5981945 6048920 6115935) (quad 6182985 6250065 6317171 6384299)) (n (quad 6451445 6518606 6585779 6652961) (quad 6720150 6787344 6854541 6921740)))) (quadraticTree 5 6988940 67200 0)) (quadraticTree 6 9139340 67200 0))) (quadraticTree 8 13440140 67200 0)) (quadraticTree 9 30643340 67200 0))
def tailRank_80_39 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49559 54282 59332) (quad 64724 70470 76585 83082))) (n (n (quad 89975 97277 105003 113165) (quad 121778 130855 140410 150456)) (n (quad 161008 172078 183681 195830) (quad 208539 221821 235691 250161))))) (n (n (n (n (quad 265246 280959 297314 314324) (quad 332004 350366 369425 389194)) (n (quad 409687 430917 452899 475645) (quad 499170 523487 548610 574552))) (n (n (quad 601328 628950 657433 686790) (quad 717035 748181 780243 813233)) (n (quad 847166 882055 917914 954756) (quad 992596 1031446 1071321 1112234)))) (n (n (n (quad 1154199 1197229 1241339 1286541) (quad 1332850 1380279 1428842 1478552)) (n (quad 1529424 1581470 1634705 1689142) (quad 1744795 1801677 1859803 1919185))) (n (n (quad 1979838 2041775 2105010 2169556) (quad 2235428 2302638 2371201 2441130)) (n (quad 2512439 2585141 2659250 2734779) (quad 2811741 2890149 2970015 3051351)))))) (n (n (n (n (n (quad 3134169 3218480 3304295 3391625) (quad 3480480 3570870 3662805 3756294)) (n (quad 3851346 3947970 4046174 4145966) (quad 4247354 4350345 4454946 4561164))) (n (n (quad 4669005 4778475 4889580 5002325) (quad 5116715 5232755 5350449 5469801)) (n (quad 5590815 5713494 5837841 5963859) (quad 6091550 6220916 6351959 6484680)))) (quadraticTree 5 6619080 136080 1680)) (quadraticTree 6 11806920 189840 1680))) (quadraticTree 8 27343560 297360 1680)) (quadraticTree 9 158302920 727440 1680))
theorem rank_eq_80_39 : buildWUTables 80 39 = (baseRank_80_39, tailRank_80_39) := by decide +kernel
private theorem baseStats_80_39 : tailBase 80 39 = (67200, 3763060, 3101320, 228267340) := by decide +kernel
private theorem plateStats_80_39 : tailPlate 80 39 = (1680, 89300) := by decide +kernel
theorem groupStats_241_80_39 : statsWU 241 80 39 = (339360, 47444740, 17567920, 7834368220) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_242_80_39 : statsWU 242 80 39 = (341040, 47851300, 17657220, 7932755740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_247_80_39 : statsWU 247 80 39 = (349440, 49909300, 18103720, 8436982540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_248_80_39 : statsWU 248 80 39 = (351120, 50325940, 18193020, 8540309260) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_249_80_39 : statsWU 249 80 39 = (352800, 50744260, 18282320, 8644470940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_250_80_39 : statsWU 250 80 39 = (354480, 51164260, 18371620, 8749470940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_251_80_39 : statsWU 251 80 39 = (356160, 51585940, 18460920, 8855312620) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_252_80_39 : statsWU 252 80 39 = (357840, 52009300, 18550220, 8961999340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_253_80_39 : statsWU 253 80 39 = (359520, 52434340, 18639520, 9069534460) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_254_80_39 : statsWU 254 80 39 = (361200, 52861060, 18728820, 9177921340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_258_80_39 : statsWU 258 80 39 = (367920, 54584740, 19086020, 9620053660) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_259_80_39 : statsWU 259 80 39 = (369600, 55019860, 19175320, 9732749740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_260_80_39 : statsWU 260 80 39 = (371280, 55456660, 19264620, 9846317740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_261_80_39 : statsWU 261 80 39 = (372960, 55895140, 19353920, 9960761020) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_262_80_39 : statsWU 262 80 39 = (374640, 56335300, 19443220, 10076082940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_263_80_39 : statsWU 263 80 39 = (376320, 56777140, 19532520, 10192286860) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_264_80_39 : statsWU 264 80 39 = (378000, 57220660, 19621820, 10309376140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_265_80_39 : statsWU 265 80 39 = (379680, 57665860, 19711120, 10427354140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_266_80_39 : statsWU 266 80 39 = (381360, 58112740, 19800420, 10546224220) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_267_80_39 : statsWU 267 80 39 = (383040, 58561300, 19889720, 10665989740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_268_80_39 : statsWU 268 80 39 = (384720, 59011540, 19979020, 10786654060) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_269_80_39 : statsWU 269 80 39 = (386400, 59463460, 20068320, 10908220540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_270_80_39 : statsWU 270 80 39 = (388080, 59917060, 20157620, 11030692540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_271_80_39 : statsWU 271 80 39 = (389760, 60372340, 20246920, 11154073420) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_272_80_39 : statsWU 272 80 39 = (391440, 60829300, 20336220, 11278366540) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_273_80_39 : statsWU 273 80 39 = (393120, 61287940, 20425520, 11403575260) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_274_80_39 : statsWU 274 80 39 = (394800, 61748260, 20514820, 11529702940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_275_80_39 : statsWU 275 80 39 = (396480, 62210260, 20604120, 11656752940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_276_80_39 : statsWU 276 80 39 = (398160, 62673940, 20693420, 11784728620) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_277_80_39 : statsWU 277 80 39 = (399840, 63139300, 20782720, 11913633340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_278_80_39 : statsWU 278 80 39 = (401520, 63606340, 20872020, 12043470460) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_279_80_39 : statsWU 279 80 39 = (403200, 64075060, 20961320, 12174243340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_280_80_39 : statsWU 280 80 39 = (404880, 64545460, 21050620, 12305955340) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_283_80_39 : statsWU 283 80 39 = (409920, 65966740, 21318520, 12706759660) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_284_80_39 : statsWU 284 80 39 = (411600, 66443860, 21407820, 12842261740) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_287_80_39 : statsWU 287 80 39 = (416640, 67885300, 21675720, 13254516940) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_289_80_39 : statsWU 289 80 39 = (420000, 68854660, 21854320, 13534178140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)
theorem groupStats_290_80_39 : statsWU 290 80 39 = (421680, 69341860, 21943620, 13675466140) :=
  statsWU_of_cached (by decide) baseStats_80_39 plateStats_80_39 (by decide +kernel)

def baseRank_81_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1721 3481 5280) (quad 8796 12387 16053 21429)) (n (quad 26913 32505 39797 47227) (quad 54795 64050 73470 83055))) (n (n (quad 94311 105756 117390 130676) (quad 144172 157878 173214 188778)) (n (quad 204570 221967 239607 257490) (quad 276950 296665 316635 338151)))) (n (n (n (quad 359931 381975 405531 429357) (quad 453453 479024 504868 530985)) (n (quad 558537 586362 614461 643953) (quad 673718 703757 735148 766811))) (n (n (quad 798749 831997 865517 899312) (quad 934376 969711 1005322 1042160)) (n (quad 1079269 1116654 1155225 1194066) (quad 1233184 1273446 1313978 1354787))))) (n (n (n (n (quad 1396699 1438880 1481339 1524859) (quad 1568648 1612715 1657802 1703157)) (n (quad 1748791 1795403 1842283 1889442) (quad 1937538 1985901 2034544 2084082))) (n (n (quad 2133887 2183972 2234911 2286116) (quad 2337602 2389900 2442464 2495309)) (n (quad 2548925 2602806 2656969 2711861) (quad 2767018 2822457 2878584 2934975)))) (n (n (n (quad 2991649 3048969 3106553 3164420) (quad 3222892 3281627 3340646 3400228)) (n (quad 3460073 3520202 3580853 3641766) (quad 3702964 3764642 3826582 3888807))) (n (n (quad 3951471 4014396 4077607 4141215) (quad 4205084 4269239 4333750 4398521)) (n (quad 4463579 4528951 4594583 4660502) (quad 4726694 4793146 4859845 4926778)))))) (n (n (n (n (n (quad 4993933 5061298 5128861 5196611) (quad 5264537 5332628 5400874 5469265)) (n (quad 5537791 5606443 5675212 5744089) (quad 5813066 5882135 5951288 6020518))) (n (n (quad 6089818 6159181 6228601 6298072) (quad 6367588 6437144 6506735 6576356)) (n (quad 6646003 6715672 6785359 6855061) (quad 6924775 6994498 7064228 7133963)))) (n (n (n (quad 7203701 7273441 7343182 7412923) (quad 7482664 7552405 7622146 7691887)) (n (quad 7761628 7831369 7901110 7970851) (quad 8040592 8110333 8180074 8249815))) (quadraticTree 4 8319556 69741 0))) (quadraticTree 6 9435412 69741 0))) (quadraticTree 8 13898836 69741 0)) (quadraticTree 9 31752532 69741 0))
def tailRank_81_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54284 59337) (quad 64732 70483 76604 83109))) (n (n (quad 90011 97325 105064 113242) (quad 121873 130971 140549 150622)) (n (quad 161203 172306 183945 196134) (quad 208886 222216 236137 250663))))) (n (n (n (n (quad 265808 281586 298010 315095) (quad 332854 351301 370450 390315)) (n (quad 410909 432247 454342 477208) (quad 500859 525309 550571 576660))) (n (n (quad 603589 631372 660023 689556) (quad 719984 751322 783583 816781)) (n (quad 850930 886044 922136 959221) (quad 997312 1036423 1076568 1117761)))) (n (n (n (quad 1160015 1203345 1247764 1293286) (quad 1339925 1387695 1436609 1486682)) (n (quad 1537927 1590358 1643989 1698834) (quad 1754906 1812220 1870789 1930627))) (n (n (quad 1991748 2054166 2117894 2182947) (quad 2249338 2317081 2386190 2456679)) (n (quad 2528561 2601851 2676562 2752708) (quad 2830303 2909360 2989892 3071912)))))) (n (n (n (n (n (quad 3155432 3240464 3327020 3415111) (quad 3504748 3595942 3688703 3783041)) (n (quad 3878966 3976487 4075613 4176353) (quad 4278715 4382707 4488337 4595612))) (n (n (quad 4704539 4815125 4927376 5041298) (quad 5156897 5274178 5393146 5513806)) (n (quad 5636162 5760218 5885978 6013445) (quad 6142622 6273512 6406117 6540439)))) (n (n (n (quad 6676480 6814241 6953723 7094927) (quad 7237853 7382501 7528871 7676963)) (n (quad 7826777 7978313 8131571 8286551) (quad 8443253 8601677 8761823 8923691))) (quadraticTree 4 9087281 165312 1722))) (quadraticTree 6 11938913 192864 1722))) (quadraticTree 8 27753761 303072 1722)) (quadraticTree 9 161546273 743904 1722))
theorem rank_eq_81_42 : buildWUTables 81 42 = (baseRank_81_42, tailRank_81_42) := by decide +kernel
private theorem baseStats_81_42 : tailBase 81 42 = (69741, 3954860, 3260320, 242928280) := by decide +kernel
private theorem plateStats_81_42 : tailPlate 81 42 = (1722, 92701) := by decide +kernel
theorem groupStats_240_81_42 : statsWU 240 81 42 = (345261, 48175820, 18092480, 7928145400) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_242_81_42 : statsWU 242 81 42 = (348705, 49007546, 18277882, 8129008090) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_243_81_42 : statsWU 243 81 42 = (350427, 49425992, 18370583, 8230690468) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_244_81_42 : statsWU 244 81 42 = (352149, 49846160, 18463284, 8333211460) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_254_81_42 : statsWU 254 81 42 = (369369, 54142550, 19390294, 9405302830) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_255_81_42 : statsWU 255 81 42 = (371091, 54581660, 19482995, 9517275880) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_256_81_42 : statsWU 256 81 42 = (372813, 55022492, 19575696, 9630128872) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_257_81_42 : statsWU 257 81 42 = (374535, 55465046, 19668397, 9743865250) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_258_81_42 : statsWU 258 81 42 = (376257, 55909322, 19761098, 9858488458) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_259_81_42 : statsWU 259 81 42 = (377979, 56355320, 19853799, 9974001940) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_260_81_42 : statsWU 260 81 42 = (379701, 56803040, 19946500, 10090409140) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_261_81_42 : statsWU 261 81 42 = (381423, 57252482, 20039201, 10207713502) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_262_81_42 : statsWU 262 81 42 = (383145, 57703646, 20131902, 10325918470) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_263_81_42 : statsWU 263 81 42 = (384867, 58156532, 20224603, 10445027488) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_264_81_42 : statsWU 264 81 42 = (386589, 58611140, 20317304, 10565044000) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_265_81_42 : statsWU 265 81 42 = (388311, 59067470, 20410005, 10685971450) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_266_81_42 : statsWU 266 81 42 = (390033, 59525522, 20502706, 10807813282) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_267_81_42 : statsWU 267 81 42 = (391755, 59985296, 20595407, 10930572940) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_268_81_42 : statsWU 268 81 42 = (393477, 60446792, 20688108, 11054253868) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_269_81_42 : statsWU 269 81 42 = (395199, 60910010, 20780809, 11178859510) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_270_81_42 : statsWU 270 81 42 = (396921, 61374950, 20873510, 11304393310) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_271_81_42 : statsWU 271 81 42 = (398643, 61841612, 20966211, 11430858712) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_272_81_42 : statsWU 272 81 42 = (400365, 62309996, 21058912, 11558259160) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_273_81_42 : statsWU 273 81 42 = (402087, 62780102, 21151613, 11686598098) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_274_81_42 : statsWU 274 81 42 = (403809, 63251930, 21244314, 11815878970) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_275_81_42 : statsWU 275 81 42 = (405531, 63725480, 21337015, 11946105220) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_276_81_42 : statsWU 276 81 42 = (407253, 64200752, 21429716, 12077280292) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_277_81_42 : statsWU 277 81 42 = (408975, 64677746, 21522417, 12209407630) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_278_81_42 : statsWU 278 81 42 = (410697, 65156462, 21615118, 12342490678) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_282_81_42 : statsWU 282 81 42 = (417585, 67088546, 21985922, 12884448850) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_287_81_42 : statsWU 287 81 42 = (426195, 69542396, 22449427, 13583813320) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_288_81_42 : statsWU 288 81 42 = (427917, 70038332, 22542128, 13726642888) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)
theorem groupStats_289_81_42 : statsWU 289 81 42 = (429639, 70535990, 22634829, 13870466050) :=
  statsWU_of_cached (by decide) baseStats_81_42 plateStats_81_42 (by decide +kernel)

def baseRank_99_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2543 5132 7771) (quad 12945 18212 23573 31461)) (n (quad 39484 47644 58319 69169) (quad 80196 93723 107462 121415))) (n (n (quad 137850 154531 171460 190850) (quad 210517 230463 252846 275534)) (n (quad 298529 323934 349669 375736) (quad 404183 432982 462135 493635)))) (n (n (n (quad 525506 557750 592305 627247) (quad 662578 700181 738184 776589)) (n (quad 817224 858269 899726 943368) (quad 987427 1031905 1078520 1125556))) (n (n (quad 1173015 1222561 1272530 1322926) (quad 1375357 1428214 1481499 1536769)) (n (quad 1592464 1648591 1706648 1765133) (quad 1824049 1884845 1946067 2007724))))) (n (n (n (n (quad 2071206 2135117 2199462 2265582) (quad 2332129 2399114 2467819 2536954)) (n (quad 2606526 2677768 2749438 2821549) (quad 2895275 2969432 3044029 3120191))) (n (n (quad 3196782 3273817 3352362 3431339) (quad 3510759 3591639 3672949 3754706)) (n (quad 3837868 3921463 4005504 4090900) (quad 4176727 4263004 4350581 4438592)))) (n (n (n (quad 4527052 4616762 4706904 4797499) (quad 4889289 4981514 5074191 5168013)) (n (quad 5262268 5356979 5452780 5549017) (quad 5645709 5743441 5841607 5940232))) (n (n (quad 6039842 6139889 6240394 6341834) (quad 6443709 6546046 6649263 6752918)) (n (quad 6857034 6961980 7067362 7173209) (quad 7279831 7386892 7494417 7602667)))))) (n (n (n (n (n (quad 7711354 7820509 7930334 8040599) (quad 8151331 8262683 8374473 8486734)) (n (quad 8599560 8712827 8826564 8940816) (quad 9055507 9170672 9286297 9402364))) (n (n (quad 9518904 9635854 9753245 9871060) (quad 9989284 10107900 10226940 10346340)) (n (quad 10466132 10586300 10706828 10827701) (quad 10948904 11070422 11192241 11314347)))) (n (n (n (quad 11436726 11559365 11682251 11805371) (quad 11928713 12052265 12176015 12299952)) (n (quad 12424065 12548343 12672776 12797354) (quad 12922067 13046906 13171862 13296926))) (n (n (quad 13422090 13547346 13672686 13798103) (quad 13923590 14049140 14174747 14300405)) (n (quad 14426108 14551851 14677629 14803437) (quad 14929271 15055127 15181001 15306890))))) (n (n (n (n (quad 15432791 15558701 15684618 15810540) (quad 15936465 16062392 16188320 16314248)) (n (quad 16440176 16566104 16692032 16817960) (quad 16943888 17069816 17195744 17321672))) (quadraticTree 4 17447600 125928 0)) (quadraticTree 5 19462448 125928 0)))) (quadraticTree 8 23492144 125928 0)) (quadraticTree 9 55729712 125928 0))
def tailRank_99_47 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76636 83164))) (n (n (quad 90100 97460 105261 113518) (quad 122249 131469 141196 151445)) (n (quad 162235 173580 185500 198009) (quad 211126 224866 239248 254286))))) (n (n (n (n (quad 270000 286404 303517 321354) (quad 339934 359271 379385 400290)) (n (quad 422005 444545 467929 492171) (quad 517291 543303 570226 598075))) (n (n (quad 626869 656622 687354 719079) (quad 751816 785580 820390 856260)) (n (quad 893210 931254 970411 1010696) (quad 1052128 1094721 1138495 1183464)))) (n (n (n (quad 1229647 1277059 1325719 1375641) (quad 1426845 1479345 1533160 1588305)) (n (quad 1644799 1702656 1761896 1822533) (quad 1884586 1948070 2013004 2079402))) (n (n (quad 2147284 2216664 2287561 2359990) (quad 2433970 2509515 2586645 2665374)) (n (quad 2745721 2827701 2911333 2996631) (quad 3083615 3172299 3262702 3354839)))))) (n (n (n (n (n (quad 3448729 3544386 3641830 3741075) (quad 3842140 3945040 4049794 4156416)) (n (quad 4264926 4375338 4487671 4601940) (quad 4718164 4836357 4956539 5078724))) (n (n (quad 5202931 5329175 5457474 5587843) (quad 5720300 5854860 5991540 6130356)) (n (quad 6271324 6414460 6559780 6707299) (quad 6857032 7008994 7163199 7319661)))) (n (n (n (quad 7478394 7639411 7802725 7968349) (quad 8136295 8306575 8479201 8654184)) (n (quad 8831535 9011265 9193384 9377902) (quad 9564829 9754174 9945946 10140154))) (n (n (quad 10336806 10535910 10737474 10941505) (quad 11148010 11356996 11568469 11782435)) (n (quad 11998900 12217869 12439347 12663339) (quad 12889849 13118881 13350439 13584526))))) (n (n (n (n (quad 13821145 14060299 14301990 14546220) (quad 14792991 15042304 15294160 15548560)) (n (quad 15805504 16064992 16327024 16591600) (quad 16858720 17128384 17400592 17675344))) (quadraticTree 4 17952640 279840 2544)) (quadraticTree 5 22735360 320544 2544)))) (quadraticTree 8 34254592 401952 2544)) (quadraticTree 9 220190464 1053216 2544))
theorem rank_eq_99_47 : buildWUTables 99 47 = (baseRank_99_47, tailRank_99_47) := by decide +kernel
private theorem baseStats_99_47 : tailBase 99 47 = (125928, 8745424, 7197224, 657539624) := by decide +kernel
private theorem plateStats_99_47 : tailPlate 99 47 = (2544, 167288) := by decide +kernel
theorem groupStats_306_99_47 : statsWU 306 99 47 = (655080, 115898704, 41993128, 24263804072) :=
  statsWU_of_cached (by decide) baseStats_99_47 plateStats_99_47 (by decide +kernel)
theorem groupStats_334_99_47 : statsWU 334 99 47 = (726312, 138728560, 46677192, 31585420808) :=
  statsWU_of_cached (by decide) baseStats_99_47 plateStats_99_47 (by decide +kernel)

end Koala7000.Anchor25QCert
