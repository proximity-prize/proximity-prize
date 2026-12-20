import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_66_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1146 2321 3530) (quad 5876 8282 10749 14345)) (n (quad 18026 21795 26680 31674) (quad 36779 42985 49321 55788))) (n (n (quad 63338 71036 78882 87790) (quad 96861 106094 116365 126811)) (n (quad 137430 149060 160874 172869) (quad 185845 199011 212363 226663)))) (n (n (n (quad 241157 255840 271438 287232) (quad 303219 320085 337151 354410)) (n (quad 372515 390819 409320 428628) (quad 448139 467845 488325 509006))) (n (n (quad 529886 551501 573321 595338) (quad 618057 640979 664102 687888)) (n (quad 711881 736073 760895 785922) (quad 811152 836973 863003 889234))))) (n (n (n (n (quad 916023 943019 970220 997940) (quad 1025871 1054005 1082625 1111454)) (n (quad 1140490 1169973 1199669 1229570) (quad 1259885 1290411 1321146 1352256))) (n (n (quad 1383581 1415113 1446987 1479074) (quad 1511372 1543973 1576791 1609818)) (n (quad 1643115 1676627 1710352 1744308) (quad 1778483 1812869 1847453 1882255)))) (n (n (n (quad 1917235 1952412 1987775 2023315) (quad 2059020 2094911 2130947 2167148)) (n (quad 2203504 2240005 2276641 2313403) (quad 2350282 2387269 2424356 2461535))) (n (n (quad 2498798 2536138 2573548 2611021) (quad 2648551 2686132 2723758 2761424)) (n (quad 2799125 2836856 2874613 2912392) (quad 2950189 2988001 3025825 3063658)))))) (n (n (n (n (n (quad 3101498 3139343 3177191 3215041) (quad 3252892 3290743 3328594 3366445)) (n (quad 3404296 3442147 3479998 3517849) (quad 3555700 3593551 3631402 3669253))) (quadraticTree 4 3707104 37851 0)) (quadraticTree 5 4312720 37851 0)) (quadraticTree 6 5523952 37851 0))) (quadraticTree 8 7946416 37851 0)) (quadraticTree 9 17636272 37851 0))
def tailRank_66_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58892) (quad 64152 69743 75674 81959))) (n (n (quad 88606 95630 103039 110847) (quad 119063 127701 136769 146282)) (n (quad 156248 166681 177590 188989) (quad 200886 213296 226227 239693))))) (n (n (n (n (quad 253703 268271 283405 299120) (quad 315424 332331 349850 367995)) (n (quad 386774 406202 426287 447043) (quad 468479 490609 513441 536990))) (n (n (quad 561264 586277 612038 638561) (quad 665854 693932 722803 752481)) (n (quad 782975 814299 846461 879476) (quad 913352 948103 983738 1020270)))) (n (n (n (quad 1057708 1096065 1135350 1175575) (quad 1216750 1258886 1301993 1346082)) (n (quad 1391163 1437246 1484341 1532457) (quad 1581603 1631788 1683020 1735307))) (n (n (quad 1788657 1843077 1898574 1955155) (quad 2012826 2071593 2131462 2192438)) (n (quad 2254526 2317731 2382057 2447508) (quad 2514088 2581800 2650647 2720632)))))) (n (n (n (n (n (quad 2791757 2864024 2937435 3011991) (quad 3087693 3164542 3242538 3321681)) (n (quad 3401971 3483408 3565992 3649723) (quad 3734601 3820626 3907798 3996117))) (quadraticTree 4 4085583 90613 1147)) (quadraticTree 5 5673031 108965 1147)) (quadraticTree 6 9728823 145669 1147))) (quadraticTree 8 21363991 219077 1147)) (quadraticTree 9 114885783 512709 1147))
theorem rank_eq_66_30 : buildWUTables 66 30 = (baseRank_66_30, tailRank_66_30) := by decide +kernel
private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem groupStats_175_66_30 : statsWU 175 66 30 = (164021, 16946925, 6941210, 2046311085) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_176_66_30 : statsWU 176 66 30 = (165168, 17148797, 6991306, 2081840557) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_177_66_30 : statsWU 177 66 30 = (166315, 17351816, 7041402, 2117774920) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_178_66_30 : statsWU 178 66 30 = (167462, 17555982, 7091498, 2154116468) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_184_66_30 : statsWU 184 66 30 = (174344, 18805065, 7392074, 2380845105) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_185_66_30 : statsWU 185 66 30 = (175491, 19017260, 7442170, 2420101180) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_186_66_30 : statsWU 186 66 30 = (176638, 19230602, 7492266, 2459782792) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_187_66_30 : statsWU 187 66 30 = (177785, 19445091, 7542362, 2499892235) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_188_66_30 : statsWU 188 66 30 = (178932, 19660727, 7592458, 2540431803) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_189_66_30 : statsWU 189 66 30 = (180079, 19877510, 7642554, 2581403790) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_190_66_30 : statsWU 190 66 30 = (181226, 20095440, 7692650, 2622810490) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_191_66_30 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_192_66_30 : statsWU 192 66 30 = (183520, 20534741, 7792842, 2706937205) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_193_66_30 : statsWU 193 66 30 = (184667, 20756112, 7842938, 2749661808) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_194_66_30 : statsWU 194 66 30 = (185814, 20978630, 7893034, 2792830300) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_195_66_30 : statsWU 195 66 30 = (186961, 21202295, 7943130, 2836444975) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_196_66_30 : statsWU 196 66 30 = (188108, 21427107, 7993226, 2880508127) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_256_66_30 : statsWU 256 66 30 = (256928, 37014837, 10998986, 6431769237) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_257_66_30 : statsWU 257 66 30 = (258075, 37309616, 11049082, 6507527440) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_258_66_30 : statsWU 258 66 30 = (259222, 37605542, 11099178, 6583876348) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem groupStats_259_66_30 : statsWU 259 66 30 = (260369, 37902615, 11149274, 6660818255) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)

def baseRank_67_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1189 2410 3663) (quad 6101 8600 11160 14898)) (n (quad 18723 22635 27715 32905) (quad 38205 44660 51245 57960))) (n (n (quad 65814 73815 81963 91231) (quad 100660 110250 120938 131798)) (n (quad 142830 154935 167220 179685) (quad 193195 206890 220770 235664)))) (n (n (n (quad 250745 266013 282261 298696) (quad 315318 332886 350640 368582)) (n (quad 387435 406474 425701 445805) (quad 466094 486572 507892 529397))) (n (n (quad 551091 573593 596279 619155) (quad 642804 666637 690660 715422)) (n (quad 740367 765503 791343 817366) (quad 843580 870464 897530 924788))))) (n (n (n (n (quad 952681 980756 1009023 1037891) (quad 1066940 1096182 1125990 1155979)) (n (quad 1186161 1216875 1247769 1278857) (quad 1310442 1342207 1374166 1406588))) (n (n (quad 1439189 1471985 1505209 1538612) (quad 1572210 1606202 1640372 1674738)) (n (quad 1709463 1744366 1779465 1814889) (quad 1850490 1886288 1922376 1958641)))) (n (n (n (quad 1995103 2031821 2068715 2105807) (quad 2143120 2180609 2218296 2256170)) (n (quad 2294220 2332435 2370805 2409320) (quad 2447970 2486746 2525639 2564640))) (n (n (quad 2603741 2642934 2682211 2721565) (quad 2760989 2800476 2840020 2879615)) (n (quad 2919255 2958935 2998650 3038395) (quad 3078166 3117959 3157770 3197596)))))) (n (n (n (n (n (quad 3237434 3277281 3317135 3356994) (quad 3396856 3436720 3476585 3516450)) (n (quad 3556315 3596180 3636045 3675910) (quad 3715775 3755640 3795505 3835370))) (quadraticTree 4 3875235 39865 0)) (quadraticTree 5 4513075 39865 0)) (quadraticTree 6 5788755 39865 0))) (quadraticTree 8 8340115 39865 0)) (quadraticTree 9 18545555 39865 0))
def tailRank_67_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37202 41009)) (n (quad 45095 49471 54149 59140) (quad 64456 70108 76108 82467))) (n (n (quad 89197 96309 103815 111726) (quad 120054 128810 138006 147653)) (n (quad 157763 168347 179417 190984) (quad 203060 215656 228784 242455))))) (n (n (n (n (quad 256681 271473 286843 302802) (quad 319362 336534 354330 372761)) (n (quad 391839 411575 431981 453068) (quad 474848 497332 520532 544459))) (n (n (quad 569125 594541 620719 647670) (quad 675406 703938 733278 763437)) (n (quad 794427 826259 858945 892496) (quad 926924 962240 998456 1035583)))) (n (n (n (quad 1073633 1112617 1152547 1193434) (quad 1235290 1278126 1321954 1366785)) (n (quad 1412630 1459500 1507405 1556355) (quad 1606360 1657429 1709571 1762795))) (n (n (quad 1817109 1872521 1929039 1986670) (quad 2045421 2105299 2166310 2228460)) (n (quad 2291755 2356200 2421800 2488560) (quad 2556484 2625576 2695840 2767279)))))) (n (n (n (n (n (quad 2839896 2913694 2988675 3064841) (quad 3142194 3220735 3300465 3381385)) (n (quad 3463495 3546795 3631285 3716965) (quad 3803835 3891895 3981145 4071585))) (quadraticTree 4 4163215 92820 1190)) (quadraticTree 5 5791135 111860 1190)) (quadraticTree 6 9960895 149940 1190))) (quadraticTree 8 21956095 226100 1190)) (quadraticTree 9 118679295 530740 1190))
theorem rank_eq_67_33 : buildWUTables 67 33 = (baseRank_67_33, tailRank_67_33) := by decide +kernel
private theorem baseStats_67_33 : tailBase 67 33 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_33 : tailPlate 67 33 = (1190, 52955) := by decide +kernel
theorem groupStats_250_67_33 : statsWU 250 67 33 = (258825, 36570485, 11281795, 6213116735) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_251_67_33 : statsWU 251 67 33 = (260015, 36869175, 11334750, 6288087925) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_252_67_33 : statsWU 252 67 33 = (261205, 37169055, 11387705, 6363657685) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_253_67_33 : statsWU 253 67 33 = (262395, 37470125, 11440660, 6439828395) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_254_67_33 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_255_67_33 : statsWU 255 67 33 = (264775, 38075835, 11546570, 6593982185) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
theorem groupStats_256_67_33 : statsWU 256 67 33 = (265965, 38380475, 11599525, 6671970025) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)

def baseRank_86_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1931 3902 5916) (quad 9854 13872 17971 23986)) (n (quad 30117 36365 44518 52820) (quad 61272 71615 82137 92839))) (n (n (quad 105415 118197 131186 146029) (quad 161102 176406 193541 210927)) (n (quad 228565 248008 267720 287702) (quad 309460 331502 353829 377900)))) (n (n (n (quad 402267 426931 453304 479982) (quad 506966 535621 564587 593865)) (n (quad 624773 655995 687532 720656) (quad 754095 787852 823151 858767))) (n (n (quad 894701 932134 969882 1007951) (quad 1047472 1087310 1127468 1169035)) (n (quad 1210917 1253122 1296689 1340573) (quad 1384779 1430304 1476144 1522309))))) (n (n (n (n (quad 1569746 1617500 1665578 1714885) (quad 1764507 1814456 1865587 1917035)) (n (quad 1968809 2021722 2074950 2128507) (quad 2183156 2238122 2293416 2349759))) (n (n (quad 2406417 2463406 2521397 2579705) (quad 2638343 2697940 2757852 2818097)) (n (quad 2879254 2940728 3002534 3065209) (quad 3128199 3191524 3255671 3320135)))) (n (n (n (quad 3384933 3450510 3516402 3582631) (quad 3649592 3716870 3784484 3852787)) (n (quad 3921405 3990362 4059961 4129877) (quad 4200131 4270984 4342152 4413661))) (n (n (quad 4485722 4558100 4630818 4704045) (quad 4777587 4851472 4925819 5000483)) (n (quad 5075489 5150914 5226654 5302739) (quad 5379196 5455970 5533088 5610535)))))) (n (n (n (n (n (quad 5688298 5766362 5844755 5923421) (quad 6002388 6081642 6161169 6240956)) (n (quad 6320990 6401258 6481748 6562448) (quad 6643346 6724431 6805692 6887118))) (n (n (quad 6968699 7050425 7132286 7214273) (quad 7296377 7378589 7460901 7543305)) (n (quad 7625793 7708358 7790993 7873691) (quad 7956446 8039252 8122103 8204994)))) (n (n (n (quad 8287920 8370876 8453858 8536862) (quad 8619884 8702921 8785970 8869028)) (n (quad 8952093 9035163 9118236 9201311) (quad 9284387 9367463 9450539 9533615))) (quadraticTree 4 9616691 83076 0))) (quadraticTree 6 10945907 83076 0))) (quadraticTree 8 16262771 83076 0)) (quadraticTree 9 37530227 83076 0))
def tailRank_86_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122019 131161 140793 150928)) (n (quad 161583 172770 184506 196804) (quad 209680 223147 237222 251917))))) (n (n (n (n (quad 267249 283231 299879 317206) (quad 335229 353960 373416 393610)) (n (quad 414558 436273 458772 482067) (quad 506175 531109 556885 583516))) (n (n (quad 611019 639406 668694 698896) (quad 730028 762103 795138 829145)) (n (quad 864141 900139 937155 975202) (quad 1014297 1054452 1095684 1138006)))) (n (n (n (quad 1181434 1225981 1271664 1318495) (quad 1366491 1415665 1466033 1517608)) (n (quad 1570407 1624442 1679730 1736284) (quad 1794120 1853251 1913694 1975461))) (n (n (quad 2038569 2103031 2168863 2236078) (quad 2304693 2374720 2446176 2519074)) (n (quad 2593430 2669257 2746572 2825387) (quad 2905719 2987581 3070989 3155956)))))) (n (n (n (n (n (quad 3242498 3330628 3420361 3511711) (quad 3604692 3699318 3795603 3893560)) (n (quad 3993202 4094542 4197592 4302364) (quad 4408870 4517121 4627128 4738902))) (n (n (quad 4852453 4967791 5084926 5203867) (quad 5324623 5447203 5571615 5697867)) (n (quad 5825967 5955922 6087739 6221425) (quad 6356986 6494428 6633757 6774978)))) (n (n (n (quad 6918096 7063116 7210042 7358878) (quad 7509628 7662295 7816882 7973392)) (n (quad 8131827 8292189 8454480 8618701) (quad 8784853 8952937 9122953 9294901))) (quadraticTree 4 9468781 175812 1932))) (quadraticTree 6 12513613 206724 1932))) (quadraticTree 8 29638861 330372 1932)) (quadraticTree 9 177274573 824964 1932))
theorem rank_eq_86_41 : buildWUTables 86 41 = (baseRank_86_41, tailRank_86_41) := by decide +kernel
private theorem baseStats_86_41 : tailBase 86 41 = (83076, 5004685, 4120305, 326537785) := by decide +kernel
private theorem plateStats_86_41 : tailPlate 86 41 = (1932, 110341) := by decide +kernel
theorem groupStats_254_86_41 : statsWU 254 86 41 = (409584, 60511045, 22767934, 10539708025) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_256_86_41 : statsWU 256 86 41 = (413448, 61498297, 22988616, 10791951877) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_257_86_41 : statsWU 257 86 41 = (415380, 61994821, 23098957, 10919558545) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_263_86_41 : statsWU 263 86 41 = (426972, 65014537, 23761003, 11706228373) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_264_86_41 : statsWU 264 86 41 = (428904, 65524585, 23871344, 11840881045) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_265_86_41 : statsWU 265 86 41 = (430836, 66036565, 23981685, 11976555745) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_266_86_41 : statsWU 266 86 41 = (432768, 66550477, 24092026, 12113256337) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_267_86_41 : statsWU 267 86 41 = (434700, 67066321, 24202367, 12250986685) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_268_86_41 : statsWU 268 86 41 = (436632, 67584097, 24312708, 12389750653) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_269_86_41 : statsWU 269 86 41 = (438564, 68103805, 24423049, 12529552105) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_270_86_41 : statsWU 270 86 41 = (440496, 68625445, 24533390, 12670394905) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_271_86_41 : statsWU 271 86 41 = (442428, 69149017, 24643731, 12812282917) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_272_86_41 : statsWU 272 86 41 = (444360, 69674521, 24754072, 12955220005) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_273_86_41 : statsWU 273 86 41 = (446292, 70201957, 24864413, 13099210033) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_274_86_41 : statsWU 274 86 41 = (448224, 70731325, 24974754, 13244256865) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_275_86_41 : statsWU 275 86 41 = (450156, 71262625, 25085095, 13390364365) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_276_86_41 : statsWU 276 86 41 = (452088, 71795857, 25195436, 13537536397) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_278_86_41 : statsWU 278 86 41 = (455952, 72868117, 25416118, 13835089513) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_279_86_41 : statsWU 279 86 41 = (457884, 73407145, 25526459, 13985478325) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_280_86_41 : statsWU 280 86 41 = (459816, 73948105, 25636800, 14136947125) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_281_86_41 : statsWU 281 86 41 = (461748, 74490997, 25747141, 14289499777) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_282_86_41 : statsWU 282 86 41 = (463680, 75035821, 25857482, 14443140145) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_284_86_41 : statsWU 284 86 41 = (467544, 76131265, 26078164, 14753699485) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_285_86_41 : statsWU 285 86 41 = (469476, 76681885, 26188505, 14910626185) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_287_86_41 : statsWU 287 86 41 = (473340, 77788921, 26409187, 15227792965) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_288_86_41 : statsWU 288 86 41 = (475272, 78345337, 26519528, 15388040773) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_289_86_41 : statsWU 289 86 41 = (477204, 78903685, 26629869, 15549403345) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_290_86_41 : statsWU 290 86 41 = (479136, 79463965, 26740210, 15711884545) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_291_86_41 : statsWU 291 86 41 = (481068, 80026177, 26850551, 15875488237) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_292_86_41 : statsWU 292 86 41 = (483000, 80590321, 26960892, 16040218285) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_293_86_41 : statsWU 293 86 41 = (484932, 81156397, 27071233, 16206078553) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_294_86_41 : statsWU 294 86 41 = (486864, 81724405, 27181574, 16373072905) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_295_86_41 : statsWU 295 86 41 = (488796, 82294345, 27291915, 16541205205) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_296_86_41 : statsWU 296 86 41 = (490728, 82866217, 27402256, 16710479317) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)
theorem groupStats_297_86_41 : statsWU 297 86 41 = (492660, 83440021, 27512597, 16880899105) :=
  statsWU_of_cached (by decide) baseStats_86_41 plateStats_86_41 (by decide +kernel)

def baseRank_87_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1979 4000 6063) (quad 10101 14220 18420 24588)) (n (quad 30873 37275 45635 54145) (quad 62805 73410 84195 95160))) (n (n (quad 108054 121155 134463 149681) (quad 165130 180810 198378 216198)) (n (quad 234270 254205 274410 294885) (quad 317195 339790 362670 387354)))) (n (n (n (quad 412335 437613 464661 492015) (quad 519675 549068 578773 608790)) (n (quad 640500 672525 704865 738855) (quad 773160 807781 844007 880548))) (n (n (quad 917405 955823 994555 1033604) (quad 1074169 1115048 1156244 1198912)) (n (quad 1241893 1285192 1329918 1374957) (quad 1420314 1467054 1514106 1561477))))) (n (n (n (n (quad 1610186 1659207 1708547 1759181) (quad 1810126 1861391 1913905 1966730)) (n (quad 2019875 2074225 2128885 2183866) (quad 2240007 2296458 2353230 2411118))) (n (n (quad 2469315 2527834 2587424 2647323) (quad 2707544 2768792 2830348 2892227)) (n (quad 2955088 3018257 3081749 3146179) (quad 3210916 3275977 3341931 3408192)))) (n (n (n (quad 3474777 3542211 3609951 3678016) (quad 3746885 3816060 3885560 3955820)) (n (quad 4026385 4097276 4168882 4240793) (quad 4313030 4385938 4459150 4532689))) (n (n (quad 4606854 4681323 4756119 4831497) (quad 4907178 4983187 5059733 5136582)) (n (quad 5213759 5291429 5369401 5447702) (quad 5526451 5605502 5684882 5764666)))))) (n (n (n (n (n (quad 5844751 5925166 6005940 6087015) (quad 6168420 6250140 6332161 6414469)) (n (quad 6497050 6579891 6662979 6746301) (quad 6829845 6913599 6997551 7081690))) (n (n (quad 7166005 7250485 7335120 7419900) (quad 7504815 7589856 7675014 7760280)) (n (quad 7845646 7931104 8016646 8102265) (quad 8187954 8273706 8359515 8445375)))) (n (n (n (quad 8531280 8617225 8703205 8789215) (quad 8875251 8961309 9047385 9133476)) (n (quad 9219579 9305691 9391810 9477934) (quad 9564061 9650190 9736320 9822450))) (quadraticTree 4 9908580 86130 0))) (quadraticTree 6 11286660 86130 0))) (quadraticTree 8 16798980 86130 0)) (quadraticTree 9 38848260 86130 0))
def tailRank_87_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70499 76633 83156))) (n (n (quad 90083 97429 105209 113437) (quad 122129 131299 140962 151133)) (n (quad 161827 173058 184842 197193) (quad 210126 223656 237798 252566))))) (n (n (n (n (quad 267976 284042 300779 318202) (quad 336326 355165 374735 395050)) (n (quad 416125 437975 460615 484059) (quad 508323 533421 559368 586179))) (n (n (quad 613869 642452 671944 702359) (quad 733712 766018 799292 833548)) (n (quad 868802 905068 942361 980696) (quad 1020088 1060551 1102101 1144752)))) (n (n (n (quad 1188519 1233417 1279461 1326665) (quad 1375045 1424615 1475390 1527385)) (n (quad 1580615 1635094 1690838 1747861) (quad 1806178 1865804 1926754 1989042))) (n (n (quad 2052684 2117694 2184087 2251878) (quad 2321082 2391713 2463787 2537318)) (n (quad 2612321 2688811 2766803 2846311) (quad 2927351 3009937 3094084 3179807)))))) (n (n (n (n (n (quad 3267121 3356040 3446580 3538755) (quad 3632580 3728070 3825239 3924101)) (n (quad 4024670 4126959 4230981 4336749) (quad 4444275 4553571 4664649 4777520))) (n (n (quad 4892195 5008685 5127000 5247150) (quad 5369145 5492994 5618706 5746290)) (n (quad 5875754 6007106 6140354 6275505) (quad 6412566 6551544 6692445 6835275)))) (n (n (n (quad 6980040 7126745 7275395 7425995) (quad 7578549 7733061 7889535 8047974)) (n (quad 8208381 8370759 8535110 8701436) (quad 8869739 9040020 9212280 9386520))) (quadraticTree 4 9562740 178200 1980))) (quadraticTree 6 12651540 209880 1980))) (quadraticTree 8 30075540 336600 1980)) (quadraticTree 9 180872340 843480 1980))
theorem rank_eq_87_44 : buildWUTables 87 44 = (baseRank_87_44, tailRank_87_44) := by decide +kernel
private theorem baseStats_87_44 : tailBase 87 44 = (86130, 5250300, 4327950, 346590750) := by decide +kernel
private theorem plateStats_87_44 : tailPlate 87 44 = (1980, 114510) := by decide +kernel
theorem groupStats_263_87_44 : statsWU 263 87 44 = (436590, 66580800, 24596220, 11994362490) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_264_87_44 : statsWU 264 87 44 = (438570, 67103520, 24710730, 12132360570) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_265_87_44 : statsWU 265 87 44 = (440550, 67628220, 24825240, 12271406070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_266_87_44 : statsWU 266 87 44 = (442530, 68154900, 24939750, 12411502950) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_267_87_44 : statsWU 267 87 44 = (444510, 68683560, 25054260, 12552655170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_268_87_44 : statsWU 268 87 44 = (446490, 69214200, 25168770, 12694866690) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_269_87_44 : statsWU 269 87 44 = (448470, 69746820, 25283280, 12838141470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_270_87_44 : statsWU 270 87 44 = (450450, 70281420, 25397790, 12982483470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_271_87_44 : statsWU 271 87 44 = (452430, 70818000, 25512300, 13127896650) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_272_87_44 : statsWU 272 87 44 = (454410, 71356560, 25626810, 13274384970) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_273_87_44 : statsWU 273 87 44 = (456390, 71897100, 25741320, 13421952390) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_274_87_44 : statsWU 274 87 44 = (458370, 72439620, 25855830, 13570602870) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_275_87_44 : statsWU 275 87 44 = (460350, 72984120, 25970340, 13720340370) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_276_87_44 : statsWU 276 87 44 = (462330, 73530600, 26084850, 13871168850) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_277_87_44 : statsWU 277 87 44 = (464310, 74079060, 26199360, 14023092270) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_278_87_44 : statsWU 278 87 44 = (466290, 74629500, 26313870, 14176114590) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_279_87_44 : statsWU 279 87 44 = (468270, 75181920, 26428380, 14330239770) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_280_87_44 : statsWU 280 87 44 = (470250, 75736320, 26542890, 14485471770) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_281_87_44 : statsWU 281 87 44 = (472230, 76292700, 26657400, 14641814550) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_282_87_44 : statsWU 282 87 44 = (474210, 76851060, 26771910, 14799272070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_283_87_44 : statsWU 283 87 44 = (476190, 77411400, 26886420, 14957848290) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_284_87_44 : statsWU 284 87 44 = (478170, 77973720, 27000930, 15117547170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_285_87_44 : statsWU 285 87 44 = (480150, 78538020, 27115440, 15278372670) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_286_87_44 : statsWU 286 87 44 = (482130, 79104300, 27229950, 15440328750) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_287_87_44 : statsWU 287 87 44 = (484110, 79672560, 27344460, 15603419370) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_288_87_44 : statsWU 288 87 44 = (486090, 80242800, 27458970, 15767648490) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_289_87_44 : statsWU 289 87 44 = (488070, 80815020, 27573480, 15933020070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_290_87_44 : statsWU 290 87 44 = (490050, 81389220, 27687990, 16099538070) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_291_87_44 : statsWU 291 87 44 = (492030, 81965400, 27802500, 16267206450) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_292_87_44 : statsWU 292 87 44 = (494010, 82543560, 27917010, 16436029170) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_293_87_44 : statsWU 293 87 44 = (495990, 83123700, 28031520, 16606010190) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_294_87_44 : statsWU 294 87 44 = (497970, 83705820, 28146030, 16777153470) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)
theorem groupStats_295_87_44 : statsWU 295 87 44 = (499950, 84289920, 28260540, 16949462970) :=
  statsWU_of_cached (by decide) baseStats_87_44 plateStats_87_44 (by decide +kernel)

end Koala7000.Anchor25QCert
