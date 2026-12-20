import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_49_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 649 1321 2016) (quad 3356 4739 6165 8229)) (n (quad 10353 12537 15349 18235) (quad 21195 24770 28430 32175))) (n (n (quad 36519 40956 45486 50596) (quad 55804 61110 66974 72938)) (n (quad 79002 85599 92296 99093) (quad 106398 113802 121307 129294)))) (n (n (n (quad 137380 145567 154211 162953) (quad 171797 181072 190445 199920)) (n (quad 209801 219779 229860 240321) (quad 250879 261540 272556 283668))) (n (n (quad 294884 306429 318070 329815) (quad 341864 354008 366257 378784)) (n (quad 391406 404133 417113 430187) (quad 443367 456774 470275 483882))))) (n (n (n (n (quad 497691 511593 525602 539787) (quad 554065 568450 582986 597614)) (n (quad 612350 627211 642164 657225) (quad 672386 687639 702976 718390))) (n (n (quad 733874 749421 765025 780680) (quad 796380 812120 827895 843700)) (n (quad 859531 875384 891255 907141) (quad 923039 938946 954860 970779)))) (n (n (n (quad 986701 1002625 1018550 1034475) (quad 1050400 1066325 1082250 1098175)) (n (quad 1114100 1130025 1145950 1161875) (quad 1177800 1193725 1209650 1225575))) (quadraticTree 4 1241500 15925 0)))) (quadraticTree 7 1496300 15925 0)) (quadraticTree 8 3534700 15925 0)) (quadraticTree 9 7611500 15925 0))
def tailRank_49_26 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9089 10437) (quad 11927 13568 15368 17336)))) (n (n (n (quad 19480 21809 24331 27055) (quad 29989 33142 36522 40138)) (n (quad 43998 48111 52485 57129) (quad 62051 67260 72764 78572))) (n (n (quad 84692 91133 97903 105011) (quad 112465 120274 128446 136990)) (n (quad 145914 155227 164937 175053) (quad 185583 196536 207920 219744))))) (n (n (n (n (quad 232016 244745 257939 271607) (quad 285757 300398 315538 331186)) (n (quad 347350 364039 381261 399025) (quad 417339 436211 455649 475660))) (n (n (quad 496251 517429 539200 561570) (quad 584545 608130 632330 657150)) (n (quad 682594 708666 735370 762709) (quad 790686 819304 848565 878471)))) (n (n (n (quad 909024 940225 972075 1004575) (quad 1037725 1071525 1105975 1141075)) (n (quad 1176825 1213225 1250275 1287975) (quad 1326325 1365325 1404975 1445275))) (quadraticTree 4 1486225 41600 650)))) (quadraticTree 7 2229825 52000 650)) (quadraticTree 8 14169025 135200 650)) (quadraticTree 9 69996225 301600 650))
theorem rank_eq_49_26 : buildWUTables 49 26 = (baseRank_49_26, tailRank_49_26) := by decide +kernel
private theorem baseStats_49_26 : tailBase 49 26 = (15925, 542100, 447200, 20033000) := by decide +kernel
private theorem plateStats_49_26 : tailPlate 49 26 = (650, 21125) := by decide +kernel
theorem groupStats_178_49_26 : statsWU 178 49 26 = (100425, 10132850, 3193450, 1227580250) :=
  statsWU_of_cached (by decide) baseStats_49_26 plateStats_49_26 (by decide +kernel)
theorem groupStats_179_49_26 : statsWU 179 49 26 = (101075, 10249200, 3214575, 1248406900) :=
  statsWU_of_cached (by decide) baseStats_49_26 plateStats_49_26 (by decide +kernel)

def baseRank_67_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1183 2396 3643) (quad 6065 8548 11093 14805)) (n (quad 18604 22492 27535 32689) (quad 37956 44363 50902 57575))) (n (n (quad 65370 73315 81412 90610) (quad 99973 109503 120110 130894)) (n (quad 141857 153870 166069 178456) (quad 191863 205462 219255 234035)))) (n (n (n (quad 249010 264183 280308 296631) (quad 313154 330595 348234 366077)) (n (quad 384800 403724 422851 442824) (quad 462996 483375 504561 525949))) (n (n (quad 547543 569910 592477 615254) (quad 638765 662479 686402 711025)) (n (quad 735849 760886 786584 812486) (quad 838600 865341 892284 919443))))) (n (n (n (n (quad 947190 975142 1003309 1032030) (quad 1060954 1090097 1119755 1149619)) (n (quad 1179701 1210264 1241031 1272020) (quad 1303451 1335089 1366948 1399215))) (n (n (quad 1431687 1464384 1497450 1530724) (quad 1564222 1598055 1632094 1666361)) (n (quad 1700924 1735696 1770695 1805956) (quad 1841424 1877123 1913045 1949177)))) (n (n (n (quad 1985539 2022090 2058850 2095807) (quad 2132952 2170273 2207791 2245464)) (n (quad 2283313 2321327 2359496 2397810) (quad 2436259 2474834 2513526 2552326))) (n (n (quad 2591226 2630218 2669294 2708447) (quad 2747670 2786956 2826299 2865693)) (n (quad 2905132 2944611 2984125 3023669) (quad 3063239 3102831 3142441 3182066)))))) (n (n (n (n (n (quad 3221703 3261349 3301002 3340660) (quad 3380321 3419984 3459648 3499312)) (n (quad 3538976 3578640 3618304 3657968) (quad 3697632 3737296 3776960 3816624))) (quadraticTree 4 3856288 39664 0)) (quadraticTree 5 4490912 39664 0)) (quadraticTree 6 5760160 39664 0))) (quadraticTree 8 8298656 39664 0)) (quadraticTree 9 18452640 39664 0))
def tailRank_67_31 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21944 24528 27331) (quad 30365 33640 37169 40961)) (n (quad 45030 49385 54040 59004) (quad 64291 69910 75875 82195))) (n (n (quad 88884 95951 103410 111270) (quad 119545 128244 137381 146965)) (n (quad 157010 167525 178524 190016) (quad 202015 214530 227575 241159))))) (n (n (n (n (quad 255296 269995 285270 301130) (quad 317589 334656 352345 370665)) (n (quad 389630 409249 429536 450500) (quad 472155 494510 517579 541371))) (n (n (quad 565900 591175 617210 644014) (quad 671601 699980 729165 759165)) (n (quad 789994 821661 854180 887560) (quad 921815 956954 992991 1029935)))) (n (n (n (quad 1067800 1106595 1146333 1187024) (quad 1228680 1271311 1314929 1359544)) (n (quad 1405167 1451809 1499480 1548190) (quad 1597949 1648766 1700650 1753610))) (n (n (quad 1807654 1862790 1919026 1976369) (quad 2034826 2094404 2155109 2216947)) (n (quad 2279924 2344045 2409315 2475739) (quad 2543321 2612065 2681975 2753054)))))) (n (n (n (n (n (quad 2825305 2898731 2973334 3049116) (quad 3126079 3204224 3283552 3364064)) (n (quad 3445760 3528640 3612704 3697952) (quad 3784384 3872000 3960800 4050784))) (quadraticTree 4 4141952 92352 1184)) (quadraticTree 5 5761664 111296 1184)) (quadraticTree 6 9910400 149184 1184))) (quadraticTree 8 21845120 224960 1184)) (quadraticTree 9 118080640 528064 1184))
theorem rank_eq_67_31 : buildWUTables 67 31 = (baseRank_67_31, tailRank_67_31) := by decide +kernel
private theorem baseStats_67_31 : tailBase 67 31 = (39664, 1855328, 1524848, 94091888) := by decide +kernel
private theorem plateStats_67_31 : tailPlate 67 31 = (1184, 52560) := by decide +kernel
theorem groupStats_174_67_31 : statsWU 174 67 31 = (167536, 17263904, 7201328, 2075106224) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_178_67_31 : statsWU 178 67 31 = (172272, 18099808, 7411568, 2222649200) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_179_67_31 : statsWU 179 67 31 = (173456, 18311744, 7464128, 2260585744) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_180_67_31 : statsWU 180 67 31 = (174640, 18524864, 7516688, 2298947344) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_181_67_31 : statsWU 181 67 31 = (175824, 18739168, 7569248, 2337736368) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_183_67_31 : statsWU 183 67 31 = (178192, 19171328, 7674368, 2416606160) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_250_67_31 : statsWU 250 67 31 = (257520, 36385504, 11195888, 6181751024) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_251_67_31 : statsWU 251 67 31 = (258704, 36682688, 11248448, 6256344208) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_252_67_31 : statsWU 252 67 31 = (259888, 36981056, 11301008, 6331532944) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_253_67_31 : statsWU 253 67 31 = (261072, 37280608, 11353568, 6407319600) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_254_67_31 : statsWU 254 67 31 = (262256, 37581344, 11406128, 6483706544) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)
theorem groupStats_255_67_31 : statsWU 255 67 31 = (263440, 37883264, 11458688, 6560696144) :=
  statsWU_of_cached (by decide) baseStats_67_31 plateStats_67_31 (by decide +kernel)

def baseRank_68_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1224 2481 3770) (quad 6279 8851 11484 15330)) (n (quad 19266 23289 28515 33855) (quad 39305 45945 52720 59625))) (n (n (quad 67704 75936 84315 93849) (quad 103551 113414 124410 135586)) (n (quad 146934 159390 172035 184860) (quad 198765 212865 227150 242484)))) (n (n (n (quad 258016 273735 290469 307401) (quad 324520 342619 360916 379400)) (n (quad 398829 418456 438270 458994) (quad 479916 501025 523009 545191))) (n (n (quad 567560 590769 614176 637770) (quad 662169 686766 711550 737104)) (n (quad 762856 788795 815469 842341) (quad 869400 897159 925116 953260))))) (n (n (n (n (quad 982069 1011076 1040270 1070094) (quad 1100116 1130325 1161129 1192131)) (n (quad 1223320 1255069 1287016 1319150) (quad 1351809 1384666 1417710 1451244))) (n (n (quad 1484976 1518895 1553269 1587841) (quad 1622600 1657779 1693156 1728720)) (n (quad 1764669 1800816 1837150 1873834) (quad 1910716 1947785 1985169 2022751)))) (n (n (n (quad 2060520 2098569 2136816 2175250) (quad 2213929 2252806 2291870 2331144)) (n (quad 2370616 2410275 2450110 2490110) (quad 2530265 2570565 2611000 2651561))) (n (n (quad 2692239 2733025 2773911 2814889) (quad 2855951 2897090 2938299 2979571)) (n (quad 3020900 3062280 3103705 3145170) (quad 3186670 3228200 3269756 3311334)))))) (n (n (n (n (n (quad 3352930 3394541 3436164 3477796) (quad 3519435 3561079 3602726 3644375)) (n (quad 3686025 3727675 3769325 3810975) (quad 3852625 3894275 3935925 3977575))) (quadraticTree 4 4019225 41650 0)) (quadraticTree 5 4685625 41650 0)) (quadraticTree 6 6018425 41650 0))) (quadraticTree 8 8684025 41650 0)) (quadraticTree 9 19346425 41650 0))
def tailRank_68_34 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30380 33666 37209 41020)) (n (quad 45111 49494 54180 59181) (quad 64509 70175 76191 82569))) (n (n (quad 89320 96456 103989 111930) (quad 120291 129084 138320 148011)) (n (quad 158169 168805 179931 191559) (quad 203700 216366 229569 243320))))) (n (n (n (n (quad 257631 272514 287980 304041) (quad 320709 337995 355911 374469)) (n (quad 393680 413556 434109 455350) (quad 477291 499944 523320 547431))) (n (n (quad 572289 597905 624291 651459) (quad 679420 708186 737769 768180)) (n (quad 799431 831534 864500 898341) (quad 933069 968695 1005231 1042689)))) (n (n (n (quad 1081080 1120416 1160709 1201970) (quad 1244211 1287444 1331680 1376931)) (n (quad 1423209 1470525 1518890 1568315) (quad 1618810 1670385 1723050 1776814))) (n (n (quad 1831686 1887675 1944789 2003036) (quad 2062424 2122960 2184651 2247504)) (n (quad 2311525 2376720 2443095 2510655) (quad 2579405 2649350 2720494 2792841)))))) (n (n (n (n (n (quad 2866395 2941159 3017136 3094329) (quad 3172740 3252371 3333224 3415300)) (n (quad 3498600 3583125 3668875 3755850) (quad 3844050 3933475 4024125 4116000))) (quadraticTree 4 4209100 94325 1225)) (quadraticTree 5 5865300 113925 1225)) (quadraticTree 6 10118500 153125 1225))) (quadraticTree 8 22388100 231525 1225)) (quadraticTree 9 121642500 545125 1225))
theorem rank_eq_68_34 : buildWUTables 68 34 = (baseRank_68_34, tailRank_68_34) := by decide +kernel
private theorem baseStats_68_34 : tailBase 68 34 = (41650, 1978375, 1631490, 101855075) := by decide +kernel
private theorem plateStats_68_34 : tailPlate 68 34 = (1225, 55335) := by decide +kernel
theorem groupStats_244_68_34 : statsWU 244 68 34 = (258475, 35803075, 11425785, 5944566075) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_245_68_34 : statsWU 245 68 34 = (259700, 36103200, 11481120, 6018096700) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_246_68_34 : statsWU 246 68 34 = (260925, 36404550, 11536455, 6092228800) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_247_68_34 : statsWU 247 68 34 = (262150, 36707125, 11591790, 6166964825) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_248_68_34 : statsWU 248 68 34 = (263375, 37010925, 11647125, 6242307225) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_251_68_34 : statsWU 251 68 34 = (267050, 37929675, 11813130, 6471997175) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)
theorem groupStats_252_68_34 : statsWU 252 68 34 = (268275, 38238375, 11868465, 6549789575) :=
  statsWU_of_cached (by decide) baseStats_68_34 plateStats_68_34 (by decide +kernel)

def baseRank_87_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1977 3995 6056) (quad 10088 14201 18396 24554)) (n (quad 30830 37224 45570 54068) (quad 62717 73304 84074 95025))) (n (n (quad 107897 120980 134271 149463) (quad 164891 180551 198089 215885)) (n (quad 233934 253835 274013 294462) (quad 316734 339299 362150 386792)))) (n (n (n (quad 411740 436986 463988 491306) (quad 518931 548274 577940 607919)) (n (quad 639575 671558 703857 737789) (quad 772050 806628 842795 879291))) (n (n (quad 916106 954463 993151 1032157) (quad 1072661 1113495 1154649 1197254)) (n (quad 1240191 1283447 1328110 1373104) (quad 1418419 1465094 1512102 1559430))))) (n (n (n (n (quad 1608074 1657050 1706348 1756915) (quad 1807816 1859038 1911485 1964265)) (n (quad 2017368 2071649 2126265 2181203) (quad 2237275 2293681 2350411 2408228))) (n (n (quad 2466381 2524857 2584376 2644230) (quad 2704409 2765584 2827096 2888932)) (n (quad 2951720 3014844 3078294 3142649) (quad 3207342 3272360 3338239 3404455)))) (n (n (n (quad 3470998 3538355 3606051 3674073) (quad 3742865 3811995 3881453 3951634)) (n (quad 4022155 4093003 4164530 4236396) (quad 4308591 4381418 4454586 4528082))) (n (n (quad 4602166 4676590 4751344 4826639) (quad 4902276 4978242 5054705 5131509)) (n (quad 5208644 5286229 5364157 5442415) (quad 5521079 5600085 5679423 5759120)))))) (n (n (n (n (n (quad 5839161 5919533 6000220 6081251) (quad 6162569 6244202 6326136 6408357)) (n (quad 6490851 6573605 6656606 6739841) (quad 6823298 6906965 6990830 7074882))) (n (n (quad 7159110 7243503 7328051 7412744) (quad 7497572 7582526 7667597 7752776)) (n (quad 7838055 7923426 8008881 8094413) (quad 8180015 8265680 8351402 8437175)))) (n (n (n (quad 8522993 8608851 8694744 8780667) (quad 8866616 8952587 9038576 9124580)) (n (quad 9210596 9296621 9382653 9468690) (quad 9554730 9640772 9726815 9812858))) (quadraticTree 4 9898901 86043 0))) (quadraticTree 6 11275589 86043 0))) (quadraticTree 8 16782341 86043 0)) (quadraticTree 9 38809349 86043 0))
def tailRank_87_42 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64739 70497 76628 83148))) (n (n (quad 90070 97411 105184 113405) (quad 122088 131249 140901 151061)) (n (quad 161742 172960 184729 197065) (quad 209981 223494 237617 252366))))) (n (n (n (n (quad 267755 283800 300514 317914) (quad 336013 354827 374370 394658)) (n (quad 415704 437525 460134 483547) (quad 507778 532843 558755 585531))) (n (n (quad 613184 641730 671183 701559) (quad 732871 765136 798367 832580)) (n (quad 867789 904010 941256 979544) (quad 1018887 1059301 1100800 1143400)))) (n (n (n (quad 1187114 1231959 1277948 1325097) (quad 1373420 1422933 1473649 1525585)) (n (quad 1578754 1633172 1688853 1745813) (quad 1804065 1863626 1924509 1986730))) (n (n (quad 2050303 2115244 2181566 2249286) (quad 2318417 2388975 2460974 2534430)) (n (quad 2609356 2685769 2763682 2843111) (quad 2924070 3006575 3090639 3176279)))))) (n (n (n (n (n (quad 3263508 3352342 3442795 3534882) (quad 3628617 3724015 3821090 3919856)) (n (quad 4020327 4122516 4226436 4332100) (quad 4439520 4548708 4659676 4772435))) (n (n (quad 4886996 5003370 5121567 5241597) (quad 5363470 5487195 5612781 5740237)) (n (quad 5869571 6000791 6133905 6268920) (quad 6405843 6544681 6685440 6828126)))) (n (n (n (quad 6972745 7119302 7267802 7418250) (quad 7570650 7725006 7881322 8039601)) (n (quad 8199846 8362060 8526245 8692403) (quad 8860536 9030645 9202731 9376795))) (quadraticTree 4 9552837 178020 1978))) (quadraticTree 6 12638517 209668 1978))) (quadraticTree 8 30044917 336260 1978)) (quadraticTree 9 180689397 842628 1978))
theorem rank_eq_87_42 : buildWUTables 87 42 = (baseRank_87_42, tailRank_87_42) := by decide +kernel
private theorem baseStats_87_42 : tailBase 87 42 = (86043, 5244667, 4320425, 346212307) := by decide +kernel
private theorem plateStats_87_42 : tailPlate 87 42 = (1978, 114337) := by decide +kernel
theorem groupStats_258_87_42 : statsWU 258 87 42 = (426259, 63931927, 23986389, 11308482151) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_259_87_42 : statsWU 259 87 42 = (428237, 64444229, 24100726, 11441168369) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_260_87_42 : statsWU 260 87 42 = (430215, 64958509, 24215063, 11574881169) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_261_87_42 : statsWU 261 87 42 = (432193, 65474767, 24329400, 11709624507) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_262_87_42 : statsWU 262 87 42 = (434171, 65993003, 24443737, 11845402339) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_263_87_42 : statsWU 263 87 42 = (436149, 66513217, 24558074, 11982218621) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_264_87_42 : statsWU 264 87 42 = (438127, 67035409, 24672411, 12120077309) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_265_87_42 : statsWU 265 87 42 = (440105, 67559579, 24786748, 12258982359) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_266_87_42 : statsWU 266 87 42 = (442083, 68085727, 24901085, 12398937727) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_267_87_42 : statsWU 267 87 42 = (444061, 68613853, 25015422, 12539947369) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_268_87_42 : statsWU 268 87 42 = (446039, 69143957, 25129759, 12682015241) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_269_87_42 : statsWU 269 87 42 = (448017, 69676039, 25244096, 12825145299) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_270_87_42 : statsWU 270 87 42 = (449995, 70210099, 25358433, 12969341499) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_271_87_42 : statsWU 271 87 42 = (451973, 70746137, 25472770, 13114607797) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_272_87_42 : statsWU 272 87 42 = (453951, 71284153, 25587107, 13260948149) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_273_87_42 : statsWU 273 87 42 = (455929, 71824147, 25701444, 13408366511) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_274_87_42 : statsWU 274 87 42 = (457907, 72366119, 25815781, 13556866839) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_275_87_42 : statsWU 275 87 42 = (459885, 72910069, 25930118, 13706453089) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_276_87_42 : statsWU 276 87 42 = (461863, 73455997, 26044455, 13857129217) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_277_87_42 : statsWU 277 87 42 = (463841, 74003903, 26158792, 14008899179) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_278_87_42 : statsWU 278 87 42 = (465819, 74553787, 26273129, 14161766931) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_279_87_42 : statsWU 279 87 42 = (467797, 75105649, 26387466, 14315736429) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_280_87_42 : statsWU 280 87 42 = (469775, 75659489, 26501803, 14470811629) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_281_87_42 : statsWU 281 87 42 = (471753, 76215307, 26616140, 14626996487) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_282_87_42 : statsWU 282 87 42 = (473731, 76773103, 26730477, 14784294959) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_283_87_42 : statsWU 283 87 42 = (475709, 77332877, 26844814, 14942711001) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_284_87_42 : statsWU 284 87 42 = (477687, 77894629, 26959151, 15102248569) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_285_87_42 : statsWU 285 87 42 = (479665, 78458359, 27073488, 15262911619) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_286_87_42 : statsWU 286 87 42 = (481643, 79024067, 27187825, 15424704107) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_287_87_42 : statsWU 287 87 42 = (483621, 79591753, 27302162, 15587629989) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_288_87_42 : statsWU 288 87 42 = (485599, 80161417, 27416499, 15751693221) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_289_87_42 : statsWU 289 87 42 = (487577, 80733059, 27530836, 15916897759) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_290_87_42 : statsWU 290 87 42 = (489555, 81306679, 27645173, 16083247559) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_291_87_42 : statsWU 291 87 42 = (491533, 81882277, 27759510, 16250746577) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_292_87_42 : statsWU 292 87 42 = (493511, 82459853, 27873847, 16419398769) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_293_87_42 : statsWU 293 87 42 = (495489, 83039407, 27988184, 16589208091) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_294_87_42 : statsWU 294 87 42 = (497467, 83620939, 28102521, 16760178499) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_295_87_42 : statsWU 295 87 42 = (499445, 84204449, 28216858, 16932313949) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_296_87_42 : statsWU 296 87 42 = (501423, 84789937, 28331195, 17105618397) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)
theorem groupStats_297_87_42 : statsWU 297 87 42 = (503401, 85377403, 28445532, 17280095799) :=
  statsWU_of_cached (by decide) baseStats_87_42 plateStats_87_42 (by decide +kernel)

def baseRank_88_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2024 4091 6200) (quad 10329 14541 18834 25140)) (n (quad 31566 38109 46655 55355) (quad 64205 75045 86070 97275))) (n (n (quad 110454 123846 137445 152999) (quad 168791 184814 202770 220986)) (n (quad 239454 259830 280485 301410) (quad 324215 347315 370700 395934)))) (n (n (n (quad 421476 447315 474969 502941) (quad 531219 561275 591656 622349)) (n (quad 654780 687540 720615 755385) (quad 790485 825900 862965 900360))) (n (n (quad 938070 977385 1017030 1056990) (quad 1098510 1140360 1182525 1226205)) (n (quad 1270215 1314540 1360335 1406460) (quad 1452900 1500765 1548960 1597470))))) (n (n (n (n (quad 1647360 1697580 1748115 1799985) (quad 1852185 1904700 1958505 2012640)) (n (quad 2067090 2122785 2178810 2235150) (quad 2292690 2350560 2408745 2468085))) (n (n (quad 2527755 2587740 2648835 2710260) (quad 2772000 2834805 2897940 2961390)) (n (quad 3025860 3090660 3155775 3221865) (quad 3288285 3355020 3422685 3490680)))) (n (n (n (quad 3558990 3628185 3697710 3767550) (quad 3838230 3909240 3980565 4052685)) (n (quad 4125135 4197900 4271415 4345260) (quad 4419420 4494285 4569480 4644990))) (n (n (quad 4721160 4797660 4874475 4951905) (quad 5029665 5107740 5186385 5265360)) (n (quad 5344650 5424465 5504610 5585070) (quad 5666010 5747280 5828865 5910885)))))) (n (n (n (n (n (quad 5993235 6075900 6158955 6242340) (quad 6326040 6410085 6494460 6579150)) (n (quad 6664141 6749419 6834970 6920781) (quad 7006839 7093131 7179645 7266369))) (n (n (quad 7353291 7440400 7527685 7615135) (quad 7702740 7790490 7878375 7966386)) (n (quad 8054514 8142750 8231086 8319514) (quad 8408026 8496615 8585274 8673996)))) (n (n (n (quad 8762775 8851605 8940480 9029395) (quad 9118345 9207325 9296331 9385359)) (n (quad 9474405 9563466 9652539 9741621) (quad 9830710 9919804 10008901 10098000))) (quadraticTree 4 10187100 89100 0))) (quadraticTree 6 11612700 89100 0))) (quadraticTree 8 17315100 89100 0)) (quadraticTree 9 40124700 89100 0))
def tailRank_88_45 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83160))) (n (n (quad 90090 97440 105225 113460) (quad 122160 131340 141015 151200)) (n (quad 161910 173160 184965 197340) (quad 210300 223860 238035 252840))))) (n (n (n (n (quad 268290 284400 301185 318660) (quad 336840 355740 375375 395760)) (n (quad 416910 438840 461565 485100) (quad 509460 534660 560715 587640))) (n (n (quad 615450 644160 673785 704340) (quad 735840 768300 801735 836160)) (n (quad 871590 908040 945525 984060) (quad 1023660 1064340 1106115 1149000)))) (n (n (n (quad 1193010 1238160 1284465 1331940) (quad 1380600 1430460 1481535 1533840)) (n (quad 1587390 1642200 1698285 1755660) (quad 1814340 1874340 1935675 1998360))) (n (n (quad 2062410 2127840 2194665 2262900) (quad 2332560 2403660 2476215 2550240)) (n (quad 2625750 2702760 2781285 2861340) (quad 2942940 3026100 3110835 3197160)))))) (n (n (n (n (n (quad 3285090 3374640 3465825 3558660) (quad 3653160 3749340 3847215 3946800)) (n (quad 4048109 4151156 4255955 4362519) (quad 4470861 4580994 4692930 4806681))) (n (n (quad 4922259 5039675 5158940 5280065) (quad 5403060 5527935 5654700 5783364)) (n (quad 5913936 6046425 6180839 6317186) (quad 6455474 6595710 6737901 6882054)))) (n (n (n (quad 7028175 7176270 7326345 7478405) (quad 7632455 7788500 7946544 8106591)) (n (quad 8268645 8432709 8598786 8766879) (quad 8936990 9109121 9283274 9459450))) (quadraticTree 4 9637650 180225 2025))) (quadraticTree 6 12764250 212625 2025))) (quadraticTree 8 30454650 342225 2025)) (quadraticTree 9 184160250 860625 2025))
theorem rank_eq_88_45 : buildWUTables 88 45 = (baseRank_88_45, tailRank_88_45) := by decide +kernel
private theorem baseStats_88_45 : tailBase 88 45 = (89100, 5494500, 4529580, 366913800) := by decide +kernel
private theorem plateStats_88_45 : tailPlate 88 45 = (2025, 118470) := by decide +kernel
theorem groupStats_259_88_45 : statsWU 259 88 45 = (437400, 65924550, 24906420, 11710174050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_260_88_45 : statsWU 260 88 45 = (439425, 66451050, 25024890, 11847064050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_261_88_45 : statsWU 261 88 45 = (441450, 66979575, 25143360, 11985009075) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_262_88_45 : statsWU 262 88 45 = (443475, 67510125, 25261830, 12124013175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_263_88_45 : statsWU 263 88 45 = (445500, 68042700, 25380300, 12264080400) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_264_88_45 : statsWU 264 88 45 = (447525, 68577300, 25498770, 12405214800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_265_88_45 : statsWU 265 88 45 = (449550, 69113925, 25617240, 12547420425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_266_88_45 : statsWU 266 88 45 = (451575, 69652575, 25735710, 12690701325) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_275_88_45 : statsWU 275 88 45 = (469800, 74591550, 26801940, 14029285050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_276_88_45 : statsWU 276 88 45 = (471825, 75150450, 26920410, 14183541450) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_277_88_45 : statsWU 277 88 45 = (473850, 75711375, 27038880, 14338917675) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_280_88_45 : statsWU 280 88 45 = (479925, 77406300, 27394290, 14811805800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_283_88_45 : statsWU 283 88 45 = (486000, 79119450, 27749700, 15294918150) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_284_88_45 : statsWU 284 88 45 = (488025, 79694550, 27868170, 15458246550) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_287_88_45 : statsWU 287 88 45 = (494100, 81432000, 28223580, 15955161300) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_288_88_45 : statsWU 288 88 45 = (496125, 82015200, 28342050, 16123122900) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_289_88_45 : statsWU 289 88 45 = (498150, 82600425, 28460520, 16292252925) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_290_88_45 : statsWU 290 88 45 = (500175, 83187675, 28578990, 16462555425) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_291_88_45 : statsWU 291 88 45 = (502200, 83776950, 28697460, 16634034450) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_292_88_45 : statsWU 292 88 45 = (504225, 84368250, 28815930, 16806694050) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_293_88_45 : statsWU 293 88 45 = (506250, 84961575, 28934400, 16980538275) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_294_88_45 : statsWU 294 88 45 = (508275, 85556925, 29052870, 17155571175) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)
theorem groupStats_295_88_45 : statsWU 295 88 45 = (510300, 86154300, 29171340, 17331796800) :=
  statsWU_of_cached (by decide) baseStats_88_45 plateStats_88_45 (by decide +kernel)

end Koala7000.Anchor25QCert
