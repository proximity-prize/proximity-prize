import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 60000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l

private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

def baseRank_69_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1239 2507 3812) (quad 6344 8939 11598 15476)) (n (quad 19442 23502 28765 34143) (quad 39638 46321 53140 60099))) (n (n (quad 68226 76509 84951 94539) (quad 104300 114236 125293 136537)) (n (quad 147969 160494 173217 186138) (quad 200121 214310 228704 244126)))) (n (n (n (quad 259760 275604 292442 309496) (quad 326766 344993 363442 382109)) (n (quad 401699 421512 441549 462469) (quad 483618 504990 527211 549659))) (n (n (quad 572336 595819 619535 643477) (quad 668191 693135 718311 744216)) (n (quad 770357 796727 823792 851090) (quad 878623 906808 935232 963888))))) (n (n (n (n (quad 993162 1022672 1052420 1082743) (quad 1113308 1144108 1175449 1207029)) (n (quad 1238850 1271169 1303733 1336535) (quad 1369801 1403309 1437061 1471234))) (n (n (quad 1505655 1540317 1575366 1610660) (quad 1646201 1682086 1718222 1754602)) (n (quad 1791292 1828230 1865418 1902873) (quad 1940582 1978538 2016727 2055168)))) (n (n (n (quad 2093822 2132707 2171811 2211126) (quad 2250639 2290370 2330279 2370385)) (n (quad 2410677 2451146 2491780 2532600) (quad 2573565 2614695 2655980 2697410))) (n (n (quad 2738975 2780666 2822474 2864390) (quad 2906406 2948514 2990706 3032975)) (n (quad 3075314 3117716 3160175 3202685) (quad 3245240 3287835 3330465 3373125)))))) (n (n (n (n (n (quad 3415811 3458519 3501245 3543986) (quad 3586739 3629501 3672270 3715044)) (n (quad 3757821 3800600 3843380 3886160) (quad 3928940 3971720 4014500 4057280))) (quadraticTree 4 4100060 42780 0)) (quadraticTree 5 4784540 42780 0)) (quadraticTree 6 6153500 42780 0))) (quadraticTree 8 8891420 42780 0)) (quadraticTree 9 19843100 42780 0))
def tailRank_69_30 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19568 21942 24523 27323) (quad 30351 33620 37139 40921)) (n (quad 44975 49315 53949 58892) (quad 64152 69744 75676 81964))) (n (n (quad 88615 95646 103064 110885) (quad 119117 127776 136869 146413)) (n (quad 156415 166891 177849 189305) (quad 201266 213749 226761 240318))))) (n (n (n (n (quad 254428 269107 284362 300210) (quad 316658 333722 351410 369738)) (n (quad 388713 408352 428662 449659) (quad 471351 493754 516875 540731))) (n (n (quad 565329 590685 616807 643711) (quad 671404 699903 729215 759356)) (n (quad 790334 822165 854856 888424) (quad 922876 958228 994488 1031671)))) (n (n (n (quad 1069785 1108845 1148859 1189841) (quad 1231800 1274749 1318697 1363657)) (n (quad 1409638 1456652 1504709 1553820) (quad 1603995 1655245 1707580 1761010))) (n (n (quad 1815545 1871194 1927966 1985870) (quad 2044914 2105106 2166454 2228965)) (n (quad 2292646 2357504 2423545 2490775) (quad 2559200 2628825 2699655 2771695)))))) (n (n (n (n (n (quad 2844949 2919421 2995115 3072034) (quad 3150181 3229559 3310170 3392016)) (n (quad 3475099 3559420 3644980 3731780) (quad 3819820 3909100 3999620 4091380))) (quadraticTree 4 4184380 94240 1240)) (quadraticTree 5 5841020 114080 1240)) (quadraticTree 6 10106620 153760 1240))) (quadraticTree 8 22447100 233120 1240)) (quadraticTree 9 122599420 550560 1240))
theorem rank_eq_69_30 : buildWUTables 69 30 = (baseRank_69_30, tailRank_69_30) := by decide +kernel
private theorem baseStats_69_30 : tailBase 69 30 = (42780, 2060260, 1682060, 107613400) := by decide +kernel
private theorem plateStats_69_30 : tailPlate 69 30 = (1240, 56420) := by decide +kernel
theorem groupStats_180_69_30 : statsWU 180 69 30 = (181660, 19350820, 8001100, 2405452440) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_181_69_30 : statsWU 181 69 30 = (182900, 19575260, 8057520, 2446076080) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_182_69_30 : statsWU 182 69 30 = (184140, 19800940, 8113940, 2487149840) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_183_69_30 : statsWU 183 69 30 = (185380, 20027860, 8170360, 2528676200) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_184_69_30 : statsWU 184 69 30 = (186620, 20256020, 8226780, 2570657640) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_185_69_30 : statsWU 185 69 30 = (187860, 20485420, 8283200, 2613096640) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_186_69_30 : statsWU 186 69 30 = (189100, 20716060, 8339620, 2655995680) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_187_69_30 : statsWU 187 69 30 = (190340, 20947940, 8396040, 2699357240) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_188_69_30 : statsWU 188 69 30 = (191580, 21181060, 8452460, 2743183800) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_189_69_30 : statsWU 189 69 30 = (192820, 21415420, 8508880, 2787477840) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_190_69_30 : statsWU 190 69 30 = (194060, 21651020, 8565300, 2832241840) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_191_69_30 : statsWU 191 69 30 = (195300, 21887860, 8621720, 2877478280) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_192_69_30 : statsWU 192 69 30 = (196540, 22125940, 8678140, 2923189640) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_193_69_30 : statsWU 193 69 30 = (197780, 22365260, 8734560, 2969378400) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_194_69_30 : statsWU 194 69 30 = (199020, 22605820, 8790980, 3016047040) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_195_69_30 : statsWU 195 69 30 = (200260, 22847620, 8847400, 3063198040) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_196_69_30 : statsWU 196 69 30 = (201500, 23090660, 8903820, 3110833880) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_197_69_30 : statsWU 197 69 30 = (202740, 23334940, 8960240, 3158957040) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)
theorem groupStats_198_69_30 : statsWU 198 69 30 = (203980, 23580460, 9016660, 3207570000) :=
  statsWU_of_cached (by decide) baseStats_69_30 plateStats_69_30 (by decide +kernel)

def baseRank_70_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1291 2614 3972) (quad 6614 9320 12091 16138)) (n (quad 20277 24509 30006 35620) (quad 41352 48335 55457 62719))) (n (n (quad 71215 79869 88682 98709) (quad 108910 119286 130853 142607)) (n (quad 154549 167656 180960 194462) (quad 209100 223942 238989 255140)))) (n (n (n (quad 271499 288067 305704 323551) (quad 341609 360701 380003 399519)) (n (quad 420031 440755 461692 483590) (quad 505698 528022 551268 574726))) (n (n (quad 598399 622959 647729 672717) (quad 698553 724601 750866 777944)) (n (quad 805232 832740 861022 889516) (quad 918229 947681 977343 1007227))))) (n (n (n (n (quad 1037811 1068607 1099624 1131306) (quad 1163198 1195314 1228056 1261010)) (n (quad 1294187 1327955 1361933 1396137) (quad 1430893 1465861 1501054 1536764))) (n (n (quad 1572684 1608832 1645458 1682296) (quad 1719361 1756869 1794587 1832535)) (n (quad 1870887 1909451 1948244 1987406) (quad 2026778 2066382 2106316 2146462)))) (n (n (n (quad 2186839 2227511 2268393 2309509) (quad 2350881 2392465 2434282 2476320)) (n (quad 2518569 2561016 2603684 2646528) (quad 2689570 2732799 2776204 2819774))) (n (n (quad 2863499 2907369 2951374 2995505) (quad 3039753 3084109 3128565 3173113)) (n (quad 3217745 3262454 3307233 3352075) (quad 3396974 3441924 3486919 3531954)))))) (n (n (n (n (n (quad 3577024 3622124 3667250 3712398) (quad 3757564 3802745 3847938 3893140)) (n (quad 3938349 3983563 4028780 4073999) (quad 4119219 4164439 4209659 4254879))) (quadraticTree 4 4300099 45220 0)) (quadraticTree 5 5023619 45220 0)) (quadraticTree 6 6470659 45220 0))) (quadraticTree 8 9364739 45220 0)) (quadraticTree 9 20941059 45220 0))
def tailRank_70_33 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27338) (quad 30378 33662 37203 41011)) (n (quad 45100 49480 54165 59165) (quad 64494 70162 76183 82567))) (n (n (quad 89328 96476 104025 111985) (quad 120370 129190 138459 148187)) (n (quad 158388 169072 180253 191941) (quad 204150 216890 230175 244015))))) (n (n (n (n (quad 258424 273412 288993 305177) (quad 321978 339406 357475 376195)) (n (quad 395580 415640 436389 457837) (quad 479998 502882 526503 550871))) (n (n (quad 576000 601900 628585 656065) (quad 684354 713462 743403 774187)) (n (quad 805828 838336 871725 906005) (quad 941190 977290 1014319 1052287)))) (n (n (n (quad 1091208 1131092 1171953 1213801) (quad 1256650 1300510 1345395 1391315)) (n (quad 1438283 1486310 1535408 1585588) (quad 1636862 1689241 1742736 1797358))) (n (n (quad 1853117 1910023 1968086 2027315) (quad 2087719 2149307 2212087 2276067)) (n (quad 2341255 2407658 2475283 2544137) (quad 2614226 2685556 2758133 2831962)))))) (n (n (n (n (n (quad 2907048 2983396 3061010 3139894) (quad 3220052 3301487 3384202 3468200)) (n (quad 3553483 3640053 3727912 3817061) (quad 3907501 3999233 4092257 4186573))) (quadraticTree 4 4282181 96900 1292)) (quadraticTree 5 5987621 117572 1292)) (quadraticTree 6 10390757 158916 1292))) (quadraticTree 8 23166053 241604 1292)) (quadraticTree 9 127187557 572356 1292))
theorem rank_eq_70_33 : buildWUTables 70 33 = (baseRank_70_33, tailRank_70_33) := by decide +kernel
private theorem baseStats_70_33 : tailBase 70 33 = (45220, 2211581, 1820037, 117237049) := by decide +kernel
private theorem plateStats_70_33 : tailPlate 70 33 = (1292, 59993) := by decide +kernel
theorem groupStats_244_70_33 : statsWU 244 70 33 = (271320, 37709281, 12318812, 6267383149) :=
  statsWU_of_cached (by decide) baseStats_70_33 plateStats_70_33 (by decide +kernel)

def baseRank_89_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2057 4154 6297) (quad 10487 14760 19117 25513)) (n (quad 32028 38666 47329 56147) (quad 65122 76107 87279 98640))) (n (n (quad 111993 125562 139349 155107) (quad 171107 187351 205542 223998)) (n (quad 242721 263364 284292 305507) (quad 328612 352019 375730 401298)))) (n (n (n (quad 427182 453384 481407 509757) (quad 538436 568897 599693 630826)) (n (quad 663699 696912 730467 765718) (quad 801312 837253 874844 912782))) (n (n (quad 951069 990962 1031202 1071796) (quad 1113947 1156449 1199304 1243672)) (n (quad 1288388 1333462 1379998 1426886) (quad 1474130 1522792 1571803 1621175))))) (n (n (n (n (quad 1671914 1723006 1774457 1827231) (quad 1880355 1933843 1988603 2043717)) (n (quad 2099193 2155897 2212952 2270374) (quad 2328973 2387927 2447246 2507698))) (n (n (quad 2568502 2629676 2691932 2754544) (quad 2817524 2881542 2945913 3010657)) (n (quad 3076388 3142476 3208935 3276337) (quad 3344093 3412225 3481249 3550631)))) (n (n (n (quad 3620387 3690991 3761950 3833288) (quad 3905423 3977917 4050788 4124412)) (n (quad 4198392 4272754 4347818 4423242) (quad 4499046 4575508 4652327 4729531))) (n (n (quad 4807342 4885514 4964069 5043187) (quad 5122663 5202527 5282903 5363641)) (n (quad 5444765 5526357 5608308 5690650) (quad 5773409 5856531 5940042 6023926)))))) (n (n (n (n (n (quad 6108171 6192761 6277723 6363002) (quad 6448625 6534577 6620845 6707414)) (n (quad 6794312 6881483 6968955 7056714) (quad 7144746 7233038 7321577 7410350))) (n (n (quad 7499345 7588550 7677953 7767543) (quad 7857309 7947240 8037326 8127557)) (n (quad 8217923 8308415 8399024 8489741) (quad 8580558 8671467 8762460 8853530)))) (n (n (n (quad 8944670 9035873 9127133 9218444) (quad 9309800 9401196 9492627 9584088)) (n (quad 9675575 9767084 9858611 9950153) (quad 10041707 10133270 10224840 10316415))) (n (n (quad 10407993 10499573 10591154 10682735) (quad 10774316 10865897 10957478 11049059)) (n (quad 11140640 11232221 11323802 11415383) (quad 11506964 11598545 11690126 11781707))))) (quadraticTree 6 11873288 91581 0))) (quadraticTree 8 17734472 91581 0)) (quadraticTree 9 41179208 91581 0))
def tailRank_89_41 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59339) (quad 64737 70492 76620 83134))) (n (n (quad 90050 97381 105144 113351) (quad 122020 131163 140798 150937)) (n (quad 161599 172795 184544 196858) (quad 209755 223247 237353 252084))))) (n (n (n (n (quad 267459 283490 300195 317586) (quad 335682 354494 374041 394335)) (n (quad 415394 437230 459862 483301) (quad 507566 532669 558628 585455))) (n (n (quad 613169 641781 671310 701768) (quad 733173 765537 798879 833210)) (n (quad 868549 904908 942305 980752) (quad 1020268 1060864 1102559 1145365)))) (n (n (n (quad 1189300 1234376 1280612 1328019) (quad 1376616 1426415 1477434 1529685)) (n (quad 1583187 1637951 1693996 1751334) (quad 1809983 1869955 1931269 1993936))) (n (n (quad 2057975 2123398 2190223 2258462) (quad 2328134 2399250 2471829 2545883)) (n (quad 2621430 2698482 2777058 2857169) (quad 2938834 3022065 3106880 3193291)))))) (n (n (n (n (n (quad 3281316 3370967 3462261 3555211) (quad 3649833 3746140 3844148 3943870)) (n (quad 4045321 4148515 4253466 4360188) (quad 4468695 4579000 4691116 4805056))) (n (n (quad 4920832 5038456 5157940 5279295) (quad 5402532 5527662 5654695 5783641)) (n (quad 5914510 6047311 6182053 6318745) (quad 6457395 6598011 6740601 6885172)))) (n (n (n (quad 7031731 7180285 7330840 7483402) (quad 7637977 7794570 7953186 8113830)) (n (quad 8276506 8441218 8607970 8776765) (quad 8947606 9120496 9295437 9472431))) (n (n (quad 9651480 9832585 10015747 10200967) (quad 10388245 10577581 10768975 10962427)) (n (quad 11157937 11355505 11555131 11756815) (quad 11960557 12166357 12374215 12584131))))) (quadraticTree 6 12796105 214032 2058))) (quadraticTree 8 30643081 345744 2058)) (quadraticTree 9 186326665 872592 2058))
theorem rank_eq_89_41 : buildWUTables 89 41 = (baseRank_89_41, tailRank_89_41) := by decide +kernel
private theorem baseStats_89_41 : tailBase 89 41 = (91581, 5710264, 4689636, 385645876) := by decide +kernel
private theorem plateStats_89_41 : tailPlate 89 41 = (2058, 121429) := by decide +kernel
theorem groupStats_254_89_41 : statsWU 254 89 41 = (433209, 64299466, 24846850, 11218157314) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_255_89_41 : statsWU 255 89 41 = (435267, 64824256, 24968279, 11351978764) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_256_89_41 : statsWU 256 89 41 = (437325, 65351104, 25089708, 11486851852) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_257_89_41 : statsWU 257 89 41 = (439383, 65880010, 25211137, 11622780694) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_258_89_41 : statsWU 258 89 41 = (441441, 66410974, 25332566, 11759769406) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_259_89_41 : statsWU 259 89 41 = (443499, 66943996, 25453995, 11897822104) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_260_89_41 : statsWU 260 89 41 = (445557, 67479076, 25575424, 12036942904) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_261_89_41 : statsWU 261 89 41 = (447615, 68016214, 25696853, 12177135922) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_262_89_41 : statsWU 262 89 41 = (449673, 68555410, 25818282, 12318405274) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_263_89_41 : statsWU 263 89 41 = (451731, 69096664, 25939711, 12460755076) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_264_89_41 : statsWU 264 89 41 = (453789, 69639976, 26061140, 12604189444) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_265_89_41 : statsWU 265 89 41 = (455847, 70185346, 26182569, 12748712494) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_266_89_41 : statsWU 266 89 41 = (457905, 70732774, 26303998, 12894328342) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_267_89_41 : statsWU 267 89 41 = (459963, 71282260, 26425427, 13041041104) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_268_89_41 : statsWU 268 89 41 = (462021, 71833804, 26546856, 13188854896) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_269_89_41 : statsWU 269 89 41 = (464079, 72387406, 26668285, 13337773834) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_270_89_41 : statsWU 270 89 41 = (466137, 72943066, 26789714, 13487802034) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_271_89_41 : statsWU 271 89 41 = (468195, 73500784, 26911143, 13638943612) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_272_89_41 : statsWU 272 89 41 = (470253, 74060560, 27032572, 13791202684) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_275_89_41 : statsWU 275 89 41 = (476427, 75752236, 27396859, 14254726024) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_276_89_41 : statsWU 276 89 41 = (478485, 76320244, 27518288, 14411496232) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_277_89_41 : statsWU 277 89 41 = (480543, 76890310, 27639717, 14569404514) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_287_89_41 : statsWU 287 89 41 = (501123, 82704160, 28854007, 16211986924) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_288_89_41 : statsWU 288 89 41 = (503181, 83296864, 28975436, 16382685676) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_295_89_41 : statsWU 295 89 41 = (517587, 87503416, 29825439, 17611056484) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_296_89_41 : statsWU 296 89 41 = (519645, 88112584, 29946868, 17791370212) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_297_89_41 : statsWU 297 89 41 = (521703, 88723810, 30068297, 17972904334) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)
theorem groupStats_298_89_41 : statsWU 298 89 41 = (523761, 89337094, 30189726, 18155662966) :=
  statsWU_of_cached (by decide) baseStats_89_41 plateStats_89_41 (by decide +kernel)

def baseRank_90_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 2114 4271 6472) (quad 10782 15176 19655 26235)) (n (quad 32937 39762 48677 57749) (quad 66979 78285 89780 101465))) (n (n (quad 115209 129171 143352 159572) (quad 176036 192745 211470 230462)) (n (quad 249722 270972 292509 314334) (quad 338120 362210 386605 412929)))) (n (n (n (quad 439571 466532 495387 524571) (quad 554085 585455 617162 649207)) (n (quad 683067 717269 751814 788130) (quad 824790 861795 900525 939599))) (n (n (quad 979020 1020118 1061561 1103351) (quad 1146772 1190537 1234651 1280348)) (n (quad 1326390 1372781 1420709 1468981) (quad 1517604 1567716 1618173 1668981))))) (n (n (n (n (quad 1721232 1773827 1826775 1881118) (quad 1935806 1990847 2047237 2103971)) (n (quad 2161060 2219450 2278185 2337275) (quad 2397620 2458309 2519355 2581608))) (n (n (quad 2644206 2707161 2771277 2835737) (quad 2900556 2966488 3032765 3099401)) (n (quad 3167104 3235151 3303559 3372986) (quad 3442758 3512891 3583997 3655447)))) (n (n (n (quad 3727260 3799998 3873081 3946527) (quad 4020852 4095521 4170555 4246420)) (n (quad 4322630 4399205 4476565 4554269) (quad 4632340 4711148 4790301 4869821))) (n (n (quad 4950032 5030587 5111511 5193078) (quad 5274990 5357271 5440149 5523371)) (n (quad 5606964 5691106 5775593 5860451) (quad 5945812 6031517 6117595 6204128)))))) (n (n (n (n (n (quad 6291006 6378257 6465917 6553921) (quad 6642300 6731040 6820125 6909585)) (n (quad 6999360 7089480 7179930 7270695) (quad 7361761 7453114 7544740 7636626))) (n (n (quad 7728759 7821126 7913715 8006514) (quad 8099511 8192695 8286055 8379580)) (n (quad 8473260 8567085 8661045 8755131) (quad 8849334 8943645 9038056 9132559)))) (n (n (n (quad 9227146 9321810 9416544 9511341) (quad 9606195 9701100 9796050 9891040)) (n (quad 9986065 10081120 10176201 10271304) (quad 10366425 10461561 10556709 10651866))) (n (n (quad 10747030 10842199 10937371 11032545) (quad 11127720 11222895 11318070 11413245)) (n (quad 11508420 11603595 11698770 11793945) (quad 11889120 11984295 12079470 12174645))))) (quadraticTree 6 12269820 95175 0))) (quadraticTree 8 18361020 95175 0)) (quadraticTree 9 42725820 95175 0))
def tailRank_90_44 : BTree Nat := (n (n (n (n (n (n (n (n (quad 0 1 4 10) (quad 21 39 66 105)) (n (quad 159 231 325 445) (quad 595 780 1005 1275))) (n (n (quad 1596 1974 2415 2926) (quad 3514 4186 4950 5814)) (n (quad 6786 7875 9090 10440) (quad 11935 13585 15400 17391)))) (n (n (n (quad 19569 21945 24531 27339) (quad 30381 33670 37219 41041)) (n (quad 45150 49560 54285 59340) (quad 64740 70500 76635 83161))) (n (n (quad 90092 97445 105234 113475) (quad 122183 131374 141062 151264)) (n (quad 161994 173268 185101 197509) (quad 210506 224109 238332 253191))))) (n (n (n (n (quad 268701 284878 301736 319292) (quad 337560 356556 376295 396793)) (n (quad 418064 440125 462990 486675) (quad 511195 536566 562802 589920))) (n (n (quad 617934 646860 676713 707509) (quad 739262 771989 805704 840423)) (n (quad 876161 912934 950756 989644) (quad 1029612 1070676 1112851 1156153)))) (n (n (n (quad 1200596 1246197 1292970 1340931) (quad 1390095 1440478 1492094 1544960)) (n (quad 1599090 1654500 1711205 1769221) (quad 1828562 1889245 1951284 2014695))) (n (n (quad 2079493 2145694 2213312 2282364) (quad 2352864 2424828 2498271 2573209)) (n (quad 2649656 2727629 2807142 2888211) (quad 2970851 3055078 3140906 3228352)))))) (n (n (n (n (n (quad 3317430 3408156 3500545 3594613) (quad 3690374 3787845 3887040 3987975)) (n (quad 4090665 4195125 4301370 4409415) (quad 4519274 4630961 4744490 4859874))) (n (n (quad 4977126 5096259 5217285 5340216) (quad 5465064 5591840 5720555 5851220)) (n (quad 5983845 6118440 6255015 6393579) (quad 6534141 6676710 6821294 6967901)))) (n (n (n (quad 7116539 7267215 7419936 7574709) (quad 7731540 7890435 8051400 8214440)) (n (quad 8379560 8546765 8716059 8887446) (quad 9060930 9236514 9414201 9593994))) (n (n (quad 9775895 9959906 10146029 10334265) (quad 10524615 10717080 10911660 11108355)) (n (quad 11307165 11508090 11711130 11916285) (quad 12123555 12332940 12544440 12758055))))) (quadraticTree 6 12973785 217845 2115))) (quadraticTree 8 31179705 353205 2115)) (quadraticTree 9 190633785 894645 2115))
theorem rank_eq_90_44 : buildWUTables 90 44 = (baseRank_90_44, tailRank_90_44) := by decide +kernel
private theorem baseStats_90_44 : tailBase 90 44 = (95175, 6003780, 4947735, 410101320) := by decide +kernel
private theorem plateStats_90_44 : tailPlate 90 44 = (2115, 126525) := by decide +kernel
theorem groupStats_278_90_44 : statsWU 278 90 44 = (494910, 79555020, 28860960, 15133407330) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_279_90_44 : statsWU 279 90 44 = (497025, 80145105, 28987485, 15298041045) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_280_90_44 : statsWU 280 90 44 = (499140, 80737305, 29114010, 15463857045) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_281_90_44 : statsWU 281 90 44 = (501255, 81331620, 29240535, 15630859560) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_282_90_44 : statsWU 282 90 44 = (503370, 81928050, 29367060, 15799052820) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_283_90_44 : statsWU 283 90 44 = (505485, 82526595, 29493585, 15968441055) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_284_90_44 : statsWU 284 90 44 = (507600, 83127255, 29620110, 16139028495) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_285_90_44 : statsWU 285 90 44 = (509715, 83730030, 29746635, 16310819370) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_286_90_44 : statsWU 286 90 44 = (511830, 84334920, 29873160, 16483817910) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_287_90_44 : statsWU 287 90 44 = (513945, 84941925, 29999685, 16658028345) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_288_90_44 : statsWU 288 90 44 = (516060, 85551045, 30126210, 16833454905) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_289_90_44 : statsWU 289 90 44 = (518175, 86162280, 30252735, 17010101820) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_290_90_44 : statsWU 290 90 44 = (520290, 86775630, 30379260, 17187973320) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_291_90_44 : statsWU 291 90 44 = (522405, 87391095, 30505785, 17367073635) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_292_90_44 : statsWU 292 90 44 = (524520, 88008675, 30632310, 17547406995) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_293_90_44 : statsWU 293 90 44 = (526635, 88628370, 30758835, 17728977630) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_294_90_44 : statsWU 294 90 44 = (528750, 89250180, 30885360, 17911789770) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_295_90_44 : statsWU 295 90 44 = (530865, 89874105, 31011885, 18095847645) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_296_90_44 : statsWU 296 90 44 = (532980, 90500145, 31138410, 18281155485) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_297_90_44 : statsWU 297 90 44 = (535095, 91128300, 31264935, 18467717520) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)
theorem groupStats_298_90_44 : statsWU 298 90 44 = (537210, 91758570, 31391460, 18655537980) :=
  statsWU_of_cached (by decide) baseStats_90_44 plateStats_90_44 (by decide +kernel)

end Koala7000.Anchor25QCert
