-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack04171

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterGridFar7From21To24WD71 -/
section
/-! Closed checks of the height intervals for index 7 and degrees 21 through 24. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far7_21 : Contact.GridCertificate 131951 21 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨2210,1114,2185,33,2961834,1151325104516⟩,
    ⟨2156,1119,2161,31,3299020,1173677220992⟩,
    ⟨1847,1150,1937,27,3873616,1029380178281⟩,
    ⟨1739,1160,1836,22,4708708,1053246698543⟩,
    ⟨2322,1101,2394,25,4997132,1684622767468⟩]) (by decide +kernel)

theorem far7_22 : Contact.GridCertificate 131951 22 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨2053,1065,2067,30,3279193,965334764320⟩,
    ⟨1832,1086,1903,26,3864708,894373271016⟩,
    ⟨1756,1094,1849,22,4699929,945941279311⟩,
    ⟨2215,1051,2312,24,5175601,1432658849452⟩]) (by decide +kernel)

theorem far7_23 : Contact.GridCertificate 131951 23 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1961,1018,2003,28,3550280,845985202606⟩,
    ⟨1624,1047,1707,22,4272797,702530495736⟩,
    ⟨1578,1053,1663,18,5265198,768233579514⟩,
    ⟨2117,1004,2220,22,5354070,1243226059236⟩]) (by decide +kernel)

theorem far7_24 : Contact.GridCertificate 131951 24 7 (Raw.primary.price 7) :=
  grid_sound (xs:=[
    ⟨1790,982,1843,25,3776655,683600056504⟩,
    ⟨1507,1005,1579,19,4599429,585092418296⟩,
    ⟨1553,1001,1674,18,5532539,698226824822⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridFar9From3To14WD71 -/
section
/-! Closed checks of the height intervals for index 9 and degrees 3 through 14. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far9_3 : Contact.GridCertificate 131951 3 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3777,1288,3058,48,962591,3478249235670⟩,
    ⟨3777,1372,3117,49,1177405,4042518105736⟩,
    ⟨3777,1372,3142,47,1331910,4164978969308⟩,
    ⟨3777,1372,3170,46,1467292,4282843122958⟩,
    ⟨3777,1372,3200,46,1575613,4383046523323⟩,
    ⟨3773,1482,3244,48,1689064,5153488565647⟩,
    ⟨3773,1482,3274,48,1795609,5271763101562⟩,
    ⟨3715,1515,3257,48,1892692,5420821256676⟩,
    ⟨3715,1515,3272,47,1993481,5527259341987⟩,
    ⟨3715,1515,3287,46,2097701,5638632027959⟩,
    ⟨3715,1515,3083,28,2141628,5689201087685⟩]) (by decide +kernel)

theorem far9_4 : Contact.GridCertificate 131951 4 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3777,1288,3086,47,1091787,3568764117941⟩,
    ⟨3777,1372,3141,48,1292358,4139491009601⟩,
    ⟨3777,1372,3172,47,1436017,4263691278323⟩,
    ⟨3679,1445,3139,48,1553070,4532888119182⟩,
    ⟨3679,1445,3157,47,1656403,4629520302686⟩,
    ⟨3679,1445,3174,46,1759286,4726950962288⟩,
    ⟨3679,1445,3201,46,1862828,4826324978632⟩,
    ⟨3679,1445,3228,46,1962493,4926666379243⟩,
    ⟨3619,1476,3195,45,2059429,5042543585043⟩,
    ⟨3536,1520,3172,46,2160487,5189149045400⟩,
    ⟨3536,1520,3186,45,2271032,5295583737339⟩,
    ⟨3619,1476,3250,44,2320097,5307806327190⟩]) (by decide +kernel)

theorem far9_5 : Contact.GridCertificate 131951 5 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3712,1348,3064,48,1183707,3774351928968⟩,
    ⟨3712,1348,3097,46,1371395,3916017474048⟩,
    ⟨3712,1348,3127,45,1518310,4035269245222⟩,
    ⟨3712,1348,3159,45,1634478,4137366683257⟩,
    ⟨3712,1348,3174,44,1735687,4215033751858⟩,
    ⟨3588,1410,3116,45,1832665,4345719672941⟩,
    ⟨3588,1410,3130,44,1933540,4430651153696⟩,
    ⟨3588,1410,3155,44,2032730,4517954193964⟩,
    ⟨3588,1410,3167,43,2133061,4601560960023⟩,
    ⟨3444,1481,3098,44,2239813,4741307971837⟩,
    ⟨3390,1508,3086,44,2353743,4860945983789⟩,
    ⟨3390,1508,3101,43,2478867,4972073333998⟩,
    ⟨3529,1439,2964,25,2498566,4965515636399⟩]) (by decide +kernel)

theorem far9_6 : Contact.GridCertificate 131951 6 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3626,1317,3034,47,1287519,3553213493915⟩,
    ⟨3626,1317,3055,45,1474571,3652136850292⟩,
    ⟨3626,1317,3079,44,1606887,3746747706487⟩,
    ⟨3626,1317,3097,43,1720940,3827790774910⟩,
    ⟨3502,1376,3042,44,1830295,3942292314631⟩,
    ⟨3443,1404,3022,44,1926227,4026739537647⟩,
    ⟨3443,1404,3035,43,2029994,4106278690177⟩,
    ⟨3443,1404,3060,43,2132143,4190024509711⟩,
    ⟨3443,1404,3072,42,2239439,4271805580648⟩,
    ⟨3358,1444,3034,42,2348653,4372964587699⟩,
    ⟨3358,1444,3064,42,2478427,4479545192484⟩,
    ⟨3358,1444,3081,41,2620834,4591632094472⟩,
    ⟨3443,1404,3147,40,2677035,4631014155989⟩]) (by decide +kernel)

theorem far9_7 : Contact.GridCertificate 131951 7 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3545,1288,2986,45,1411842,3317344703335⟩,
    ⟨3545,1288,3003,43,1580378,3405194732797⟩,
    ⟨3545,1288,3024,42,1707603,3489208925891⟩,
    ⟨3420,1344,2966,43,1808782,3571758770500⟩,
    ⟨3420,1344,2980,42,1914541,3644693483211⟩,
    ⟨3359,1370,2959,42,2018683,3713231701837⟩,
    ⟨3359,1370,2984,42,2122777,3791003414316⟩,
    ⟨3359,1370,2996,41,2232755,3866735981667⟩,
    ⟨3359,1370,3021,41,2338783,3946457120618⟩,
    ⟨3274,1408,2985,41,2463105,4038404864394⟩,
    ⟨3274,1408,3000,40,2600041,4135190842411⟩,
    ⟨3116,1478,2916,40,2754926,4237273034346⟩,
    ⟨3359,1370,3090,38,2855504,4316843236707⟩]) (by decide +kernel)

theorem far9_8 : Contact.GridCertificate 131951 8 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3466,1259,2931,43,1510316,3077453200682⟩,
    ⟨3341,1313,2873,43,1660985,3160417934372⟩,
    ⟨3341,1313,2891,42,1781573,3235371830026⟩,
    ⟨3281,1338,2873,42,1892282,3299265275431⟩,
    ⟨3341,1313,2931,41,1998914,3376293694331⟩,
    ⟨3281,1338,2908,41,2094651,3431228667738⟩,
    ⟨3281,1338,2918,40,2196752,3495658637844⟩,
    ⟨3281,1338,2941,40,2298078,3563810312368⟩,
    ⟨3197,1375,2905,40,2419448,3643674738842⟩,
    ⟨3197,1375,2918,39,2549093,3727089820536⟩,
    ⟨3142,1397,2908,39,2693433,3811647113268⟩,
    ⟨3039,1442,2867,39,2863444,3913619945792⟩,
    ⟨3039,1442,2868,37,3033973,4028378413172⟩]) (by decide +kernel)

theorem far9_9 : Contact.GridCertificate 131951 9 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3266,1283,2805,43,1591004,2854532697749⟩,
    ⟨3391,1232,2896,40,1727973,2933339988232⟩,
    ⟨3266,1283,2843,41,1852410,2997310861882⟩,
    ⟨3207,1307,2823,41,1954782,3048676691538⟩,
    ⟨3207,1307,2835,40,2065033,3110420055311⟩,
    ⟨3266,1283,2889,39,2165251,3177435840573⟩,
    ⟨3122,1342,2818,40,2266228,3222411273553⟩,
    ⟨3122,1342,2828,39,2380171,3287090918339⟩,
    ⟨3122,1342,2839,38,2501879,3358562493146⟩,
    ⟨3066,1364,2826,38,2640164,3427734674978⟩,
    ⟨3015,1386,2820,38,2794242,3517486814819⟩,
    ⟨2964,1406,2804,37,2991321,3615492344627⟩,
    ⟨2734,1500,2679,37,3212442,3657997399031⟩]) (by decide +kernel)

theorem far9_10 : Contact.GridCertificate 131951 10 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3320,1206,2840,40,1696508,2687306346778⟩,
    ⟨3193,1255,2775,40,1837228,2732103361795⟩,
    ⟨3135,1278,2758,40,1950161,2783476095280⟩,
    ⟨3193,1255,2813,39,2058463,2851477656916⟩,
    ⟨3193,1255,2821,38,2156666,2900842267414⟩,
    ⟨3193,1255,2842,38,2252660,2954005249556⟩,
    ⟨3135,1278,2821,38,2358452,3003946364781⟩,
    ⟨3049,1311,2783,38,2485299,3051394384530⟩,
    ⟨3049,1311,2795,37,2620214,3122158540631⟩,
    ⟨2892,1372,2709,37,2770304,3158790436126⟩,
    ⟨2944,1353,2765,36,2948392,3278699720660⟩,
    ⟨2751,1427,2666,36,3175864,3323337657244⟩,
    ⟨2892,1372,2774,34,3390911,3503987480767⟩]) (by decide +kernel)

theorem far9_11 : Contact.GridCertificate 131951 11 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3124,1227,2728,40,1813631,2510793930363⟩,
    ⟨3124,1227,2739,39,1942565,2557886153235⟩,
    ⟨3124,1227,2752,38,2066333,2612759463124⟩,
    ⟨3124,1227,2759,37,2162195,2656897085479⟩,
    ⟨3124,1227,2782,37,2271251,2711446454455⟩,
    ⟨3066,1250,2760,37,2373653,2756391763504⟩,
    ⟨2981,1282,2721,37,2494301,2794674071347⟩,
    ⟨2981,1282,2732,36,2628271,2858770298247⟩,
    ⟨2927,1302,2721,36,2775334,2917544639571⟩,
    ⟨2876,1322,2699,35,2951647,2988854524393⟩,
    ⟨2683,1392,2578,34,3168820,3000520664687⟩,
    ⟨2478,1470,2460,33,3471914,3015994886512⟩,
    ⟨3066,1250,2902,32,3569380,3342150511271⟩]) (by decide +kernel)

theorem far9_12 : Contact.GridCertificate 131951 12 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨3011,1183,2644,38,1914278,2208498977576⟩,
    ⟨3011,1183,2655,37,2047087,2252610726916⟩,
    ⟨3011,1183,2663,36,2155430,2293405420401⟩,
    ⟨2953,1204,2644,36,2277763,2330487733686⟩,
    ⟨2953,1204,2651,35,2384593,2374376706947⟩,
    ⟨2953,1204,2672,35,2490624,2420863689293⟩,
    ⟨2868,1233,2633,35,2618083,2445762441810⟩,
    ⟨2868,1233,2643,34,2760432,2502806323685⟩,
    ⟨2763,1270,2596,34,2927494,2538517136096⟩,
    ⟨2763,1270,2615,33,3135123,2624828354458⟩,
    ⟨2574,1336,2503,32,3414686,2648524146917⟩,
    ⟨2488,1365,2476,31,3747849,2737781567228⟩]) (by decide +kernel)

theorem far9_13 : Contact.GridCertificate 131951 13 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨2736,1115,2424,35,1999171,1639978031908⟩,
    ⟨2736,1115,2432,34,2132388,1671776706103⟩,
    ⟨2794,1098,2482,33,2243498,1727338778800⟩,
    ⟨2736,1115,2458,33,2344559,1737419174791⟩,
    ⟨2653,1141,2416,33,2451061,1740941597674⟩,
    ⟨2653,1141,2421,32,2569942,1774738333809⟩,
    ⟨2653,1141,2446,32,2709601,1820178417979⟩,
    ⟨2550,1172,2379,31,2865583,1820279509109⟩,
    ⟨2550,1172,2412,31,3063579,1882655183861⟩,
    ⟨2409,1214,2330,30,3320142,1885384974904⟩,
    ⟨2171,1287,2168,28,3687376,1836362375108⟩,
    ⟨2501,1187,2452,28,3926318,2126553995602⟩]) (by decide +kernel)

theorem far9_14 : Contact.GridCertificate 131951 14 9 (Raw.primary.price 9) :=
  grid_sound (xs:=[
    ⟨2548,1039,2272,32,2118336,1263197453643⟩,
    ⟨2548,1039,2279,31,2263256,1288994862611⟩,
    ⟨2548,1039,2298,31,2364368,1315532761834⟩,
    ⟨2548,1039,2299,30,2466590,1335723458538⟩,
    ⟨2467,1061,2259,30,2588471,1332636199431⟩,
    ⟨2467,1061,2265,29,2729696,1363125411042⟩,
    ⟨2366,1087,2217,29,2898459,1356208950614⟩,
    ⟨2320,1101,2195,28,3099307,1382312546452⟩,
    ⟨2188,1135,2115,27,3353253,1365833623224⟩,
    ⟨2001,1186,2010,26,3739365,1337351730025⟩,
    ⟨2110,1157,2091,24,4104787,1480925618788⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridFar10From4To7WD71 -/
section
/-! Closed checks of the height intervals for index 10 and degrees 4 through 7. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far10_4 : Contact.GridCertificate 131951 4 10 (Raw.primary.price 10) :=
  grid_sound (xs:=[
    ⟨2950,1006,2400,33,1194741,1458342091383⟩,
    ⟨2879,1046,2401,33,1486446,1560433184541⟩,
    ⟨2879,1046,2418,31,1703112,1614694689625⟩,
    ⟨2787,1095,2396,32,1896840,1699466542572⟩,
    ⟨2787,1095,2416,31,2078459,1753997070914⟩,
    ⟨2787,1095,2448,31,2253221,1811624773978⟩,
    ⟨2679,1152,2397,31,2428597,1892631620832⟩,
    ⟨2743,1118,2444,30,2498566,1901328825463⟩]) (by decide +kernel)

theorem far10_5 : Contact.GridCertificate 131951 5 10 (Raw.primary.price 10) :=
  grid_sound (xs:=[
    ⟨2890,985,2373,32,1310667,1375192093095⟩,
    ⟨2815,1023,2350,31,1584787,1444952377922⟩,
    ⟨2815,1023,2377,30,1794313,1500821261980⟩,
    ⟨2724,1070,2354,31,1983720,1574695191575⟩,
    ⟨2724,1070,2372,30,2161517,1623595645713⟩,
    ⟨2680,1093,2370,30,2342601,1686604980038⟩,
    ⟨2616,1125,2352,30,2518350,1748418474705⟩,
    ⟨2680,1093,2412,29,2677035,1785696693774⟩]) (by decide +kernel)

theorem far10_6 : Contact.GridCertificate 131951 6 10 (Raw.primary.price 10) :=
  grid_sound (xs:=[
    ⟨2756,1001,2295,32,1432525,1301116565342⟩,
    ⟨2756,1001,2317,30,1695625,1353831421098⟩,
    ⟨2663,1046,2282,30,1893318,1413641485150⟩,
    ⟨2663,1046,2316,30,2088455,1466058613873⟩,
    ⟨2663,1046,2333,29,2273555,1511346499346⟩,
    ⟨2618,1068,2328,29,2448483,1563996130922⟩,
    ⟨2516,1119,2282,29,2631407,1628085846853⟩,
    ⟨2475,1138,2284,29,2834903,1684659456774⟩,
    ⟨2618,1068,2211,17,2855504,1687554918774⟩]) (by decide +kernel)

theorem far10_7 : Contact.GridCertificate 131951 7 10 (Raw.primary.price 10) :=
  grid_sound (xs:=[
    ⟨2701,981,2270,31,1554936,1230807795342⟩,
    ⟨2701,981,2286,29,1809980,1274712617599⟩,
    ⟨2606,1024,2248,29,2009725,1324294627836⟩,
    ⟨2606,1024,2281,29,2203943,1372662452293⟩,
    ⟨2562,1044,2278,29,2382424,1418630748828⟩,
    ⟨2562,1044,2291,28,2562972,1459197723134⟩,
    ⟨2497,1074,2273,28,2758873,1511199498477⟩,
    ⟨2497,1074,2288,27,2975924,1561698727986⟩,
    ⟨2562,1044,2335,26,3033973,1580248888048⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridOrdinary71 -/
section
/-! All above-threshold ordinary factors are covered by the checked intervals. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def fringe (b u : ℕ) :=
  (u=3 ∧ 14≤b ∧ b≤34) ∨
  (u=4 ∧ 16≤b ∧ b≤31) ∨
  (u=5 ∧ 18≤b ∧ b≤29) ∨
  (u=6 ∧ 20≤b ∧ b≤27) ∨
  (u=7 ∧ 21≤b ∧ b≤24) ∨
  (u=9 ∧ 3≤b ∧ b≤14) ∨
  (u=10 ∧ 4≤b ∧ b≤7)

instance : Decidable (fringe b u) := by unfold fringe;infer_instance

theorem fringe_bound (h : Raw.possible Raw.primary b u) (hr : Tests.reduced u < b) :
    fringe b u := by
  have hx : Tests.limits Raw.primary (fun b u => decide (Tests.reduced u < b → fringe b u)) =
      true := by decide +kernel
  exact of_decide_eq_true (Tests.limits_sound hx h) hr

theorem ordinary : Contact.OrdinaryTable := by
  intro b u h hr
  have hc := fringe_bound h hr
  unfold fringe at hc
  rcases hc with ⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩
  · interval_cases b
    · exact far3_14
    · exact far3_15
    · exact far3_16
    · exact far3_17
    · exact far3_18
    · exact far3_19
    · exact far3_20
    · exact far3_21
    · exact far3_22
    · exact far3_23
    · exact far3_24
    · exact far3_25
    · exact far3_26
    · exact far3_27
    · exact far3_28
    · exact far3_29
    · exact far3_30
    · exact far3_31
    · exact far3_32
    · exact far3_33
    · exact far3_34
  · interval_cases b
    · exact far4_16
    · exact far4_17
    · exact far4_18
    · exact far4_19
    · exact far4_20
    · exact far4_21
    · exact far4_22
    · exact far4_23
    · exact far4_24
    · exact far4_25
    · exact far4_26
    · exact far4_27
    · exact far4_28
    · exact far4_29
    · exact far4_30
    · exact far4_31
  · interval_cases b
    · exact far5_18
    · exact far5_19
    · exact far5_20
    · exact far5_21
    · exact far5_22
    · exact far5_23
    · exact far5_24
    · exact far5_25
    · exact far5_26
    · exact far5_27
    · exact far5_28
    · exact far5_29
  · interval_cases b
    · exact far6_20
    · exact far6_21
    · exact far6_22
    · exact far6_23
    · exact far6_24
    · exact far6_25
    · exact far6_26
    · exact far6_27
  · interval_cases b
    · exact far7_21
    · exact far7_22
    · exact far7_23
    · exact far7_24
  · interval_cases b
    · exact far9_3
    · exact far9_4
    · exact far9_5
    · exact far9_6
    · exact far9_7
    · exact far9_8
    · exact far9_9
    · exact far9_10
    · exact far9_11
    · exact far9_12
    · exact far9_13
    · exact far9_14
  · interval_cases b
    · exact far10_4
    · exact far10_5
    · exact far10_6
    · exact far10_7

end Aster71.Biv
end
end

/- AsterLow71 -/
section
/-! Exclusion of scalar packets with a positive gap of at most 880. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

theorem close_chord {fam : Family} {B V : Polynomial K} {F : Decoders} {a : ℕ} {w : K}
    (h : Chord fam.r fam.g fam.labels B V F a w)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+880) : False := by
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,τ⟩ := Coast.chord_trace (fam:=fam) ρ h lo hi
  obtain ⟨R,H,g,hh⟩ := Contact.force_terminal (E:=E) Biv.sources Biv.ordinary ρ fam
  exact τ.close g hh (Coast.plans hh.pair)

theorem positive : GoalPacket71.Exclude 1 880 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤131951 := by omega
  let fam : Family := ⟨r,g,t,hn,hm,fun {_} hz => (h.degree _ hz).trans hd,h.inj⟩
  exact close_chord (fam:=fam) h lo hi

theorem low : GoalPacket71.Low := by
  intro r g t B V F a w h hn hm lo hi
  exact positive h hn hm (by omega) hi

end Aster71
end
end

end
