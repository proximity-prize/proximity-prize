-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack04071

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterGridFar3From28To34WD71 -/
section
/-! Closed checks of the height intervals for index 3 and degrees 28 through 34. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far3_28 : Contact.GridCertificate 131951 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4030,52,4417620,19973902035096⟩,
    ⟨3777,2660,4040,44,5329079,26338541807969⟩,
    ⟨3777,1792,4316,50,5532539,11009641842641⟩]) (by decide +kernel)

theorem far3_29 : Contact.GridCertificate 131951 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4025,50,4584339,20616125055693⟩,
    ⟨3777,2660,4029,42,5549269,27254873549750⟩,
    ⟨3777,1792,4331,49,5711008,11299024168694⟩]) (by decide +kernel)

theorem far3_30 : Contact.GridCertificate 131951 30 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4017,48,4753105,21271834581528⟩,
    ⟨3777,2660,4010,40,5754149,28112072665020⟩,
    ⟨3777,1792,4317,47,5889477,11621304876311⟩]) (by decide +kernel)

theorem far3_31 : Contact.GridCertificate 131951 31 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4029,47,4908704,21844764914340⟩,
    ⟨3777,2660,4022,39,5969811,28990676466524⟩,
    ⟨3777,1792,4340,46,6067946,11994620731679⟩]) (by decide +kernel)

theorem far3_32 : Contact.GridCertificate 131951 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2660,4016,45,5081033,25580808304425⟩,
    ⟨3777,2660,4031,38,6181816,29856790386753⟩,
    ⟨3777,1792,4360,45,6246415,12364137245052⟩]) (by decide +kernel)

theorem far3_33 : Contact.GridCertificate 131951 33 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3777,2520,4025,44,5243458,23120425136570⟩,
    ⟨3777,2660,4007,36,6424296,30818280861714⟩,
    ⟨3777,1792,3913,31,6424884,12757604056517⟩]) (by decide +kernel)

theorem far3_34 : Contact.GridCertificate 131951 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨809,522,858,9,5810629,45138069118⟩,
    ⟨809,384,911,9,6603353,25450761486⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridFar4From16To31WD71 -/
section
/-! Closed checks of the height intervals for index 4 and degrees 16 through 31. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far4_16 : Contact.GridCertificate 131951 16 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2240,3869,86,2215936,9610862027347⟩,
    ⟨3777,2436,4058,89,2533938,12698110450497⟩,
    ⟨3777,2520,4038,76,2974693,15148015876732⟩,
    ⟨3777,2660,4057,66,3520016,19277225639514⟩,
    ⟨3777,1792,4073,64,3569380,8228894070695⟩]) (by decide +kernel)

theorem far4_17 : Contact.GridCertificate 131951 17 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2352,4017,84,2609086,11963337344348⟩,
    ⟨3777,2520,4026,73,3072981,15533033372567⟩,
    ⟨3777,2660,4041,63,3648418,19851656938878⟩,
    ⟨3777,1792,4083,62,3747849,8479878789269⟩]) (by decide +kernel)

theorem far4_18 : Contact.GridCertificate 131951 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2436,4011,79,2776796,13484424686797⟩,
    ⟨3777,2520,4031,69,3276995,16296971980048⟩,
    ⟨3777,2660,4038,59,3902673,20918000160092⟩,
    ⟨3777,1792,3675,40,3926318,8863207215553⟩]) (by decide +kernel)

theorem far4_19 : Contact.GridCertificate 131951 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2436,3998,74,2947406,14062207978803⟩,
    ⟨3777,2520,4030,65,3489104,17091260095232⟩,
    ⟨3777,2436,4128,60,4104787,17916740217603⟩]) (by decide +kernel)

theorem far4_20 : Contact.GridCertificate 131951 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2436,3993,70,3115225,14639944461657⟩,
    ⟨3777,2520,4020,61,3701533,17890379246096⟩,
    ⟨3777,2436,4237,62,4283256,18643663350131⟩]) (by decide +kernel)

theorem far4_21 : Contact.GridCertificate 131951 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,3997,67,3275202,16403257433620⟩,
    ⟨3777,2520,4019,58,3901279,18643019171979⟩,
    ⟨3777,2072,4235,59,4461725,13464128640414⟩]) (by decide +kernel)

theorem far4_22 : Contact.GridCertificate 131951 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2436,3997,64,3438862,15770111130150⟩,
    ⟨3777,2520,4033,56,4095675,19371905611283⟩,
    ⟨3777,2072,4214,56,4640194,13870754562230⟩]) (by decide +kernel)

theorem far4_23 : Contact.GridCertificate 131951 23 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2436,3993,61,3606213,16356689973361⟩,
    ⟨3777,2520,4024,53,4308781,20178109948773⟩,
    ⟨3777,2072,4212,54,4818663,14273644194301⟩]) (by decide +kernel)

theorem far4_24 : Contact.GridCertificate 131951 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2436,4002,59,3764560,16909126391670⟩,
    ⟨3777,2520,4029,51,4505989,20915228810726⟩,
    ⟨3777,2072,4206,52,4997132,14674427368899⟩]) (by decide +kernel)

theorem far4_25 : Contact.GridCertificate 131951 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,3989,56,3934273,18918807333217⟩,
    ⟨3777,2520,4032,49,4711837,21685457317907⟩,
    ⟨3777,2072,4229,51,5175601,15118307073037⟩]) (by decide +kernel)

theorem far4_26 : Contact.GridCertificate 131951 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,3992,54,4099086,19544901330819⟩,
    ⟨3777,2520,4031,47,4919302,22465157485319⟩,
    ⟨3777,2072,4185,48,5354070,15493946489752⟩]) (by decide +kernel)

theorem far4_27 : Contact.GridCertificate 131951 27 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,3991,52,4262184,20166638266850⟩,
    ⟨3777,2520,4026,45,5129294,23251095868086⟩,
    ⟨3777,1792,4286,49,5532539,11497391993492⟩]) (by decide +kernel)

theorem far4_28 : Contact.GridCertificate 131951 28 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,4009,51,4417491,20745010196626⟩,
    ⟨3777,2660,4040,44,5312571,27099932590435⟩,
    ⟨3777,1792,4236,46,5711008,11768093320050⟩]) (by decide +kernel)

theorem far4_29 : Contact.GridCertificate 131951 29 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,4003,49,4584719,21383725197533⟩,
    ⟨3777,2660,4029,42,5529550,28036796559213⟩,
    ⟨3777,1792,4282,46,5889477,12081039487350⟩]) (by decide +kernel)

theorem far4_30 : Contact.GridCertificate 131951 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,3994,47,4754428,22033499819360⟩,
    ⟨3766,2652,4004,40,5741434,28600768345039⟩,
    ⟨3777,1792,4256,44,6067946,12351667321363⟩]) (by decide +kernel)

theorem far4_31 : Contact.GridCertificate 131951 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3777,2520,4006,46,4913183,22624540102426⟩,
    ⟨3640,2563,3885,38,5928621,25591144459536⟩,
    ⟨3777,1792,4264,43,6246415,12648969685023⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridFar5From18To29WD71 -/
section
/-! Closed checks of the height intervals for index 5 and degrees 18 through 29. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far5_18 : Contact.GridCertificate 131951 18 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3777,2072,3834,74,2489647,9412153244751⟩,
    ⟨3777,2352,3956,74,2814789,13375064236289⟩,
    ⟨3777,2436,4014,67,3313111,16042702770038⟩,
    ⟨3777,2520,4031,58,3934041,19454146335505⟩,
    ⟨3777,1792,4019,54,4104787,9549708490356⟩]) (by decide +kernel)

theorem far5_19 : Contact.GridCertificate 131951 19 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3777,2352,3998,74,2912154,13756968643730⟩,
    ⟨3777,2436,4000,64,3438931,16470215244086⟩,
    ⟨3484,2454,3705,51,4097003,16354633007334⟩,
    ⟨3777,1792,4022,52,4283256,9839373366719⟩]) (by decide +kernel)

theorem far5_20 : Contact.GridCertificate 131951 20 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3695,2301,3881,67,3093639,13057991603677⟩,
    ⟨3468,2314,3683,56,3661640,13183066000274⟩,
    ⟨3300,2324,3523,46,4378311,13825780102720⟩,
    ⟨3777,1792,4059,51,4461725,10208646511750⟩]) (by decide +kernel)

theorem far5_21 : Contact.GridCertificate 131951 21 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3509,2185,3694,61,3266637,11016616443633⟩,
    ⟨3293,2197,3491,50,3893579,11189185111937⟩,
    ⟨3397,2191,3636,45,4640194,13391696884691⟩]) (by decide +kernel)

theorem far5_22 : Contact.GridCertificate 131951 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3134,2091,3298,52,3438050,8445015974517⟩,
    ⟨3134,2091,3317,45,4115446,9556441664000⟩,
    ⟨3234,2085,3563,45,4818663,11362460492059⟩]) (by decide +kernel)

theorem far5_23 : Contact.GridCertificate 131951 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3189,1986,3345,50,3614003,8048205332490⟩,
    ⟨2991,1995,3167,41,4336627,8230234373561⟩,
    ⟨3583,1965,3987,49,4997132,12405742082859⟩]) (by decide +kernel)

theorem far5_24 : Contact.GridCertificate 131951 24 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨3049,1898,3199,46,3773299,6925409132300⟩,
    ⟨2718,1914,2885,36,4544226,6559081137052⟩,
    ⟨3428,1880,3801,45,5175601,10639990412295⟩]) (by decide +kernel)

theorem far5_25 : Contact.GridCertificate 131951 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2828,1824,2968,41,3950507,5726059882198⟩,
    ⟨2604,1834,2765,33,4776857,5736226975963⟩,
    ⟨3286,1803,3650,42,5354070,9224829909365⟩]) (by decide +kernel)

theorem far5_26 : Contact.GridCertificate 131951 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2713,1750,2851,38,4122147,5001215442327⟩,
    ⟨2498,1759,2643,30,5006420,5030480842734⟩,
    ⟨3155,1731,3470,38,5532539,8017747258881⟩]) (by decide +kernel)

theorem far5_27 : Contact.GridCertificate 131951 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2527,1686,2653,34,4297492,4182807827612⟩,
    ⟨2527,1686,2671,29,5240351,4829418334181⟩,
    ⟨3035,1665,3318,35,5711008,7002437531333⟩]) (by decide +kernel)

theorem far5_28 : Contact.GridCertificate 131951 28 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2432,1623,2563,32,4463947,3691584838972⟩,
    ⟨2432,1623,2575,27,5468911,4278668234148⟩,
    ⟨3344,1587,3698,38,5889477,7686909479918⟩]) (by decide +kernel)

theorem far5_29 : Contact.GridCertificate 131951 29 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2227,1568,2338,28,4630092,3011379077203⟩,
    ⟨2345,1564,2478,25,5681141,3801522275277⟩,
    ⟨3227,1531,3544,35,6067946,6796299006605⟩]) (by decide +kernel)

end Aster71.Biv
end
end

/- AsterGridFar6From20To27WD71 -/
section
/-! Closed checks of the height intervals for index 6 and degrees 20 through 27. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem far6_20 : Contact.GridCertificate 131951 20 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2997,1555,3011,50,2825658,3808104551814⟩,
    ⟨2668,1582,2781,45,3234812,3460763921329⟩,
    ⟨2404,1604,2550,37,3842012,3268264805868⟩,
    ⟨2289,1612,2434,30,4640194,3424115977553⟩]) (by decide +kernel)

theorem far6_21 : Contact.GridCertificate 131951 21 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2591,1498,2705,44,3208875,2917973197238⟩,
    ⟨2351,1516,2486,36,3817177,2768219062520⟩,
    ⟨2173,1530,2293,28,4609203,2766670186638⟩,
    ⟨3080,1461,3254,37,4818663,4931191528115⟩]) (by decide +kernel)

theorem far6_22 : Contact.GridCertificate 131951 22 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2469,1427,2563,39,3429788,2487511391344⟩,
    ⟨2172,1449,2292,31,4107466,2274567902972⟩,
    ⟨2068,1456,2188,25,4994846,2401154908024⟩,
    ⟨3346,1364,3153,24,4997132,5097692963833⟩]) (by decide +kernel)

theorem far6_23 : Contact.GridCertificate 131951 23 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2204,1373,2302,34,3613556,1918395942537⟩,
    ⟨1972,1389,2088,27,4354965,1811855897219⟩,
    ⟨2135,1377,2322,27,5175601,2325474549897⟩]) (by decide +kernel)

theorem far6_24 : Contact.GridCertificate 131951 24 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2108,1313,2199,31,3799621,1655617145135⟩,
    ⟨2041,1316,2148,26,4619312,1781164205034⟩,
    ⟨2362,1296,2552,28,5354070,2521485182469⟩]) (by decide +kernel)

theorem far6_25 : Contact.GridCertificate 131951 25 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨2111,1252,2205,30,3957291,1538642163663⟩,
    ⟨1895,1265,1990,23,4846516,1475176078346⟩,
    ⟨2264,1242,2445,26,5532539,2176658652011⟩]) (by decide +kernel)

theorem far6_26 : Contact.GridCertificate 131951 26 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1937,1206,2013,26,4159232,1248491791082⟩,
    ⟨1818,1213,1909,21,5123393,1296895564803⟩,
    ⟨2175,1193,2338,24,5711008,1888835975506⟩]) (by decide +kernel)

theorem far6_27 : Contact.GridCertificate 131951 27 6 (Raw.primary.price 6) :=
  grid_sound (xs:=[
    ⟨1747,1166,1824,23,4326562,988965330172⟩,
    ⟨1802,1162,1890,20,5330185,1193919315836⟩,
    ⟨2091,1147,2234,22,5889477,1648746470145⟩]) (by decide +kernel)

end Aster71.Biv
end
end

end
