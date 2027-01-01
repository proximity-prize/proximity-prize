import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.MoveBridge18
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
namespace Aster71.Swell.MarkMove18
private theorem high18_6 : Reach18.High 18 6 0xc1fa6924bc8000 2836037 := by
  refine ⟨by decide,by decide +kernel,[⟨2238,1343,2261,37,2883476,1642536776680⟩,⟨1447,881,1477,24,2952316,302060492520⟩,⟨1846,1160,1895,30,3076184,882104964727⟩,⟨2971,1955,3103,48,3292482,6868677813211⟩,⟨4905,3375,5196,76,3609446,60083001019001⟩,⟨3522,2518,3876,54,4279080,19149988696542⟩],?_⟩
  decide +kernel
private def rb18r0 : MarkRate := ⟨7446,2554,14964,1977456310⟩
private theorem goodb18r0 : (rb18r0).Valid 18 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤16 at hn
  interval_cases d
  · exact ⟨5000,0,10000,1,by decide +kernel⟩
  · exact ⟨12338,216,75324,5,by decide +kernel⟩
  · exact ⟨17338,180,105972,7,by decide +kernel⟩
  · exact ⟨5000,0,62662,3,by decide +kernel⟩
  · exact ⟨1250,0,26304,1,by decide +kernel⟩
  · exact ⟨1000,0,31554,1,by decide +kernel⟩
  · exact ⟨1000,0,31554,1,by decide +kernel⟩
  · exact ⟨2500,0,110324,3,by decide +kernel⟩
  · exact ⟨2494,0,110600,3,by decide +kernel⟩
  · exact ⟨5000,0,295756,7,by decide +kernel⟩
  · exact ⟨625,0,47608,1,by decide +kernel⟩
  · exact ⟨5000,0,475972,9,by decide +kernel⟩
  · exact ⟨5000,0,475972,9,by decide +kernel⟩
  · exact ⟨500,0,58162,1,by decide +kernel⟩
  · exact ⟨5000,0,699282,11,by decide +kernel⟩
private theorem grantb18r0d2 : Info 2 18 6 0xc1fa6924bc8000 0xc1fa6924bc8000 54543292628 ⟨6,34,7,2,2,88301⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,437,7391949,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r0d2_1 : Scope 2 18 6 0xc1fa6924bc8000 0 2376432 2836037 0 0 ⟨10000,36932551592,14964,36882180960,0,0⟩ :=
  grantb18r0d2.paid ⟨⟨720000,346835,1845286,589309,3708,0,⟨0x141185c5ce562bd4860,0x109a4c3c84b6053c57,0⟩⟩,⟨0x5be54d84ddfecf26b420b,223263832,(Aster71.Swell.mesh18 69367 2 2 86654954 29842973 [4685864,1314288])⟩⟩ Kq
theorem scopeb18r0d2 : Scope 2 18 6 0xc1fa6924bc8000 0 2376432 2836037 0 0 ⟨10000,36932551592,14964,36882180960,0,0⟩ :=
  entryb18r0d2_1
private theorem grantb18r0d3 : Info 3 18 6 0xc1fa6924bc8000 0xc1f080ad6097f0 54532398588 ⟨6,32,4,1,2,88489⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,719,12174974,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r0d3_1 : Scope 3 18 6 0xc1fa6924bc8000 0 2376432 2836037 0 0 ⟨10000,36932551592,14964,36882180960,0,0⟩ :=
  grantb18r0d3.paid ⟨⟨511000,243385,2502045,415022,2435,0,⟨0x4ded085ddc54c093bd,0x434a42bf6859e61c6,0⟩⟩,⟨0x1b4a5c48affcdc6834f2e,286350279,(Aster71.Swell.mesh18 17113 9 1 53809096 66602 [79893,78948,78099,76432,75229,72935,71466,68666,337018,338747,66884,60993,52893,48655,41873,39021,33314,30664,28500,23975,23430,19462,19489,15943,16405,13175,12990,12949,10061,11219,8489,9825,7217,8692,6179,6745,7364,4955,6668,4309,6086,3770,5596,3314,4148,5002,2755,4680,2450,4402,2188,4162,1962,2906,3862,1677,3693,1516,3546,1376,3416,1251,2248,3251,1091,3156,999,3071,918,2995,845,1868,2897,748,2840,691,2788,642,2740,596,1636,2679,534,2642,499,2608,466,2578,436,1485,2537,395,2513,371,2490,349,2469,328,1385,2441,300,2425,284,2408,268,2394,254,1313,2375,234,2362,221,2352,210,2341,200,1263,2326,185,2319,175,2310,168,2302,161])⟩⟩ Kq
theorem scopeb18r0d3 : Scope 3 18 6 0xc1fa6924bc8000 0 2376432 2836037 0 0 ⟨10000,36932551592,14964,36882180960,0,0⟩ :=
  entryb18r0d3_1
private theorem runb18r0 : QuadScope 18 6 0xc1fa6924bc8000 0 2376432 2836037 0 0 ⟨10000,36932551592,14964,36882180960,0,0⟩ :=
  quad_scope scopeb18r0d2 scopeb18r0d3
private theorem doneb18r0 : QuadStart 18 0xc1fa6924bc8000 2376432 2836037 2 6 (rb18r0) :=
  quadStart goodb18r0 runb18r0
private def rb18r1 : MarkRate := ⟨7353,2647,15003,1982603243⟩
private theorem goodb18r1 : (rb18r1).Valid 18 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤16 at hn
  interval_cases d
  · exact ⟨5000,0,10000,1,by decide +kernel⟩
  · exact ⟨12059,588,75882,5,by decide +kernel⟩
  · exact ⟨7353,196,45882,3,by decide +kernel⟩
  · exact ⟨5000,0,62941,3,by decide +kernel⟩
  · exact ⟨1250,0,26397,1,by decide +kernel⟩
  · exact ⟨1000,0,31647,1,by decide +kernel⟩
  · exact ⟨1000,0,31647,1,by decide +kernel⟩
  · exact ⟨2500,0,110882,3,by decide +kernel⟩
  · exact ⟨2500,0,110882,3,by decide +kernel⟩
  · exact ⟨5000,0,297058,7,by decide +kernel⟩
  · exact ⟨625,0,47794,1,by decide +kernel⟩
  · exact ⟨5000,0,477646,9,by decide +kernel⟩
  · exact ⟨5000,0,477646,9,by decide +kernel⟩
  · exact ⟨500,0,58441,1,by decide +kernel⟩
  · exact ⟨5000,0,702351,11,by decide +kernel⟩
private theorem grantb18r1d2 : Info 2 18 6 0xc1fa6924bc8000 0xc1fa6924bc8000 54543292628 ⟨6,34,7,2,2,88301⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,437,7391949,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r1d2_1 : Scope 2 18 6 0xc1fa6924bc8000 1 2376432 2607323 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  grantb18r1d2.paid ⟨⟨511000,246558,1884759,443859,3825,3,⟨0x63cab69f76aa3f80ca,0x362af4f061fe38f82,0x8096853c349a7c7fe⟩⟩,⟨0x183a42f603775477f55d4,158506654,(Aster71.Swell.mesh18 197247 4 1 71880660 13039065 [9244444,3165144])⟩⟩ Kq
private theorem entryb18r1d2_2 : Scope 2 18 6 0xc1fa6924bc8000 1 2607324 2836037 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  grantb18r1d2.paid ⟨⟨511000,269539,1884759,437158,3392,2,⟨0x708b937d4a9fdcaf36,0x49e834e63867f52d5,0x5d9a0fecbaaf217d0⟩⟩,⟨0x232693df47dd28476f528,176743135,[(89847,86378784),(179693,130113758)]⟩⟩ Kq
theorem scopeb18r1d2 : Scope 2 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  (Scope.joinL entryb18r1d2_1 entryb18r1d2_2)
private theorem grantb18r1d3 : Info 3 18 6 0xc1fa6924bc8000 0xc1f080ad6097f0 54532398588 ⟨6,32,4,1,2,88489⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,719,12174974,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r1d3_1 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2607323 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  grantb18r1d3.paid ⟨⟨511000,243108,2258728,435122,3335,3,⟨0x5baf5bcaccd72dfa47,0x3908dd1f1c073b2a8,0x6cae483c8bb3fd4b2⟩⟩,⟨0x196bfa8511c911af13dd5,277277146,(Aster71.Swell.pairs18 78 3038 51122505 235427 3038 846 2 816640 0x96d96d927f2fe944953c24acbc0a052f97cef6ca95e0f9c9e0c6fd187550a9dd1a4339e775ddc8211b0479448494a27801ff74c74a203b9b174a09363acec1d9ed1004803ccad267079533255b2529a17b0c7096c2463f70f09d4d5547ad1247029c8c63ce8f23ad0588faf326342d740d4185ce16bd4cdfe0ee0631c24b84d1490b2a08efc7fcd180463a939ef32918600c2c2f3bc04338be0fdd1fba89ec2b906e2a4d76eb817ca57db754a429ce296edcccaf2ff32d62e4050957f609d)⟩⟩ Kq
private theorem entryb18r1d3_2 : Scope 3 18 6 0xc1fa6924bc8000 1 2607324 2836037 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  grantb18r1d3.paid ⟨⟨511000,269374,1910681,423378,2632,2,⟨0x6521a0629dfcd00eb5,0x53a21a2a58afd2d0b,0x484bb6be3dcd3fe4a⟩⟩,⟨0x26b453777fdcfa4991db7,308341229,(Aster71.Swell.mesh18 134687 4 1 60483902 32856873 [2422100,445592,178316,90860,51484])⟩⟩ Kq
theorem scopeb18r1d3 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  (Scope.joinL entryb18r1d3_1 entryb18r1d3_2)
private theorem runb18r1 : QuadScope 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 175180 ⟨10000,37074076166,15003,36964531888,1977456310,14964⟩ :=
  quad_scope scopeb18r1d2 scopeb18r1d3
private theorem doneb18r1 : QuadStart 18 0xc1fa6924bc8000 2376432 2836037 2 6 (rb18r1) :=
  doneb18r0.step (by decide) (n:=175180) (by decide) goodb18r1 runb18r1
private def rb18r2 : MarkRate := ⟨7200,2800,15070,1991425150⟩
private theorem goodb18r2 : (rb18r2).Valid 18 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤16 at hn
  interval_cases d
  · exact ⟨5000,0,10000,1,by decide +kernel⟩
  · exact ⟨2320,240,15360,1,by decide +kernel⟩
  · exact ⟨7200,400,46800,3,by decide +kernel⟩
  · exact ⟨5000,0,63400,3,by decide +kernel⟩
  · exact ⟨1250,0,26550,1,by decide +kernel⟩
  · exact ⟨1000,0,31800,1,by decide +kernel⟩
  · exact ⟨1000,0,31800,1,by decide +kernel⟩
  · exact ⟨2500,0,111800,3,by decide +kernel⟩
  · exact ⟨2500,0,111800,3,by decide +kernel⟩
  · exact ⟨5000,0,299200,7,by decide +kernel⟩
  · exact ⟨625,0,48100,1,by decide +kernel⟩
  · exact ⟨560,0,53040,1,by decide +kernel⟩
  · exact ⟨5000,0,480600,9,by decide +kernel⟩
  · exact ⟨500,0,58900,1,by decide +kernel⟩
  · exact ⟨5000,0,707400,11,by decide +kernel⟩
private theorem grantb18r2d2 : Info 2 18 6 0xc1fa6924bc8000 0xc1fa6924bc8000 54543292628 ⟨6,34,7,2,2,88301⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,437,7391949,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r2d2_1 : Scope 2 18 6 0xc1fa6924bc8000 1 2376432 2492966 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d2.paid ⟨⟨421000,204401,1532023,410659,5888,3,⟨0x3ff335dc81b3933ec0,0x87ed14ce61eff236,0x706d7cffc3b720575⟩⟩,⟨0xaff6416b328d2e99b2b3,122313242,(Aster71.Swell.mesh18 20440 1 2 59053915 10897543 [4454766,2466702])⟩⟩ Kq
private theorem entryb18r2d2_2 : Scope 2 18 6 0xc1fa6924bc8000 1 2492967 2607323 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d2.paid ⟨⟨421000,211295,1532023,424347,6819,2,⟨0x4b140d394f7fd0aef3,0x219098485e4e60bb,0x5ec476a2178ecd7b6⟩⟩,⟨0xc1dd4d5d4268b22238f9,125970197,(Aster71.Swell.mesh18 42259 2 2 60034921 11434194 [4595375,2513792])⟩⟩ Kq
private theorem entryb18r2d2_3 : Scope 2 18 6 0xc1fa6924bc8000 1 2607324 2836037 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d2.paid ⟨⟨426635,224743,1552807,374686,3368,2,⟨0x3b33be55ea3b75feff,0x1fb973d32a57e4884,0x3616aaf53a81ec98a⟩⟩,⟨0xf2ce77c506a817404c15,142491844,(Aster71.Swell.mesh18 89897 4 2 62341191 12422525 [8323311,2586990])⟩⟩ Kq
theorem scopeb18r2d2 : Scope 2 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  (Scope.joinL entryb18r2d2_1 (Scope.joinL entryb18r2d2_2 entryb18r2d2_3))
private theorem grantb18r2d3 : Info 3 18 6 0xc1fa6924bc8000 0xc1f080ad6097f0 54532398588 ⟨6,32,4,1,2,88489⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,719,12174974,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r2d3_1 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2492966 132145 153435 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d3.paid ⟨⟨517840,248424,2673201,529370,8838,3,⟨0xa07832fb30723f8755,0x4ea9274a42d880a,0x13205ba07b46e9da57⟩⟩,⟨0x1c2d984e4d364a54470dd,274065667,(Aster71.Swell.mesh18 62106 5 1 57450100 4236150 [2423416,1796480,1268656,882138,619909,443384,324184,243359,184060,144019,114059,91755,75894,452763,46562,2187,2003])⟩⟩ Kq
private theorem entryb18r2d3_2 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2492966 153436 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d3.paid ⟨⟨426635,207069,2165308,460061,7277,6,⟨0x55f4e4ffbc0dda8c27,0x91915323e8b18a3,0x12b5911e82335af9bb⟩⟩,⟨0x119cccc28477c0232afd2,228334490,[(69023,86784490),(138046,154923936)]⟩⟩ Kq
private theorem entryb18r2d3_3 : Scope 3 18 6 0xc1fa6924bc8000 1 2492967 2550145 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d3.paid ⟨⟨517840,256757,2655202,527387,8879,2,⟨0xaa4dc5339ba1002aec,0,0xdc7676e5b41e1afce⟩⟩,⟨0x200099e6a8e6917b7fc33,283145431,(Aster71.Swell.mesh18 106982 5 1 60829825 11580380 [4651629,2542091,1410191,827089,517825,343111,392348,707069,3301])⟩⟩ Kq
private theorem entryb18r2d3_4 : Scope 3 18 6 0xc1fa6924bc8000 1 2550146 2607323 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d3.paid ⟨⟨524771,269018,2585062,535330,8879,2,⟨0xc22282e51a1612f618,0x121849a21dc48085,0xf9fd604b69393f011⟩⟩,⟨0x2988fd66a8266948eea9a,296431551,(Aster71.Swell.mesh18 107607 2 1 80661413 47734708 [5990924,2833038])⟩⟩ Kq
private theorem entryb18r2d3_5 : Scope 3 18 6 0xc1fa6924bc8000 1 2607324 2721680 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d3.paid ⟨⟨426635,226304,2089723,435325,7373,1,⟨0x5a0fdb01c15efab06c,0x85d808e86c38b93,0x3c1a9cfc1877051d5⟩⟩,⟨0x12aa3c441a8fd7698accc,249173523,(Aster71.Swell.mesh18 28288 1 1 55581859 20758193 [5024748,2032169,955388,975476,621774])⟩⟩ Kq
private theorem entryb18r2d3_6 : Scope 3 18 6 0xc1fa6924bc8000 1 2721681 2836037 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  grantb18r2d3.paid ⟨⟨421000,237528,2061372,425583,7181,0,⟨0x601c370a44d2da120e,0x5bae7ed9eb73b96,0⟩⟩,⟨0x1a7300343c1c1d6f2e2cc,261575072,[(79176,97040827),(158352,176592152)]⟩⟩ Kq
theorem scopeb18r2d3 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  (Scope.joinL (Scope.joinN entryb18r2d3_1 entryb18r2d3_2) (Scope.joinL entryb18r2d3_3 (Scope.joinL entryb18r2d3_4 (Scope.joinL entryb18r2d3_5 entryb18r2d3_6))))
private theorem runb18r2 : QuadScope 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 174725 ⟨10000,37313659100,15070,37105682400,1982603243,15003⟩ :=
  quad_scope scopeb18r2d2 scopeb18r2d3
private theorem doneb18r2 : QuadStart 18 0xc1fa6924bc8000 2376432 2836037 2 6 (rb18r2) :=
  doneb18r1.step (by decide) (n:=174725) (by decide) goodb18r2 runb18r2
private def rb18r3 : MarkRate := ⟨4517,5483,15483,2159940000⟩
private theorem goodb18r3 : (rb18r3).Valid 18 2 6 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro d hd hn
  change d≤16 at hn
  interval_cases d
  · exact ⟨4517,0,10966,1,by decide +kernel⟩
  · exact ⟨3551,11932,92898,5,by decide +kernel⟩
  · exact ⟨13551,11932,188694,9,by decide +kernel⟩
  · exact ⟨4034,1449,78211,3,by decide +kernel⟩
  · exact ⟨29034,8381,623184,22,by decide +kernel⟩
  · exact ⟨1250,0,30966,1,by decide +kernel⟩
  · exact ⟨8551,2415,404436,10,by decide +kernel⟩
  · exact ⟨15483,0,619347,16,by decide +kernel⟩
  · exact ⟨2500,0,131847,3,by decide +kernel⟩
  · exact ⟨48068,1279,2994819,63,by decide +kernel⟩
  · exact ⟨15483,0,1127728,22,by decide +kernel⟩
  · exact ⟨625,0,56932,1,by decide +kernel⟩
  · exact ⟨1191,0,119303,2,by decide +kernel⟩
  · exact ⟨15483,0,1787075,28,by decide +kernel⟩
  · exact ⟨500,0,69915,1,by decide +kernel⟩
private theorem grantb18r3d2 : Info 2 18 6 0xc1fa6924bc8000 0xc1fa6924bc8000 54543292628 ⟨6,34,7,2,2,88301⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,437,7391949,114800,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r3d2_1 : Scope 2 18 6 0xc1fa6924bc8000 1 2376432 2492966 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d2.paid ⟨⟨432259,208128,1530187,445471,7438,3,⟨0x4fd6a76eafdb4977aa,0,0x97f98a371022f01b1⟩⟩,⟨0xca768af0351fd829bd6c,124326009,[(69377,66475195),(138753,92400299)]⟩⟩ Kq
private theorem entryb18r3d2_2 : Scope 2 18 6 0xc1fa6924bc8000 1 2492967 2607323 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d2.paid ⟨⟨418155,212548,1510240,435403,7187,3,⟨0x507eec86ab4c7188f5,0,0x97aac8041e225d233⟩⟩,⟨0xd107ea9014ff41de7f28,126452712,[(70849,66894656),(141699,93662984)]⟩⟩ Kq
private theorem entryb18r3d2_3 : Scope 2 18 6 0xc1fa6924bc8000 1 2607324 2721680 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d2.paid ⟨⟨387733,209703,1380313,403979,6806,2,⟨0x431f1e417396456803,0,0x578077de071b0149e⟩⟩,⟨0xb95f08b73cd586be2a55,123798298,[(69901,64112291),(139803,91094130)]⟩⟩ Kq
private theorem entryb18r3d2_4 : Scope 2 18 6 0xc1fa6924bc8000 1 2721681 2836037 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d2.paid ⟨⟨387733,224483,1351849,400145,6715,1,⟨0x4c6e7a4e999060275a,0,0x32769154ed2a36668⟩⟩,⟨0xe29d864d5abd25b58459,131437588,[(74827,66450116),(149655,96017873)]⟩⟩ Kq
theorem scopeb18r3d2 : Scope 2 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  (Scope.joinL entryb18r3d2_1 (Scope.joinL entryb18r3d2_2 (Scope.joinL entryb18r3d2_3 entryb18r3d2_4)))
private theorem grantb18r3d3 : Info 3 18 6 0xc1fa6924bc8000 0xc1f080ad6097f0 54532398588 ⟨6,32,4,1,2,88489⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨by decide,by decide,by decide,by decide,719,12174974,65600,?_⟩
    constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
private theorem entryb18r3d3_1 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2492966 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d3.paid ⟨⟨432259,208128,2173162,452727,7438,4,⟨0x530b37e08ebbbb4c56,0,0xcc7579ab542d5e0e0⟩⟩,⟨0xebfd4a6c5590cdd9f6c5,229397840,(Aster71.Swell.mesh18 26016 1 1 53639279 18397899 [4846736,2042052,978256,530769,1062134])⟩⟩ Kq
private theorem entryb18r3d3_2 : Scope 3 18 6 0xc1fa6924bc8000 1 2492967 2607323 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d3.paid ⟨⟨423752,212548,2116503,439518,7187,3,⟨0x5267611f1e4cc42abf,0,0x99db147b8b75010db⟩⟩,⟨0xecc248c8c409ad50ad3e,234290462,(Aster71.Swell.mesh18 53137 3 1 49513513 9730719 [3841380,2072349,1139476,667310,414553,274051,444050,433661,3700])⟩⟩ Kq
private theorem entryb18r3d3_3 : Scope 3 18 6 0xc1fa6924bc8000 1 2607324 2721680 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d3.paid ⟨⟨387733,209703,1920887,403979,6806,2,⟨0x431f1e417396456803,0,0x578077de071b0149e⟩⟩,⟨0xe92e5ad311736995142f,230859652,(Aster71.Swell.mesh18 83881 2 1 62068148 37520930 [4508602,2192605])⟩⟩ Kq
private theorem entryb18r3d3_4 : Scope 3 18 6 0xc1fa6924bc8000 1 2721681 2836037 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  grantb18r3d3.paid ⟨⟨400811,219853,1907953,411319,6806,1,⟨0x4db43d50387a5951ab,0,0x329014d92526ea6d4⟩⟩,⟨0x13de272b29403a3d6a67d,241984492,[(73284,89847355),(146568,163322874)]⟩⟩ Kq
theorem scopeb18r3d3 : Scope 3 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  (Scope.joinL entryb18r3d3_1 (Scope.joinL entryb18r3d3_2 (Scope.joinL entryb18r3d3_3 entryb18r3d3_4)))
private theorem runb18r3 : QuadScope 18 6 0xc1fa6924bc8000 1 2376432 2836037 132145 173950 ⟨10000,39702689734,15483,39801920000,1991425150,15070⟩ :=
  quad_scope scopeb18r3d2 scopeb18r3d3
private theorem doneb18r3 : QuadStart 18 0xc1fa6924bc8000 2376432 2836037 2 6 (rb18r3) :=
  doneb18r2.step (by decide) (n:=173950) (by decide) goodb18r3 runb18r3
theorem moneyb18 : QuadDone 18 0xc1fa6924bc8000 2376432 2836037 2 6 :=
  doneb18r3.done (by decide) (by decide)
end Aster71.Swell.MarkMove18
