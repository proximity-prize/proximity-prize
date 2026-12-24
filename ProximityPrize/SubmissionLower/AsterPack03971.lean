-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.AsterPack03871

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

/- AsterCoastTest8From3To11WD71 -/
section
/-! Certified tail increments and pole radii for terminal surfaces. -/
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem pole8_3 : Page 3 8 5404 1860 16000 60 9668504254271284 := by
  refine run_page (i:=154) (x:=482170) (xs:=[
    ⟨172,483854⟩,
    ⟨190,487959⟩,
    ⟨226,500458⟩,
    ⟨262,516342⟩,
    ⟨299,534807⟩,
    ⟨335,554212⟩,
    ⟨371,574697⟩,
    ⟨407,596056⟩,
    ⟨444,618782⟩,
    ⟨516,664892⟩,
    ⟨589,713771⟩,
    ⟨662,764438⟩,
    ⟨735,816623⟩,
    ⟨807,869369⟩,
    ⟨880,923966⟩,
    ⟨953,979541⟩,
    ⟨1026,1035967⟩,
    ⟨1098,1092348⟩,
    ⟨1171,1150159⟩,
    ⟨1244,1208544⟩,
    ⟨1317,1267435⟩,
    ⟨1462,1385687⟩,
    ⟨1498,1415276⟩,
    ⟨1534,1446483⟩,
    ⟨1607,1510690⟩,
    ⟨1898,1766667⟩,
    ⟨2480,2278703⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_4 : Page 4 8 5404 1880 16000 60 10207057246574456 := by
  refine run_page (i:=156) (x:=489622) (xs:=[
    ⟨174,491197⟩,
    ⟨192,495201⟩,
    ⟨229,507930⟩,
    ⟨265,523747⟩,
    ⟨302,542139⟩,
    ⟨338,561475⟩,
    ⟨375,582469⟩,
    ⟨412,604385⟩,
    ⟨449,627078⟩,
    ⟨522,673763⟩,
    ⟨596,723258⟩,
    ⟨669,773867⟩,
    ⟨743,826705⟩,
    ⟨816,880130⟩,
    ⟨890,935427⟩,
    ⟨963,990954⟩,
    ⟨1037,1048103⟩,
    ⟨1110,1105224⟩,
    ⟨1184,1163788⟩,
    ⟨1331,1281794⟩,
    ⟨1477,1400792⟩,
    ⟨1550,1463491⟩,
    ⟨1624,1528576⟩,
    ⟨1918,1787189⟩,
    ⟨2506,2304498⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_5 : Page 5 8 5404 1900 16000 60 10794330348122900 := by
  refine run_page (i:=159) (x:=497096) (xs:=[
    ⟨307,550531⟩,
    ⟨455,636014⟩,
    ⟨752,837527⟩,
    ⟨1049,1061032⟩,
    ⟨1346,1296975⟩,
    ⟨1939,1808643⟩,
    ⟨2533,2331227⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_6 : Page 6 8 5404 1920 16000 60 11404041726134992 := by
  refine run_page (i:=161) (x:=504594) (xs:=[
    ⟨310,557902⟩,
    ⟨460,644345⟩,
    ⟨760,847640⟩,
    ⟨1360,1311359⟩,
    ⟨2560,2358008⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_7 : Page 7 8 5404 1940 16000 60 11985545703151372 := by
  refine run_page (i:=164) (x:=512111) (xs:=[
    ⟨173,512543⟩,
    ⟨182,513693⟩,
    ⟨191,515418⟩,
    ⟨201,517878⟩,
    ⟨210,520495⟩,
    ⟨220,523774⟩,
    ⟨239,530866⟩,
    ⟨258,538840⟩,
    ⟨277,547492⟩,
    ⟨296,556687⟩,
    ⟨315,566328⟩,
    ⟨333,575811⟩,
    ⟨352,586141⟩,
    ⟨371,596760⟩,
    ⟨390,607638⟩,
    ⟨409,618750⟩,
    ⟨428,630078⟩,
    ⟨447,641603⟩,
    ⟨466,653313⟩,
    ⟨484,664567⟩,
    ⟨503,676605⟩,
    ⟨522,688797⟩,
    ⟨541,701135⟩,
    ⟨579,726222⟩,
    ⟨617,751816⟩,
    ⟨655,777875⟩,
    ⟨693,804361⟩,
    ⟨731,831243⟩,
    ⟨769,858491⟩,
    ⟨806,885348⟩,
    ⟨844,913244⟩,
    ⟨882,941434⟩,
    ⟨920,969898⟩,
    ⟨958,998618⟩,
    ⟨996,1027577⟩,
    ⟨1034,1056760⟩,
    ⟨1072,1086150⟩,
    ⟨1109,1114956⟩,
    ⟨1147,1144720⟩,
    ⟨1185,1174656⟩,
    ⟨1223,1204753⟩,
    ⟨1261,1235001⟩,
    ⟨1299,1265391⟩,
    ⟨1337,1295914⟩,
    ⟨1375,1326563⟩,
    ⟨1450,1387395⟩,
    ⟨1488,1418377⟩,
    ⟨1507,1434811⟩,
    ⟨1526,1451519⟩,
    ⟨1677,1584316⟩,
    ⟨1980,1850833⟩,
    ⟨2586,2383963⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_8 : Page 8 8 5404 1960 16000 60 12666946400243244 := by
  refine run_page (i:=166) (x:=519651) (xs:=[
    ⟨318,573736⟩,
    ⟨471,661677⟩,
    ⟨777,868634⟩,
    ⟨1083,1098341⟩,
    ⟨1389,1340970⟩,
    ⟨2613,2410852⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_9 : Page 9 8 5404 1980 16000 60 13344564311571670 := by
  refine run_page (i:=169) (x:=527208) (xs:=[
    ⟨323,582194⟩,
    ⟨477,670676⟩,
    ⟨786,879512⟩,
    ⟨1095,1111319⟩,
    ⟨1404,1356196⟩,
    ⟨2022,1894116⟩,
    ⟨2640,2437793⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_10 : Page 10 8 5404 2000 16000 60 14041038296377150 := by
  refine run_page (i:=171) (x:=534787) (xs:=[
    ⟨209,540456⟩,
    ⟨248,553567⟩,
    ⟨326,589635⟩,
    ⟨404,632373⟩,
    ⟨482,679071⟩,
    ⟨638,780508⟩,
    ⟨794,889682⟩,
    ⟨950,1004488⟩,
    ⟨1106,1123534⟩,
    ⟨1418,1370624⟩,
    ⟨1574,1503353⟩,
    ⟨1730,1640538⟩,
    ⟨2042,1914958⟩,
    ⟨2666,2463908⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_11 : Page 11 8 5404 2022 16000 60 14910816526603922 := by
  refine run_page (i:=177) (x:=551788) (xs:=[
    ⟨255,570595⟩,
    ⟨334,606852⟩,
    ⟨491,696371⟩,
    ⟨648,797968⟩,
    ⟨806,908065⟩,
    ⟨963,1023158⟩,
    ⟨1121,1143311⟩,
    ⟨1436,1392065⟩,
    ⟨1593,1527393⟩,
    ⟨1751,1666326⟩,
    ⟨2066,1943369⟩,
    ⟨2696,2497577⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

end Aster71.Coast
end
end

/- AsterCoastSum8From3To11WD71 -/
section
/-! Verified height intervals finance every required interpolation. -/
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

private theorem strip8_3_0 : Coverage 3 8 5404 1860 16000 60 9668504254271284 393213 1739049 :=
  agree (xs:=[
    ⟨4450,78,1045259,13712996659950⟩,
    ⟨4500,72,1257306,14325372530819⟩,
    ⟨4555,71,1411757,14814080772850⟩,
    ⟨4589,69,1540132,15211833683445⟩,
    ⟨4631,69,1647214,15553767267613⟩,
    ⟨4647,67,1739048,15837739234267⟩]) pole8_3 (by decide +kernel)

private theorem strip8_3_6 : Coverage 3 8 5404 1860 16000 60 9668504254271284 1739049 1963160 :=
  agree (xs:=[
    ⟨4669,66,1824313,16104512017815⟩,
    ⟨4698,66,1901561,16348515307027⟩,
    ⟨4710,65,1963159,16543838644631⟩]) pole8_3 (by decide +kernel)

theorem financing8_3 : Plan 3 8 :=
  assemble pole8_3 (strip8_3_0.join strip8_3_6)

private theorem strip8_4_0 : Coverage 4 8 5404 1880 16000 60 10207057246574456 524284 1845958 :=
  agree (xs:=[
    ⟨4493,77,1159335,14327396707152⟩,
    ⟨4552,73,1366857,14966823399220⟩,
    ⟨4589,70,1519619,15449637927014⟩,
    ⟨4629,69,1643987,15852937958549⟩,
    ⟨4662,68,1753855,16206969081893⟩,
    ⟨4687,67,1845957,16505188477107⟩]) pole8_4 (by decide +kernel)

private theorem strip8_4_6 : Coverage 4 8 5404 1880 16000 60 10207057246574456 1845958 2141629 :=
  agree (xs:=[
    ⟨4707,66,1927491,16768726136354⟩,
    ⟨4724,65,2003383,17013060135072⟩,
    ⟨4750,65,2073689,17241637146644⟩,
    ⟨4761,64,2136523,17445057778228⟩,
    ⟨4717,60,2141628,17480551136508⟩]) pole8_4 (by decide +kernel)

theorem financing8_4 : Plan 4 8 :=
  assemble pole8_4 (strip8_4_0.join strip8_4_6)

private theorem strip8_5_0 : Coverage 5 8 5404 1900 16000 60 10794330348122900 655355 1950243 :=
  agree (xs:=[
    ⟨4539,77,1266266,14960705998211⟩,
    ⟨4588,72,1476038,15612622637226⟩,
    ⟨4631,70,1627038,16111898627549⟩,
    ⟨4670,69,1750391,16522880006357⟩,
    ⟨4690,67,1855759,16869553915783⟩,
    ⟨4726,67,1950242,17186944405501⟩]) pole8_5 (by decide +kernel)

private theorem strip8_5_6 : Coverage 5 8 5404 1900 16000 60 10794330348122900 1950243 2320098 :=
  agree (xs:=[
    ⟨4747,66,2035996,17471467130173⟩,
    ⟨4776,66,2113243,17731240414106⟩,
    ⟨4789,65,2181133,17956461714857⟩,
    ⟨4800,64,2245621,18169838221043⟩,
    ⟨4822,64,2306026,18372422193436⟩,
    ⟨4775,60,2320097,18418611115350⟩]) pole8_5 (by decide +kernel)

theorem financing8_5 : Plan 5 8 :=
  assemble pole8_5 (strip8_5_0.join strip8_5_6)

private theorem strip8_6_0 : Coverage 6 8 5404 1920 16000 60 11404041726134992 786426 2054528 :=
  agree (xs:=[
    ⟨4583,76,1387011,15646308107990⟩,
    ⟨4623,71,1585773,16285730941278⟩,
    ⟨4672,70,1731944,16789993700879⟩,
    ⟨4710,69,1854246,17209155691790⟩,
    ⟨4741,68,1961988,17576440834413⟩,
    ⟨4765,67,2054527,17893424643488⟩]) pole8_6 (by decide +kernel)

private theorem strip8_6_6 : Coverage 6 8 5404 1920 16000 60 11404041726134992 2054528 2475910 :=
  agree (xs:=[
    ⟨4785,66,2139173,18181479640303⟩,
    ⟨4802,65,2218272,18450283457768⟩,
    ⟨4829,65,2291282,18702484509857⟩,
    ⟨4840,64,2357465,18928951661348⟩,
    ⟨4862,64,2417869,19137661703786⟩,
    ⟨4869,63,2475909,19335154514520⟩]) pole8_6 (by decide +kernel)

private theorem strip8_6_12 : Coverage 6 8 5404 1920 16000 60 11404041726134992 2475910 2498567 :=
  agree (xs:=[
    ⟨4835,60,2498566,19412096713732⟩]) pole8_6 (by decide +kernel)

theorem financing8_6 : Plan 6 8 :=
  assemble pole8_6 ((strip8_6_0.join strip8_6_6).join strip8_6_12)

private theorem strip8_7_0 : Coverage 7 8 5404 1940 16000 60 11985545703151372 917497 2165104 :=
  agree (xs:=[
    ⟨4617,75,1487451,16283416997505⟩,
    ⟨4672,72,1684990,16962475536041⟩,
    ⟨4713,70,1836849,17489741644628⟩,
    ⟨4740,68,1961301,17922975972293⟩,
    ⟨4770,67,2069577,18303044422424⟩,
    ⟨4794,66,2165103,18640366142612⟩]) pole8_7 (by decide +kernel)

private theorem strip8_7_6 : Coverage 7 8 5404 1940 16000 60 11985545703151372 2165104 2600656 :=
  agree (xs:=[
    ⟨4826,66,2250342,18943744670072⟩,
    ⟨4829,64,2329279,19217027796178⟩,
    ⟨4857,64,2406158,19488273553113⟩,
    ⟨4882,64,2474799,19732692217720⟩,
    ⟨4891,63,2539306,19958803390275⟩,
    ⟨4913,63,2600655,20176189540285⟩]) pole8_7 (by decide +kernel)

private theorem strip8_7_12 : Coverage 7 8 5404 1940 16000 60 11985545703151372 2600656 2677036 :=
  agree (xs:=[
    ⟨4918,62,2656852,20373977809434⟩,
    ⟨4895,60,2677035,20444089896180⟩]) pole8_7 (by decide +kernel)

theorem financing8_7 : Plan 7 8 :=
  assemble pole8_7 ((strip8_7_0.join strip8_7_6).join strip8_7_12)

private theorem strip8_8_0 : Coverage 8 8 5404 1960 16000 60 12666946400243244 1048568 2289591 :=
  agree (xs:=[
    ⟨4671,75,1615983,17069684636657⟩,
    ⟨4712,71,1810021,17737804194378⟩,
    ⟨4750,69,1959973,18273680691813⟩,
    ⟨4786,68,2082180,18718246377338⟩,
    ⟨4815,67,2189609,19106726045774⟩,
    ⟨4840,66,2289590,19466084713940⟩]) pole8_8 (by decide +kernel)

private theorem strip8_8_6 : Coverage 8 8 5404 1960 16000 60 12666946400243244 2289591 2735420 :=
  agree (xs:=[
    ⟨4859,65,2376377,19780609011624⟩,
    ⟨4889,65,2457499,20077614063632⟩,
    ⟨4902,64,2531729,20344826931825⟩,
    ⟨4913,63,2602703,20599617870414⟩,
    ⟨4937,63,2669629,20844334233693⟩,
    ⟨4945,62,2735419,21080088081374⟩]) pole8_8 (by decide +kernel)

private theorem strip8_8_12 : Coverage 8 8 5404 1960 16000 60 12666946400243244 2735420 2855505 :=
  agree (xs:=[
    ⟨4967,62,2797741,21307178429710⟩,
    ⟨4971,61,2855145,21515430914580⟩,
    ⟨4959,60,2855504,21557190246546⟩]) pole8_8 (by decide +kernel)

theorem financing8_8 : Plan 8 8 :=
  assemble pole8_8 ((strip8_8_0.join strip8_8_6).join strip8_8_12)

private theorem strip8_9_0 : Coverage 9 8 5404 1980 16000 60 13344564311571670 1179639 2399996 :=
  agree (xs:=[
    ⟨4704,74,1718435,17763022510547⟩,
    ⟨4753,71,1913470,18469714588090⟩,
    ⟨4778,68,2063388,19013012893573⟩,
    ⟨4827,68,2190126,19491927456922⟩,
    ⟨4843,66,2299538,19893478128063⟩,
    ⟨4867,65,2399995,20265188110425⟩]) pole8_9 (by decide +kernel)

private theorem strip8_9_6 : Coverage 9 8 5404 1980 16000 60 13344564311571670 2399996 2865895 :=
  agree (xs:=[
    ⟨4901,65,2491934,20611317685779⟩,
    ⟨4918,64,2577677,20929279129074⟩,
    ⟨4947,64,2657301,21228750231494⟩,
    ⟨4958,63,2730237,21498976072452⟩,
    ⟨4967,62,2799822,21756362527401⟩,
    ⟨4974,61,2865894,22000879494310⟩]) pole8_9 (by decide +kernel)

private theorem strip8_9_12 : Coverage 9 8 5404 1980 16000 60 13344564311571670 2865895 3033974 :=
  agree (xs:=[
    ⟨4996,61,2929222,22237432898614⟩,
    ⟨5017,61,2989671,22464287085332⟩,
    ⟨5016,60,3033973,22637812260444⟩]) pole8_9 (by decide +kernel)

theorem financing8_9 : Plan 9 8 :=
  assemble pole8_9 ((strip8_9_0.join strip8_9_6).join strip8_9_12)

private theorem strip8_10_0 : Coverage 10 8 5404 2000 16000 60 14041038296377150 1310710 2537186 :=
  agree (xs:=[
    ⟨4764,74,1862958,18666987855616⟩,
    ⟨4796,70,2051020,19348066371195⟩,
    ⟨4829,68,2197199,19901174712988⟩,
    ⟨4865,67,2324691,20387513217906⟩,
    ⟨4894,66,2437343,20818750720307⟩,
    ⟨4917,65,2537185,21199918035251⟩]) pole8_10 (by decide +kernel)

private theorem strip8_10_6 : Coverage 10 8 5404 2000 16000 60 14041038296377150 2537186 3020572 :=
  agree (xs:=[
    ⟨4937,64,2631861,21559724584042⟩,
    ⟨4953,63,2718342,21889765271377⟩,
    ⟨4983,63,2801999,22211330356919⟩,
    ⟨4994,62,2878389,22503574021452⟩,
    ⟨5020,62,2952043,22787394336311⟩,
    ⟨5027,61,3020571,23048166311136⟩]) pole8_10 (by decide +kernel)

private theorem strip8_10_12 : Coverage 10 8 5404 2000 16000 60 14041038296377150 3020572 3212443 :=
  agree (xs:=[
    ⟨5050,61,3086777,23303488825628⟩,
    ⟨5054,60,3149860,23542644509051⟩,
    ⟨5075,60,3211300,23779483030189⟩,
    ⟨5079,60,3212442,23824711554445⟩]) pole8_10 (by decide +kernel)

theorem financing8_10 : Plan 10 8 :=
  assemble pole8_10 ((strip8_10_0.join strip8_10_6).join strip8_10_12)

private theorem strip8_11_0 : Coverage 11 8 5404 2022 16000 60 14910816526603922 1441781 2663559 :=
  agree (xs:=[
    ⟨4795,73,1965309,19448268819065⟩,
    ⟨4826,69,2159357,20180549399813⟩,
    ⟨4872,68,2310318,20777830242652⟩,
    ⟨4895,66,2441963,21288932988197⟩,
    ⟨4938,66,2556503,21747255437623⟩,
    ⟨4963,65,2663558,22166865315382⟩]) pole8_11 (by decide +kernel)

private theorem strip8_11_6 : Coverage 11 8 5404 2022 16000 60 14910816526603922 2663559 3181005 :=
  agree (xs:=[
    ⟨4983,64,2760179,22546819864850⟩,
    ⟨5000,63,2851453,22904252607884⟩,
    ⟨5015,62,2939959,23249929628587⟩,
    ⟨5044,62,3022112,23577294639501⟩,
    ⟨5055,61,3103284,23895290645710⟩,
    ⟨5082,61,3181004,24203693134289⟩]) pole8_11 (by decide +kernel)

private theorem strip8_11_12 : Coverage 11 8 5404 2022 16000 60 14910816526603922 3181005 3390912 :=
  agree (xs:=[
    ⟨5089,60,3254409,24492142182530⟩,
    ⟨5113,60,3324626,24771032750003⟩,
    ⟨5135,60,3388992,25027863026281⟩,
    ⟨5139,60,3390911,25074679705233⟩]) pole8_11 (by decide +kernel)

theorem financing8_11 : Plan 11 8 :=
  assemble pole8_11 ((strip8_11_0.join strip8_11_6).join strip8_11_12)

end Aster71.Coast
end
end

/- AsterCoastTest8From12To20WD71 -/
section
/-! Certified tail increments and pole radii for terminal surfaces. -/
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem pole8_12 : Page 12 8 5404 2046 16000 60 15943013412838224 := by
  refine run_page (i:=187) (x:=577794) (xs:=[
    ⟨266,596711⟩,
    ⟨345,632504⟩,
    ⟨424,675083⟩,
    ⟨504,722312⟩,
    ⟨663,824441⟩,
    ⟨822,934479⟩,
    ⟨980,1049564⟩,
    ⟨1139,1169768⟩,
    ⟨1298,1293376⟩,
    ⟨1457,1419644⟩,
    ⟨2728,2537194⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_13 : Page 13 8 5404 2074 16000 60 17131022985126772 := by
  refine run_page (i:=196) (x:=603660) (xs:=[
    ⟨276,622337⟩,
    ⟨356,658078⟩,
    ⟨517,748202⟩,
    ⟨677,850222⟩,
    ⟨838,960902⟩,
    ⟨1159,1197813⟩,
    ⟨1319,1321599⟩,
    ⟨1480,1451681⟩,
    ⟨2765,2581646⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_14 : Page 14 8 5404 2106 16000 60 18496062528906000 := by
  refine run_page (i:=205) (x:=629519) (xs:=[
    ⟨286,647976⟩,
    ⟨367,683676⟩,
    ⟨530,774133⟩,
    ⟨855,988111⟩,
    ⟨1180,1226724⟩,
    ⟨1506,1487084⟩,
    ⟨2808,2631873⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_15 : Page 15 8 5404 2140 16000 60 19987500013820770 := by
  refine run_page (i:=214) (x:=655288) (xs:=[
    ⟨296,673554⟩,
    ⟨378,709230⟩,
    ⟨543,800038⟩,
    ⟨873,1016034⟩,
    ⟨1203,1257191⟩,
    ⟨1368,1383782⟩,
    ⟨1533,1523828⟩,
    ⟨2853,2684311⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_16 : Page 16 8 5404 2178 16000 60 21715467682804664 := by
  refine run_page (i:=223) (x:=681241) (xs:=[
    ⟨390,735442⟩,
    ⟨558,827306⟩,
    ⟨893,1045525⟩,
    ⟨1228,1289341⟩,
    ⟨1563,1563820⟩,
    ⟨2904,2742628⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_17 : Page 17 8 5404 2218 16000 60 23614151884094964 := by
  refine run_page (i:=232) (x:=707244) (xs:=[
    ⟨402,761711⟩,
    ⟨572,854044⟩,
    ⟨913,1075091⟩,
    ⟨1253,1321576⟩,
    ⟨1594,1605235⟩,
    ⟨2957,2803238⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_18 : Page 18 8 5404 2262 16000 60 25784838209967772 := by
  refine run_page (i:=242) (x:=733572) (xs:=[
    ⟨415,788737⟩,
    ⟨588,882227⟩,
    ⟨935,1106288⟩,
    ⟨1282,1357043⟩,
    ⟨1629,1650878⟩,
    ⟨3016,2869830⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_19 : Page 19 8 5404 2310 16000 60 28301577939223250 := by
  refine run_page (i:=251) (x:=760290) (xs:=[
    ⟨604,910719⟩,
    ⟨958,1138456⟩,
    ⟨1311,1392764⟩,
    ⟨1665,1698179⟩,
    ⟨3080,2941587⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem pole8_20 : Page 20 8 5404 2360 16000 60 31070819269038704 := by
  refine run_page (i:=260) (x:=787212) (xs:=[
    ⟨620,939379⟩,
    ⟨981,1170780⟩,
    ⟨1342,1431559⟩,
    ⟨1703,1747916⟩,
    ⟨3146,3015771⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

end Aster71.Coast
end
end

end
