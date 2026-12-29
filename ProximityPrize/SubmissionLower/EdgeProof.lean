import ProximityPrize.SubmissionLower.Arc180
import ProximityPrize.SubmissionLower.EdgePlanB
import ProximityPrize.SubmissionLower.HingePulse
import ProximityPrize.SubmissionLower.Grid00
import ProximityPrize.SubmissionLower.EdgeTrial
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 36000000
noncomputable section
namespace Aster71.Contact
open Layers Tests Raw Biv


private def EdgeGoal (b u : ℕ) : Prop :=
  Below b u (256+b) (111+u) (primary.price u) ∧
  (GridCertificate 132078 b u (primary.price u) ∨
   (∃ (W : Trial) (_ : W.Checked) (_ : ∀ {e v}, possible W e v → graphI e v (W.price v) true) (n : ℕ),
     W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
     n + 256 + W.price (111-u) < target ∧ GridCertificate 132078 b u n) ∨
   Swell.edgeCore b u)

private theorem edge_51_3 : GridCertificate 132078 51 3 (Raw.primary.price 3) :=
  Biv.grid_sound (xs:=[
    ⟨540,404,608,4,9629496,20510043894⟩]) (by decide +kernel)

private theorem edge_52_3 : GridCertificate 132078 52 3 (Raw.primary.price 3) :=
  Biv.grid_sound (xs:=[
    ⟨540,404,612,4,9807820,20879989700⟩]) (by decide +kernel)

private theorem edge_50_4 : GridCertificate 132078 50 4 (Raw.primary.price 4) :=
  Biv.grid_sound (xs:=[
    ⟨921,598,986,7,8831612,112501750430⟩,
    ⟨2913,1455,3182,20,9629496,7208770050484⟩]) (by decide +kernel)

private theorem edge_49_5 : GridCertificate 132078 49 5 (Raw.primary.price 5) :=
  Biv.grid_sound (xs:=[
    ⟨534,347,584,4,9573114,13390335758⟩,
    ⟨1865,837,1442,1,9629496,994661398074⟩]) (by decide +kernel)

private theorem edge_47_6 : GridCertificate 132078 47 6 (Raw.primary.price 6) :=
  Biv.grid_sound (xs:=[
    ⟨770,500,824,6,8506767,55350577254⟩,
    ⟨1207,603,1282,8,9451172,207891413011⟩]) (by decide +kernel)

private theorem edge_45_7 : GridCertificate 132078 45 7 (Raw.primary.price 7) :=
  Biv.grid_sound (xs:=[
    ⟨305,190,305,2,8341100,1105406219⟩,
    ⟨953,475,987,6,9272848,79252286572⟩]) (by decide +kernel)

private theorem edge_43_8 : GridCertificate 132078 43 8 (Raw.primary.price 8) :=
  Biv.grid_sound (xs:=[
    ⟨385,250,404,3,7774191,3245924294⟩,
    ⟨796,397,820,5,9094524,38506063686⟩]) (by decide +kernel)

private theorem edge_40_9 : GridCertificate 132078 40 9 (Raw.primary.price 9) :=
  Biv.grid_sound (xs:=[
    ⟨354,220,375,3,6706646,2066430755⟩,
    ⟨563,364,593,4,8737876,16605461904⟩]) (by decide +kernel)

private theorem edge_41_9 : GridCertificate 132078 41 9 (Raw.primary.price 9) :=
  Biv.grid_sound (xs:=[
    ⟨362,215,383,3,6857780,2071919052⟩,
    ⟨548,355,590,4,8916200,15488118943⟩]) (by decide +kernel)

private theorem edge_37_10 : GridCertificate 132078 37 10 (Raw.primary.price 10) :=
  Biv.grid_sound (xs:=[
    ⟨475,275,469,4,5542036,5061309905⟩,
    ⟨434,260,422,3,6859842,4107426992⟩,
    ⟨577,333,598,4,8381228,14191078165⟩]) (by decide +kernel)

private theorem edge_38_10 : GridCertificate 132078 38 10 (Raw.primary.price 10) :=
  Biv.grid_sound (xs:=[
    ⟨475,275,472,4,5682785,5145801726⟩,
    ⟨375,241,395,3,7018031,2931514040⟩,
    ⟨561,324,594,4,8559552,13117286005⟩]) (by decide +kernel)

private theorem edge_34_11 : GridCertificate 132078 34 11 (Raw.primary.price 11) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1114,561,1098,10,4901780,116733954707⟩,
    ⟨1029,576,1033,9,5413876,112856634371⟩,
    ⟨979,582,997,8,6377620,113630878468⟩,
    ⟨901,584,966,7,7870350,114854901008⟩,
    ⟨1258,544,1286,8,8024580,184883409523⟩]) (by decide +kernel)

private theorem edge_35_11 : GridCertificate 132078 35 11 (Raw.primary.price 11) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1003,526,998,9,5039238,85349827923⟩,
    ⟨998,559,1014,9,5558036,101060669819⟩,
    ⟨946,565,989,8,6534391,104332808584⟩,
    ⟨881,572,962,7,8046656,108495029549⟩,
    ⟨1221,528,1267,8,8202904,166607695952⟩]) (by decide +kernel)

private theorem edge_23_13_repriced : GridCertificate 132078 23 13 154081999999999743 :=
  Biv.tight_grid_sound (xs:=[
    ⟨5996,2383,5328,50,3115836,53722677595923⟩,
    ⟨6126,2488,5471,52,3153195,61370012144902⟩,
    ⟨6825,2780,6102,58,3171886,95355964081921⟩,
    ⟨6889,2823,6155,58,3188217,100377899518828⟩,
    ⟨6880,2825,6160,58,3238150,100715993489602⟩,
    ⟨6858,2761,6140,57,3280930,96240614027972⟩,
    ⟨6726,2775,6059,57,3334343,94045960332363⟩,
    ⟨6726,2775,6067,57,3356657,94352598017204⟩,
    ⟨6726,2775,6075,57,3370200,94659730154889⟩,
    ⟨5966,2467,5383,50,3403661,58954361349709⟩,
    ⟨5966,2467,5391,50,3428616,59170133723126⟩,
    ⟨5950,2483,5393,50,3488322,59978283364009⟩,
    ⟨5918,2499,5383,50,3537127,60463317305194⟩,
    ⟨5918,2531,5399,50,3584763,62461510635238⟩,
    ⟨5880,2528,5384,50,3645085,61881440839665⟩,
    ⟨5880,2528,5400,50,3683189,62334767757661⟩,
    ⟨5794,2549,5348,50,3743422,61852402259449⟩,
    ⟨5794,2549,5364,50,3780816,62308267963153⟩,
    ⟨5711,2569,5299,49,3882301,61991742914076⟩,
    ⟨5711,2569,5303,49,3896738,62107283943904⟩,
    ⟨5711,2569,5335,49,4014579,63035208164640⟩,
    ⟨5790,2516,5380,47,4149898,63016755940345⟩,
    ⟨5629,2525,5272,46,4296631,61015648664044⟩,
    ⟨5426,2627,5202,47,4514995,63193544353958⟩,
    ⟨5474,2627,5246,45,4781852,66108930139559⟩,
    ⟨6153,3568,6145,56,5120466,162668936033351⟩,
    ⟨4585,2842,4631,40,5653660,60623800363066⟩,
    ⟨5937,3620,6241,53,6339571,179191625897902⟩,
    ⟨5886,2439,5501,32,6419664,77125957206495⟩]) (by decide +kernel)

private theorem edge_17_14 : GridCertificate 132078 17 14 (Raw.primary.price 14) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1389,543,1199,11,2616402,146212620626⟩,
    ⟨1682,643,1453,13,2818322,305673576228⟩,
    ⟨1681,649,1461,13,2925645,315266990606⟩,
    ⟨1654,658,1448,13,3010745,316451774484⟩,
    ⟨1631,668,1437,13,3116445,319494564236⟩,
    ⟨1631,668,1440,13,3141998,321140572729⟩,
    ⟨1309,527,1152,10,3223982,129291605403⟩,
    ⟨1309,535,1156,10,3290001,134249761917⟩,
    ⟨1645,639,1443,12,3297174,305582645037⟩,
    ⟨1641,640,1443,12,3365444,306502024092⟩,
    ⟨1633,640,1441,12,3425589,305437825130⟩,
    ⟨1623,656,1438,12,3448560,318944997067⟩,
    ⟨1583,652,1412,12,3572749,301166673498⟩,
    ⟨1325,543,1186,10,3611012,147209456525⟩,
    ⟨1309,559,1179,10,3737336,153570674640⟩,
    ⟨1325,575,1197,10,3772337,168657975261⟩,
    ⟨1245,575,1141,10,3892732,149541905869⟩,
    ⟨1245,583,1149,10,4047910,156381177524⟩,
    ⟨1253,583,1166,10,4253056,162166373512⟩,
    ⟨1525,707,1431,12,4543882,365094431681⟩,
    ⟨892,446,851,7,4926093,50940722746⟩,
    ⟨932,462,900,7,5508141,62990311204⟩,
    ⟨1697,644,1295,1,5528044,417249925131⟩]) (by decide +kernel)

private theorem edge_18_14 : GridCertificate 132078 18 14 (Raw.primary.price 14) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1389,549,1201,11,2753708,149850263157⟩,
    ⟨1277,510,1109,10,2874811,110545009096⟩,
    ⟨1303,517,1134,10,2958472,119885141656⟩,
    ⟨1532,615,1343,12,3070177,237644254174⟩,
    ⟨1524,624,1343,12,3153606,244314050499⟩,
    ⟨1562,631,1377,12,3264565,265591927963⟩,
    ⟨1562,631,1379,12,3286708,266541122076⟩,
    ⟨1544,647,1372,12,3391600,276269028981⟩,
    ⟨1544,647,1375,12,3436796,277756830436⟩,
    ⟨1544,658,1378,12,3444070,288629262038⟩,
    ⟨1591,657,1418,12,3574294,308965276229⟩,
    ⟨1544,658,1392,12,3597589,295890781891⟩,
    ⟨1317,559,1184,10,3723527,155212491005⟩,
    ⟨1293,575,1170,10,3762329,159339286370⟩,
    ⟨1293,575,1176,10,3890433,161356691499⟩,
    ⟨1325,575,1206,10,3925927,171794067734⟩,
    ⟨1261,575,1163,10,4048018,156843709204⟩,
    ⟨1261,599,1171,10,4205382,173107682838⟩,
    ⟨1221,615,1150,10,4413418,174271287195⟩,
    ⟨1261,559,1166,9,4708341,156879104922⟩,
    ⟨892,446,859,7,5095937,52127614582⟩,
    ⟨868,526,856,7,5686185,72237375322⟩,
    ⟨1673,635,1277,1,5706368,399710289000⟩]) (by decide +kernel)

private theorem edge_19_14 : GridCertificate 132078 19 14 (Raw.primary.price 14) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1547,604,1342,12,2891013,229282759810⟩,
    ⟨1309,517,1139,10,2997779,121204479076⟩,
    ⟨1532,621,1345,12,3098622,242999039916⟩,
    ⟨1536,630,1354,12,3198406,253952893656⟩,
    ⟨1534,638,1359,12,3296467,262583841547⟩,
    ⟨1524,640,1357,12,3368083,263182874244⟩,
    ⟨1556,640,1387,12,3431418,277874908234⟩,
    ⟨1589,648,1413,12,3508521,298119456389⟩,
    ⟨1589,648,1421,12,3583591,302283760852⟩,
    ⟨1586,649,1424,12,3590966,304759970917⟩,
    ⟨1560,657,1406,12,3722999,302455505168⟩,
    ⟨1578,651,1426,12,3746618,307622409769⟩,
    ⟨1293,567,1175,10,3874306,156598693215⟩,
    ⟨1325,575,1205,10,3913647,171457786979⟩,
    ⟨1293,575,1185,10,4043530,164419611812⟩,
    ⟨1293,592,1185,10,4079517,174308430732⟩,
    ⟨1261,591,1173,10,4203304,169229413865⟩,
    ⟨1261,599,1181,10,4362854,176786368373⟩,
    ⟨1253,615,1185,10,4573781,187932886801⟩,
    ⟨1444,676,1364,11,4872801,308828044120⟩,
    ⟨892,510,866,7,5265781,70026052200⟩,
    ⟨932,526,915,7,5864228,85840490139⟩,
    ⟨1651,626,1256,1,5884692,380701652021⟩]) (by decide +kernel)

private theorem edge_11_15 : GridCertificate 132078 11 15 (Raw.primary.price 15) :=
  Biv.grid_sound (xs:=[
    ⟨716,261,587,5,1989961,8503094872⟩,
    ⟨867,319,720,6,2400516,19369656496⟩,
    ⟨867,319,722,6,2423980,19502393277⟩,
    ⟨874,324,737,6,2640299,21110085382⟩,
    ⟨863,332,735,6,2879534,21938486761⟩,
    ⟨863,332,738,6,2923156,22159200632⟩,
    ⟨845,341,731,6,3126485,22758253958⟩,
    ⟨840,343,734,6,3272439,23241016964⟩,
    ⟨834,345,733,6,3338803,23417457284⟩,
    ⟨820,352,724,6,3395087,23596501211⟩,
    ⟨817,354,724,6,3450589,23852865237⟩,
    ⟨817,354,726,6,3495436,24014880504⟩,
    ⟨817,354,727,6,3506750,24096075399⟩,
    ⟨732,304,644,5,3587864,14219686871⟩,
    ⟨732,304,645,5,3587878,14273816420⟩,
    ⟨714,307,633,5,3632193,13884087332⟩,
    ⟨724,304,641,5,3669672,14052765800⟩,
    ⟨732,304,649,5,3731793,14491366250⟩,
    ⟨732,312,651,5,3856248,15368353388⟩,
    ⟨708,313,638,5,3999814,14699254045⟩,
    ⟨708,313,639,5,4020488,14755747985⟩,
    ⟨754,320,675,5,4186252,17680768923⟩,
    ⟨771,325,692,5,4348517,19400824981⟩,
    ⟨740,327,674,5,4543875,18386247013⟩,
    ⟨744,371,658,4,4561985,24625265462⟩,
    ⟨803,360,729,5,4636424,27148025382⟩]) (by decide +kernel)

private theorem edge_12_15 : GridCertificate 132078 12 15 (Raw.primary.price 15) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1432,500,1187,10,2285670,132137760800⟩,
    ⟨1432,523,1205,10,2443623,148771047798⟩,
    ⟨1306,519,1116,10,2663163,121227741467⟩,
    ⟨1314,529,1134,10,2861663,130618994276⟩,
    ⟨1496,590,1294,11,3058512,215471288015⟩,
    ⟨1448,615,1270,11,3226391,222366906585⟩,
    ⟨1540,598,1350,11,3377111,245402331366⟩,
    ⟨1472,614,1309,11,3523488,238926562989⟩,
    ⟨1488,614,1330,11,3673787,248542087555⟩,
    ⟨1455,594,1289,10,3812590,224090250205⟩,
    ⟨1487,594,1315,10,3817476,235456692617⟩,
    ⟨1515,597,1342,10,3958284,250050613395⟩,
    ⟨1515,597,1350,10,4091687,253709358922⟩,
    ⟨1506,613,1354,10,4331717,269412752867⟩,
    ⟨1224,550,1136,9,4577698,146816908220⟩,
    ⟨1508,613,1385,10,4814748,284713348601⟩]) (by decide +kernel)

private theorem edge_13_15 : GridCertificate 132078 13 15 (Raw.primary.price 15) :=
  Biv.tight_grid_sound (xs:=[
    ⟨1489,554,1258,11,2343047,179071230554⟩,
    ⟨1420,566,1216,11,2516870,171010700999⟩,
    ⟨1420,582,1221,11,2690692,181801932203⟩,
    ⟨1298,532,1120,10,2806537,127974584329⟩,
    ⟨1330,536,1153,10,2922381,139494192736⟩,
    ⟨1414,594,1238,11,3038620,195375112685⟩,
    ⟨1410,602,1242,11,3154858,201924366543⟩,
    ⟨1485,604,1307,11,3267693,230776109248⟩,
    ⟨1485,604,1313,11,3380528,233387205371⟩,
    ⟨1471,610,1309,11,3494789,235977553575⟩,
    ⟨1426,570,1256,10,3609050,193867878845⟩,
    ⟨1288,577,1166,10,3735152,164746312045⟩,
    ⟨1296,585,1180,10,3861254,174289681562⟩,
    ⟨1471,610,1313,10,4003300,247276485454⟩,
    ⟨1402,629,1271,10,4145346,242378625182⟩,
    ⟨1046,508,972,8,4329204,89493042760⟩,
    ⟨1014,508,956,8,4513061,85699886032⟩,
    ⟨982,476,915,7,4945102,71977160458⟩,
    ⟨674,388,645,5,4993072,23202885864⟩]) (by decide +kernel)

private theorem edge_6_16 : GridCertificate 132078 6 16 (Raw.primary.price 16) :=
  Biv.grid_sound (xs:=[
    ⟨462,171,371,3,1680479,1496812955⟩,
    ⟨469,177,380,3,1713514,1687081908⟩,
    ⟨700,270,578,5,2031114,9099424650⟩,
    ⟨732,282,609,5,2218965,11186673786⟩,
    ⟨700,283,586,5,2252875,10224043702⟩,
    ⟨707,283,595,5,2450833,10619651013⟩,
    ⟨723,292,610,5,2648790,11960756731⟩,
    ⟨712,293,609,5,2811077,11980806785⟩,
    ⟨722,297,619,5,2973365,12794294562⟩,
    ⟨734,301,635,5,3104444,13975512338⟩,
    ⟨720,304,627,5,3235524,13791695992⟩,
    ⟨729,313,636,5,3373143,15105465523⟩,
    ⟨720,312,634,5,3510760,14888633263⟩,
    ⟨654,261,567,4,3655752,8660211540⟩,
    ⟨653,264,569,4,3800743,8932276473⟩,
    ⟨715,328,642,5,3923128,16903890718⟩]) (by decide +kernel)


private theorem edge_u3 {b : ℕ} (h₃ : 3 ≤ 3 * b) (h₄ : broad.limit 3 < b) (h₅ : b < bottom7110 3) : EdgeGoal b 3 := by
  unfold EdgeGoal
  rw [show broad.limit 3 = 45 by decide +kernel] at h₄
  rw [show bottom7110 3 = 53 by decide +kernel] at h₅
  have hl : 46 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_46_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_48_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_49_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_50_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_51_3⟩
  · exact ⟨by decide +kernel, Or.inl edge_52_3⟩

private theorem edge_u4 {b : ℕ} (h₃ : 4 ≤ 3 * b) (h₄ : broad.limit 4 < b) (h₅ : b < bottom7110 4) : EdgeGoal b 4 := by
  unfold EdgeGoal
  rw [show broad.limit 4 = 42 by decide +kernel] at h₄
  rw [show bottom7110 4 = 51 by decide +kernel] at h₅
  have hl : 43 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_43_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_46_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_48_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_49_4⟩
  · exact ⟨by decide +kernel, Or.inl edge_50_4⟩

private theorem edge_u5 {b : ℕ} (h₃ : 5 ≤ 3 * b) (h₄ : broad.limit 5 < b) (h₅ : b < bottom7110 5) : EdgeGoal b 5 := by
  unfold EdgeGoal
  rw [show broad.limit 5 = 40 by decide +kernel] at h₄
  rw [show bottom7110 5 = 50 by decide +kernel] at h₅
  have hl : 41 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_41_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_46_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_48_5⟩
  · exact ⟨by decide +kernel, Or.inl edge_49_5⟩

private theorem edge_u6 {b : ℕ} (h₃ : 6 ≤ 3 * b) (h₄ : broad.limit 6 < b) (h₅ : b < bottom7110 6) : EdgeGoal b 6 := by
  unfold EdgeGoal
  rw [show broad.limit 6 = 38 by decide +kernel] at h₄
  rw [show bottom7110 6 = 48 by decide +kernel] at h₅
  have hl : 39 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_39_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_46_6⟩
  · exact ⟨by decide +kernel, Or.inl edge_47_6⟩

private theorem edge_u7 {b : ℕ} (h₃ : 7 ≤ 3 * b) (h₄ : broad.limit 7 < b) (h₅ : b < bottom7110 7) : EdgeGoal b 7 := by
  unfold EdgeGoal
  rw [show broad.limit 7 = 36 by decide +kernel] at h₄
  rw [show bottom7110 7 = 46 by decide +kernel] at h₅
  have hl : 37 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_37_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_39_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_44_7⟩
  · exact ⟨by decide +kernel, Or.inl edge_45_7⟩

private theorem edge_u8 {b : ℕ} (h₃ : 8 ≤ 3 * b) (h₄ : broad.limit 8 < b) (h₅ : b < bottom7110 8) : EdgeGoal b 8 := by
  unfold EdgeGoal
  rw [show broad.limit 8 = 33 by decide +kernel] at h₄
  rw [show bottom7110 8 = 44 by decide +kernel] at h₅
  have hl : 34 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_34_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_35_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_36_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_37_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_39_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_42_8⟩
  · exact ⟨by decide +kernel, Or.inl edge_43_8⟩

private theorem edge_u9 {b : ℕ} (h₃ : 9 ≤ 3 * b) (h₄ : broad.limit 9 < b) (h₅ : b < bottom7110 9) : EdgeGoal b 9 := by
  unfold EdgeGoal
  rw [show broad.limit 9 = 30 by decide +kernel] at h₄
  rw [show bottom7110 9 = 42 by decide +kernel] at h₅
  have hl : 31 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_31_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_32_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_33_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_34_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_35_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_36_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_37_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_39_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_40_9⟩
  · exact ⟨by decide +kernel, Or.inl edge_41_9⟩

private theorem edge_u10 {b : ℕ} (h₃ : 10 ≤ 3 * b) (h₄ : broad.limit 10 < b) (h₅ : b < bottom7110 10) : EdgeGoal b 10 := by
  unfold EdgeGoal
  rw [show broad.limit 10 = 35 by decide +kernel] at h₄
  rw [show bottom7110 10 = 39 by decide +kernel] at h₅
  have hl : 36 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_36_10⟩
  · exact ⟨by decide +kernel, Or.inl edge_37_10⟩
  · exact ⟨by decide +kernel, Or.inl edge_38_10⟩

private theorem edge_u11 {b : ℕ} (h₃ : 11 ≤ 3 * b) (h₄ : broad.limit 11 < b) (h₅ : b < bottom7110 11) : EdgeGoal b 11 := by
  unfold EdgeGoal
  rw [show broad.limit 11 = 31 by decide +kernel] at h₄
  rw [show bottom7110 11 = 36 by decide +kernel] at h₅
  have hl : 32 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry11, PassedgeTry11.valid, fun h => edge_small_11 h, 93400000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_32_11⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry11, PassedgeTry11.valid, fun h => edge_small_11 h, 93400000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_33_11⟩)⟩
  · exact ⟨by decide +kernel, Or.inl edge_34_11⟩
  · exact ⟨by decide +kernel, Or.inl edge_35_11⟩

private theorem edge_u12 {b : ℕ} (h₃ : 12 ≤ 3 * b) (h₄ : broad.limit 12 < b) (h₅ : b < bottom7110 12) : EdgeGoal b 12 := by
  unfold EdgeGoal
  rw [show broad.limit 12 = 26 by decide +kernel] at h₄
  rw [show bottom7110 12 = 32 by decide +kernel] at h₅
  have hl : 27 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩

private theorem edge_u13 {b : ℕ} (h₃ : 13 ≤ 3 * b) (h₄ : broad.limit 13 < b) (h₅ : b < bottom7110 13) : EdgeGoal b 13 := by
  unfold EdgeGoal
  rw [show broad.limit 13 = 0 by decide +kernel] at h₄
  rw [show bottom7110 13 = 26 by decide +kernel] at h₅
  have hl : 5 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_5_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_6_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_7_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_8_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_9_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_10_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_11_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_12_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_13_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_14_13⟩
  · exact ⟨by decide +kernel, Or.inl edge_15_13⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_16_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_17_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_18_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 106200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_19_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry1212, PassedgeTry1212.valid, fun h => edge_small_1212 h, 60000000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_20_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry21_13, PassedgeTry21_13.valid, fun h => edge_small_21_13 h, 154200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_21_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry22_13, PassedgeTry22_13.valid, fun h => edge_small_22_13 h, 154200000000000000, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_22_13⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨edgeTry23_13, PassedgeTry23_13.valid, fun h => edge_small_23_13 h, 154081999999999743, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, edge_23_13_repriced⟩)⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩
  · exact ⟨by decide +kernel, Or.inr (Or.inr (by decide +kernel))⟩

private theorem edge_u14 {b : ℕ} (h₃ : 14 ≤ 3 * b) (h₄ : broad.limit 14 < b) (h₅ : b < bottom7110 14) : EdgeGoal b 14 := by
  unfold EdgeGoal
  rw [show broad.limit 14 = 0 by decide +kernel] at h₄
  rw [show bottom7110 14 = 20 by decide +kernel] at h₅
  have hl : 5 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_5_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_6_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_7_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_8_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_9_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_10_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_11_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_12_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_13_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_14_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_15_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_16_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_17_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_18_14⟩
  · exact ⟨by decide +kernel, Or.inl edge_19_14⟩

private theorem edge_u15 {b : ℕ} (h₃ : 15 ≤ 3 * b) (h₄ : broad.limit 15 < b) (h₅ : b < bottom7110 15) : EdgeGoal b 15 := by
  unfold EdgeGoal
  rw [show broad.limit 15 = 0 by decide +kernel] at h₄
  rw [show bottom7110 15 = 14 by decide +kernel] at h₅
  have hl : 5 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_5_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_6_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_7_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_8_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_9_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_10_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_11_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_12_15⟩
  · exact ⟨by decide +kernel, Or.inl edge_13_15⟩

private theorem edge_u16 {b : ℕ} (h₃ : 16 ≤ 3 * b) (h₄ : broad.limit 16 < b) (h₅ : b < bottom7110 16) : EdgeGoal b 16 := by
  unfold EdgeGoal
  rw [show broad.limit 16 = 0 by decide +kernel] at h₄
  rw [show bottom7110 16 = 7 by decide +kernel] at h₅
  have hl : 6 ≤ b := by omega
  interval_cases b
  · exact ⟨by decide +kernel, Or.inl edge_6_16⟩
theorem edge_options {b u : ℕ} (h : Edge b u) :
    Below b u (256+b) (111+u) (primary.price u) ∧
    (GridCertificate 132078 b u (primary.price u) ∨
     (∃ (W : Trial) (_ : W.Checked) (_ : ∀ {e v}, possible W e v → graphI e v (W.price v) true) (n : ℕ),
       W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
       n + 256 + W.price (111-u) < target ∧ GridCertificate 132078 b u n) ∨
     Swell.edgeCore b u) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  interval_cases u
  · exact edge_u3 h₃ h₄ h₅
  · exact edge_u4 h₃ h₄ h₅
  · exact edge_u5 h₃ h₄ h₅
  · exact edge_u6 h₃ h₄ h₅
  · exact edge_u7 h₃ h₄ h₅
  · exact edge_u8 h₃ h₄ h₅
  · exact edge_u9 h₃ h₄ h₅
  · exact edge_u10 h₃ h₄ h₅
  · exact edge_u11 h₃ h₄ h₅
  · exact edge_u12 h₃ h₄ h₅
  · exact edge_u13 h₃ h₄ h₅
  · exact edge_u14 h₃ h₄ h₅
  · exact edge_u15 h₃ h₄ h₅
  · exact edge_u16 h₃ h₄ h₅
end Aster71.Contact
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

theorem entryPoint (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078)
    (hc : fam.labels.card = 250220000000000000) (τ : Swell.Trace ρ fam D S)
    (move : LightTransfer ρ E) :
    ∃ R : Form k, Source ρ fam R E ∧ PrimaryHit ρ fam R E := by
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ fam (fun {_} hz => fit _ hz)
  obtain ⟨F,h,mode⟩ := fast_launch ρ fam fit q
  obtain ⟨H,hH,cap,large⟩ := h.fast_first hc fit q mode
  have hf : Seed fam (fieldJet E ρ fam) F := ⟨h.ne,h.low,h.thin,h.higher,h.vanishes,hc.symm⟩
  have hx : Excess fam (fieldJet E ρ fam) F 1 H startFocus := by
    refine ⟨hH,by simpa using hH.divides,?_⟩
    rw [sites_one]
    refine lt_of_le_of_lt ?_ large
    have hd := index_le_degree H
    change 1958 * Raw.index H * 1000000000000 ≤
      (1908 * max (Raw.index H) (3 * H.totalDegree - 657) + 150 * H.totalDegree) * 1000000000000
    omega
  obtain ⟨active,_⟩ := hx.focus q hf PassstartFocus.valid (Reserve.one _ _ _ rfl rfl)
  obtain ⟨R,hR,ha⟩ := new_seed (E:=E) ρ fam (fun {_} hz => fit _ hz) hc.symm
  have src : Source ρ fam R E := ⟨hR,ha,⟨q⟩⟩
  refine ⟨R,src,?_⟩
  by_cases high : primary.price (Raw.index H) < (hits fam (fieldJet E ρ fam) H).card
  case neg =>
    have bound := le_of_not_gt high
    have band := lightPossible active.full.low (index_le_degree H) cap (large.trans_le bound)
    have safe := of_decide_eq_true (limits_sound lightGuard band)
    have light : Rich fam (fieldJet E ρ fam) F H (price7110 H.totalDegree (Raw.index H)) :=
      ⟨hH,active.full,large⟩
    have div := return_factor hR q.toSetup light safe
    exact move τ src fit ⟨⟨hH.prime,div,hH.positive⟩,active.full,large⟩ band bound
  have rich : Rich fam (fieldJet E ρ fam) F H (primary.price (Raw.index H)) := ⟨hH,active.full,high⟩
  have first : Excess fam (fieldJet E ρ fam) F 1 H primary :=
    ⟨hH,hx.joint,by rw [sites_one]; exact high⟩
  rcases cap with cap | cap
  · have safe := of_decide_eq_true (limits_sound entryGuard (rich.possible (W:=broad) hf cap.2))
    exact ⟨H,first.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩
  obtain ⟨safe,plan⟩ := edge_options cap
  have hr : Rich fam (fieldJet E ρ fam) R H (primary.price (Raw.index H)) :=
    ⟨(first.return_to hR (one_dvd _) q.toSetup rich safe).toAtom,rich.full,rich.large⟩
  exfalso
  rcases plan with hc | ⟨W,hW,hsmall,n,he,hj,ho,hb,hc⟩ | hecore
  · exact grid_reject src hr hc le_rfl fit
  · apply grid_reject src _ hc le_rfl fit
    refine ⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀ => ?_⟩
    have hd := hr.reserve q.toSetup he hj ho.sound
    obtain ⟨G,hG⟩ := hR.retry (W:=W) q.toSetup hr.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 256) _) hb)
    obtain ⟨hg,hk⟩ := hG.focus q hR hW hd
    exact hg.reject q hR (graph_sound (hsmall (hg.possible hR hk)))
  · exact Swell.kill_edge_core τ src fit hr hecore

end Aster71.Contact
end
