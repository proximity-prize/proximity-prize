import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
def gapPlan106 : Plan := ⟨5523080,5523635,35000,2042,521,397,6051606932,20258851⟩
theorem gapPlan106_q1 : Ticket gapPlan106 1 1647250777690803895 ⟨1755751432969152,1276928464626,425642821542,0⟩ ⟨1756670282953152,647682966306,215894322102,0⟩ := by decide +kernel
theorem gapPlan106_q2 : Ticket gapPlan106 2 3294501555381607790 ⟨3511502779263900,2553856867566,851285622522,0⟩ ⟨3513340479231900,1295365870926,431788623642,0⟩ := by decide +kernel
theorem gapPlan106_deg : gapPlan106.degree ≤ 13374 := by decide +kernel
def gapPlan106high : Plan := ⟨5523080,5523635,36500,850,230,165,2519279704,5137246⟩
theorem gapPlan106high_q1 : Ticket gapPlan106high 1 176943667490580744 ⟨78978826870608,1636741620612,545580540204,0⟩ ⟨79048378085328,1588787387892,529595795964,0⟩ := by decide +kernel
theorem gapPlan106high_q2 : Ticket gapPlan106high 2 353887334981161488 ⟨157957638364944,3273482922966,1091160974322,0⟩ ⟨158096740794384,3177574457526,1059191485842,0⟩ := by decide +kernel
def gapPlan106_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1676620596,320,1058,431753,1135719446,1676652575,0,0⟩
theorem gapPlan106_allow1 : Binary6407NativeCaps.allowance (gapPlan106.m-gapPlan106.tilt) gapPlan106.degree (gapPlan106.weight+gapPlan106.s*(gapPlan106.upper-1048574)) (gapPlan106.s*(gapPlan106high.gap-1)) 1 (gapPlan106.price 1) 23055332509419256 gapPlan106_wit1=true := by decide +kernel
def gapPlan106_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1676620596,320,1058,431753,1135719446,3353305150,0,0⟩
theorem gapPlan106_allow2 : Binary6407NativeCaps.allowance (gapPlan106.m-gapPlan106.tilt) gapPlan106.degree (gapPlan106.weight+gapPlan106.s*(gapPlan106.upper-1048574)) (gapPlan106.s*(gapPlan106high.gap-1)) 2 (gapPlan106.price 2) 46110665018838512 gapPlan106_wit2=true := by decide +kernel
def gapPlan107 : Plan := ⟨5523636,5524151,35000,2058,516,395,6098799270,21367898⟩
theorem gapPlan107_q1 : Ticket gapPlan107 1 1742534866578388569 ⟨1867855474820508,885578801328,295192933776,0⟩ ⟨1868781746572188,260732761488,86910920496,0⟩ := by decide +kernel
theorem gapPlan107_q2 : Ticket gapPlan107 2 3485069733156777138 ⟨3735710862218748,1771157562480,590385854160,0⟩ ⟨3737563405722108,521465482800,173821827600,0⟩ := by decide +kernel
theorem gapPlan107_deg : gapPlan107.degree ≤ 13374 := by decide +kernel
def gapPlan107high : Plan := ⟨5523636,5524151,36500,850,230,165,2519194564,5107202⟩
theorem gapPlan107high_q1 : Ticket gapPlan107high 1 175910715791348366 ⟨78516862154640,1627179877260,542393292420,0⟩ ⟨78586413369360,1579225644540,526408548180,0⟩ := by decide +kernel
theorem gapPlan107high_q2 : Ticket gapPlan107high 2 351821431582696732 ⟨157033708933008,3254359436262,1084786478754,0⟩ ⟨157172811362448,3158450970822,1052816990274,0⟩ := by decide +kernel
def gapPlan107_wit1 : B6407IntFarkas.CapWitness := ⟨true,106,1681601332,320,1077,431734,1125131681,1681633406,0,0⟩
theorem gapPlan107_allow1 : Binary6407NativeCaps.allowance (gapPlan107.m-gapPlan107.tilt) gapPlan107.degree (gapPlan107.weight+gapPlan107.s*(gapPlan107.upper-1048574)) (gapPlan107.s*(gapPlan107high.gap-1)) 1 (gapPlan107.price 1) 24088284208651634 gapPlan107_wit1=true := by decide +kernel
def gapPlan107_wit2 : B6407IntFarkas.CapWitness := ⟨true,106,1681601332,320,1077,431734,1125131681,3363266812,0,0⟩
theorem gapPlan107_allow2 : Binary6407NativeCaps.allowance (gapPlan107.m-gapPlan107.tilt) gapPlan107.degree (gapPlan107.weight+gapPlan107.s*(gapPlan107.upper-1048574)) (gapPlan107.s*(gapPlan107high.gap-1)) 2 (gapPlan107.price 2) 48176568417303268 gapPlan107_wit2=true := by decide +kernel
def gapPlan108 : Plan := ⟨5524152,5524629,35000,2195,550,421,6504590902,21140860⟩
theorem gapPlan108_q1 : Ticket gapPlan108 1 1838769446250932074 ⟨2101740849915816,1269543608226,423181202742,0⟩ ⟨2102864231021736,512504827506,170834942502,0⟩ := by decide +kernel
theorem gapPlan108_q2 : Ticket gapPlan108 2 3677538892501864148 ⟨4203481600405560,2539087157952,846362385984,0⟩ ⟨4205728362617400,1025009596512,341669865504,0⟩ := by decide +kernel
theorem gapPlan108_deg : gapPlan108.degree ≤ 13374 := by decide +kernel
def gapPlan108high : Plan := ⟨5524152,5524629,36500,850,230,165,2519115694,5070095⟩
theorem gapPlan108high_q1 : Ticket gapPlan108high 1 174634902951311777 ⟨77946294829536,1615370277654,538456759218,0⟩ ⟨78015846044256,1567416044934,522472014978,0⟩ := by decide +kernel
theorem gapPlan108high_q2 : Ticket gapPlan108high 2 349269805902623554 ⟨155892574282800,3230740237050,1076913412350,0⟩ ⟨156031676712240,3134831771610,1044943923870,0⟩ := by decide +kernel
def gapPlan108_wit1 : B6407IntFarkas.CapWitness := ⟨true,112,896637338,640,1061,431750,1197423432,1408984206,0,0⟩
theorem gapPlan108_allow1 : Binary6407NativeCaps.allowance (gapPlan108.m-gapPlan108.tilt) gapPlan108.degree (gapPlan108.weight+gapPlan108.s*(gapPlan108.upper-1048574)) (gapPlan108.s*(gapPlan108high.gap-1)) 1 (gapPlan108.price 1) 25364097048688223 gapPlan108_wit1=true := by decide +kernel
def gapPlan108_wit2 : B6407IntFarkas.CapWitness := ⟨true,112,896637338,640,1061,431750,1197423432,2817968412,0,0⟩
theorem gapPlan108_allow2 : Binary6407NativeCaps.allowance (gapPlan108.m-gapPlan108.tilt) gapPlan108.degree (gapPlan108.weight+gapPlan108.s*(gapPlan108.upper-1048574)) (gapPlan108.s*(gapPlan108high.gap-1)) 2 (gapPlan108.price 2) 50728194097376446 gapPlan108_wit2=true := by decide +kernel
def gapPlan109 : Plan := ⟨5524630,5525072,35000,2194,552,422,6501444287,21818636⟩
theorem gapPlan109_q1 : Ticket gapPlan109 1 1898775746277920623 ⟨2170705661353260,1619208737946,539736245982,0⟩ ⟨2171831559621420,857950053786,285983351262,0⟩ := by decide +kernel
theorem gapPlan109_q2 : Ticket gapPlan109 2 3797551492555841246 ⟨4341411223208196,3238417403190,1079472467730,0⟩ ⟨4343663019744516,1715900034870,571966678290,0⟩ := by decide +kernel
theorem gapPlan109_deg : gapPlan109.degree ≤ 13374 := by decide +kernel
def gapPlan109high : Plan := ⟨5524630,5525072,36500,850,230,165,2519042599,5043818⟩
theorem gapPlan109high_q1 : Ticket gapPlan109high 1 173731454731940356 ⟨77542252530192,1607007412188,535669137396,0⟩ ⟨77611803744912,1559053179468,519684393156,0⟩ := by decide +kernel
theorem gapPlan109high_q2 : Ticket gapPlan109high 2 347462909463880712 ⟨155084489684112,3214014506118,1071338168706,0⟩ ⟨155223592113552,3118106040678,1039368680226,0⟩ := by decide +kernel
def gapPlan109_wit1 : B6407IntFarkas.CapWitness := ⟨true,114,897240269,640,1044,431767,1201631105,1384480132,0,0⟩
theorem gapPlan109_allow1 : Binary6407NativeCaps.allowance (gapPlan109.m-gapPlan109.tilt) gapPlan109.degree (gapPlan109.weight+gapPlan109.s*(gapPlan109.upper-1048574)) (gapPlan109.s*(gapPlan109high.gap-1)) 1 (gapPlan109.price 1) 26267545268059644 gapPlan109_wit1=true := by decide +kernel
def gapPlan109_wit2 : B6407IntFarkas.CapWitness := ⟨true,114,897240269,640,1044,431767,1201631105,2768960264,0,0⟩
theorem gapPlan109_allow2 : Binary6407NativeCaps.allowance (gapPlan109.m-gapPlan109.tilt) gapPlan109.degree (gapPlan109.weight+gapPlan109.s*(gapPlan109.upper-1048574)) (gapPlan109.s*(gapPlan109high.gap-1)) 2 (gapPlan109.price 2) 52535090536119288 gapPlan109_wit2=true := by decide +kernel
def gapPlan110 : Plan := ⟨5525073,5525461,35000,2124,523,402,6293840669,22345579⟩
theorem gapPlan110_q1 : Ticket gapPlan110 1 1871529392296087838 ⟨2065683900891732,1028761244334,342920414778,0⟩ ⟨2066686098790932,363692182014,121230727338,0⟩ := by decide +kernel
theorem gapPlan110_q2 : Ticket gapPlan110 2 3743058784592175676 ⟨4131367709332344,2057522443920,685840814640,0⟩ ⟨4133372105130744,727384319280,242461439760,0⟩ := by decide +kernel
theorem gapPlan110_deg : gapPlan110.degree ≤ 13374 := by decide +kernel
def gapPlan110high : Plan := ⟨5525073,5525461,36500,850,230,165,2518978414,5065509⟩
theorem gapPlan110high_q1 : Ticket gapPlan110high 1 174477234344020617 ⟨77875779246144,1613910746466,537970248822,0⟩ ⟨77945330460864,1565956513746,521985504582,0⟩ := by decide +kernel
theorem gapPlan110high_q2 : Ticket gapPlan110high 2 348954468688041234 ⟨155751543116016,3227821174674,1075940391558,0⟩ ⟨155890645545456,3131912709234,1043970903078,0⟩ := by decide +kernel
def gapPlan110_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1727004672,320,1058,431753,1139974321,1727037612,0,0⟩
theorem gapPlan110_allow1 : Binary6407NativeCaps.allowance (gapPlan110.m-gapPlan110.tilt) gapPlan110.degree (gapPlan110.weight+gapPlan110.s*(gapPlan110.upper-1048574)) (gapPlan110.s*(gapPlan110high.gap-1)) 1 (gapPlan110.price 1) 25521765655979383 gapPlan110_wit1=true := by decide +kernel
def gapPlan110_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1727004672,320,1058,431753,1139974321,3454075224,0,0⟩
theorem gapPlan110_allow2 : Binary6407NativeCaps.allowance (gapPlan110.m-gapPlan110.tilt) gapPlan110.degree (gapPlan110.weight+gapPlan110.s*(gapPlan110.upper-1048574)) (gapPlan110.s*(gapPlan110high.gap-1)) 2 (gapPlan110.price 2) 51043531311958766 gapPlan110_wit2=true := by decide +kernel
def gapPlan111 : Plan := ⟨5525462,5525798,35000,1997,492,378,5917386735,22546846⟩
theorem gapPlan111_q1 : Ticket gapPlan111 1 1775674744945122664 ⟨1842861452416668,1115685502740,371895167580,0⟩ ⟨1843694695523868,562538914020,187512971340,0⟩ := by decide +kernel
theorem gapPlan111_q2 : Ticket gapPlan111 2 3551349489890245328 ⟨3685722823091556,2231370957060,743790319020,0⟩ ⟨3687389309305956,1125077779620,375025926540,0⟩ := by decide +kernel
theorem gapPlan111_deg : gapPlan111.degree ≤ 13374 := by decide +kernel
def gapPlan111high : Plan := ⟨5525462,5525798,36500,850,230,165,2518922809,5102148⟩
theorem gapPlan111high_q1 : Ticket gapPlan111high 1 175736939505353144 ⟨78439150475952,1625571401328,541857133776,0⟩ ⟨78508701690672,1577617168608,525872389536,0⟩ := by decide +kernel
theorem gapPlan111high_q2 : Ticket gapPlan111high 2 351473879010706288 ⟨156878285575632,3251142484398,1083714161466,0⟩ ⟨157017388005072,3155234018958,1051744672986,0⟩ := by decide +kernel
def gapPlan111_wit1 : B6407IntFarkas.CapWitness := ⟨true,102,1624034509,320,1117,431694,1074170267,1624065485,0,0⟩
theorem gapPlan111_allow1 : Binary6407NativeCaps.allowance (gapPlan111.m-gapPlan111.tilt) gapPlan111.degree (gapPlan111.weight+gapPlan111.s*(gapPlan111.upper-1048574)) (gapPlan111.s*(gapPlan111high.gap-1)) 1 (gapPlan111.price 1) 24262060494646856 gapPlan111_wit1=true := by decide +kernel
def gapPlan111_wit2 : B6407IntFarkas.CapWitness := ⟨true,102,1624034509,320,1117,431694,1074170267,3248130970,0,0⟩
theorem gapPlan111_allow2 : Binary6407NativeCaps.allowance (gapPlan111.m-gapPlan111.tilt) gapPlan111.degree (gapPlan111.weight+gapPlan111.s*(gapPlan111.upper-1048574)) (gapPlan111.s*(gapPlan111high.gap-1)) 2 (gapPlan111.price 2) 48524120989293712 gapPlan111_wit2=true := by decide +kernel
def gapPlan112 : Plan := ⟨5525799,5526091,35000,2180,548,419,6459530538,19654804⟩
theorem gapPlan112_q1 : Ticket gapPlan112 1 1699446827169291706 ⟨1929854614386876,1487743124832,495914374944,0⟩ ⟨1930958231806236,742167004032,247389001344,0⟩ := by decide +kernel
theorem gapPlan112_q2 : Ticket gapPlan112 2 3398893654338583412 ⟨3859709130575748,2975486175612,991828725204,0⟩ ⟨3861916365414468,1484333934012,494777978004,0⟩ := by decide +kernel
theorem gapPlan112_deg : gapPlan112.degree ≤ 13374 := by decide +kernel
def gapPlan112high : Plan := ⟨5525799,5526091,36500,850,230,165,2518874464,5124295⟩
theorem gapPlan112high_q1 : Ticket gapPlan112high 1 176498397229436780 ⟨78779688771936,1632619861254,544206620418,0⟩ ⟨78849239986656,1584665628534,528221876178,0⟩ := by decide +kernel
theorem gapPlan112high_q2 : Ticket gapPlan112high 2 352996794458873560 ⟨157559362167600,3265239404250,1088413134750,0⟩ ⟨157698464597040,3169330938810,1056443646270,0⟩ := by decide +kernel
def gapPlan112_wit1 : B6407IntFarkas.CapWitness := ⟨true,112,891315815,640,1061,431750,1193168528,1408984206,0,0⟩
theorem gapPlan112_allow1 : Binary6407NativeCaps.allowance (gapPlan112.m-gapPlan112.tilt) gapPlan112.degree (gapPlan112.weight+gapPlan112.s*(gapPlan112.upper-1048574)) (gapPlan112.s*(gapPlan112high.gap-1)) 1 (gapPlan112.price 1) 23500602770563220 gapPlan112_wit1=true := by decide +kernel
def gapPlan112_wit2 : B6407IntFarkas.CapWitness := ⟨true,112,891315815,640,1061,431750,1193168528,2817968412,0,0⟩
theorem gapPlan112_allow2 : Binary6407NativeCaps.allowance (gapPlan112.m-gapPlan112.tilt) gapPlan112.degree (gapPlan112.weight+gapPlan112.s*(gapPlan112.upper-1048574)) (gapPlan112.s*(gapPlan112high.gap-1)) 2 (gapPlan112.price 2) 47001205541126440 gapPlan112_wit2=true := by decide +kernel
def gapPlan113 : Plan := ⟨5526092,5526345,35000,1927,482,369,5709773446,21029941⟩
theorem gapPlan113_q1 : Ticket gapPlan113 1 1604735427073483609 ⟨1610151409881888,1033572024018,344524008006,0⟩ ⟨1610910090566688,523018954818,174339651606,0⟩ := by decide +kernel
theorem gapPlan113_q2 : Ticket gapPlan113 2 3209470854146967218 ⟨3220302743192256,2067143999940,689047999980,0⟩ ⟨3221820104561856,1046037861540,348679287180,0⟩ := by decide +kernel
theorem gapPlan113_deg : gapPlan113.degree ≤ 13374 := by decide +kernel
def gapPlan113high : Plan := ⟨5526092,5526345,36500,850,230,165,2518832554,5162564⟩
theorem gapPlan113high_q1 : Ticket gapPlan113high 1 177814146770759275 ⟨79368123325104,1644799276656,548266425552,0⟩ ⟨79437674539824,1596845043936,532281681312,0⟩ := by decide +kernel
theorem gapPlan113high_q2 : Ticket gapPlan113high 2 355628293541518550 ⟨158736231273936,3289598235054,1096532745018,0⟩ ⟨158875333703376,3193689769614,1064563256538,0⟩ := by decide +kernel
def gapPlan113_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,1573598004,320,1149,431662,1052970885,1592152152,0,0⟩
theorem gapPlan113_allow1 : Binary6407NativeCaps.allowance (gapPlan113.m-gapPlan113.tilt) gapPlan113.degree (gapPlan113.weight+gapPlan113.s*(gapPlan113.upper-1048574)) (gapPlan113.s*(gapPlan113high.gap-1)) 1 (gapPlan113.price 1) 22184853229240725 gapPlan113_wit1=true := by decide +kernel
def gapPlan113_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,1573598004,320,1149,431662,1052970885,3184304304,0,0⟩
theorem gapPlan113_allow2 : Binary6407NativeCaps.allowance (gapPlan113.m-gapPlan113.tilt) gapPlan113.degree (gapPlan113.weight+gapPlan113.s*(gapPlan113.upper-1048574)) (gapPlan113.s*(gapPlan113high.gap-1)) 2 (gapPlan113.price 2) 44369706458481450 gapPlan113_wit2=true := by decide +kernel
def gapPlan114 : Plan := ⟨5526346,5526580,35000,2001,494,379,5928943379,21097338⟩
theorem gapPlan114_q1 : Ticket gapPlan114 1 1665701807676601251 ⟨1732706448611472,1772474490558,590824830186,0⟩ ⟨1733546238954672,1214531449758,404843816586,0⟩ := by decide +kernel
theorem gapPlan114_q2 : Ticket gapPlan114 2 3331403615353202502 ⟨3465412815086256,3544948898244,1181649632748,0⟩ ⟨3467092395772656,2429062816644,809687605548,0⟩ := by decide +kernel
theorem gapPlan114_deg : gapPlan114.degree ≤ 13374 := by decide +kernel
def gapPlan114high : Plan := ⟨5526346,5526580,36500,900,230,120,2666813039,4938626⟩
theorem gapPlan114high_q1 : Ticket gapPlan114high 1 177203946682480144 ⟨83150096541768,11405017727082,3801672575694,0⟩ ⟨83228638192488,11368963463562,3789654487854,0⟩ := by decide +kernel
theorem gapPlan114high_q2 : Ticket gapPlan114high 2 354407893364960288 ⟨166300176243864,22810033144656,7603344381552,0⟩ ⟨166457259545304,22737924617616,7579308205872,0⟩ := by decide +kernel
def gapPlan114_wit1 : B6407IntFarkas.CapWitness := ⟨true,102,1628176384,320,1117,431694,1078425723,1628207439,0,0⟩
theorem gapPlan114_allow1 : Binary6407NativeCaps.allowance (gapPlan114.m-gapPlan114.tilt) gapPlan114.degree (gapPlan114.weight+gapPlan114.s*(gapPlan114.upper-1048574)) (gapPlan114.s*(gapPlan114high.gap-1)) 1 (gapPlan114.price 1) 22795053317519856 gapPlan114_wit1=true := by decide +kernel
def gapPlan114_wit2 : B6407IntFarkas.CapWitness := ⟨true,102,1628176384,320,1117,431694,1078425723,3256414878,0,0⟩
theorem gapPlan114_allow2 : Binary6407NativeCaps.allowance (gapPlan114.m-gapPlan114.tilt) gapPlan114.degree (gapPlan114.weight+gapPlan114.s*(gapPlan114.upper-1048574)) (gapPlan114.s*(gapPlan114high.gap-1)) 2 (gapPlan114.price 2) 45590106635039712 gapPlan114_wit2=true := by decide +kernel
def gapPlan115 : Plan := ⟨5526581,5526809,35000,2058,514,393,6097747514,21272958⟩
theorem gapPlan115_q1 : Ticket gapPlan115 1 1733062532826145127 ⟨1856667571767912,2576483566380,858827855460,0⟩ ⟨1857590672180712,1957350973500,652450324500,0⟩ := by decide +kernel
theorem gapPlan115_q2 : Ticket gapPlan115 2 3466125065652290254 ⟨3713335056249336,5152967012898,1717655670966,0⟩ ⟨3715181257074936,3914701827138,1304900609046,0⟩ := by decide +kernel
theorem gapPlan115_deg : gapPlan115.degree ≤ 13374 := by decide +kernel
def gapPlan115high : Plan := ⟨5526581,5526809,36500,900,230,120,2666785559,4908020⟩
theorem gapPlan115high_q1 : Ticket gapPlan115high 1 176107809306688958 ⟨82634701540536,11334332925234,3778110975078,0⟩ ⟨82713243191256,11298278661714,3766092887238,0⟩ := by decide +kernel
theorem gapPlan115high_q2 : Ticket gapPlan115high 2 352215618613377916 ⟨165269386241400,22668663540960,7556221180320,0⟩ ⟨165426469542840,22596555013920,7532185004640,0⟩ := by decide +kernel
def gapPlan115_wit1 : B6407IntFarkas.CapWitness := ⟨true,105,1679871181,320,1086,431725,1120899942,1679903222,0,0⟩
theorem gapPlan115_allow1 : Binary6407NativeCaps.allowance (gapPlan115.m-gapPlan115.tilt) gapPlan115.degree (gapPlan115.weight+gapPlan115.s*(gapPlan115.upper-1048574)) (gapPlan115.s*(gapPlan115high.gap-1)) 1 (gapPlan115.price 1) 23891190693311042 gapPlan115_wit1=true := by decide +kernel
def gapPlan115_wit2 : B6407IntFarkas.CapWitness := ⟨true,105,1679871181,320,1086,431725,1120899942,3359806444,0,0⟩
theorem gapPlan115_allow2 : Binary6407NativeCaps.allowance (gapPlan115.m-gapPlan115.tilt) gapPlan115.degree (gapPlan115.weight+gapPlan115.s*(gapPlan115.upper-1048574)) (gapPlan115.s*(gapPlan115high.gap-1)) 2 (gapPlan115.price 2) 47782381386622084 gapPlan115_wit2=true := by decide +kernel
def gapPlan116 : Plan := ⟨5526810,5527032,35000,2178,543,416,6453208615,21457373⟩
theorem gapPlan116_q1 : Ticket gapPlan116 1 1849221458403144620 ⟨2096066600937876,1519489493406,506496497802,0⟩ ⟨2097159194516916,786732156126,262244052042,0⟩ := by decide +kernel
theorem gapPlan116_q2 : Ticket gapPlan116 2 3698442916806289240 ⟨4192133104180992,3038978917476,1012992972492,0⟩ ⟨4194318291339072,1573464242916,524488080972,0⟩ := by decide +kernel
theorem gapPlan116_deg : gapPlan116.degree ≤ 13374 := by decide +kernel
def gapPlan116high : Plan := ⟨5526810,5527032,36500,900,230,120,2666758799,4865244⟩
theorem gapPlan116high_q1 : Ticket gapPlan116high 1 174575797308201895 ⟨81914367731064,11235541411026,3745180470342,0⟩ ⟨81992909381784,11199487147506,3733162382502,0⟩ := by decide +kernel
theorem gapPlan116high_q2 : Ticket gapPlan116high 2 349151594616403790 ⟨163828718622456,22471080512544,7490360170848,0⟩ ⟨163985801923896,22398971985504,7466323995168,0⟩ := by decide +kernel
def gapPlan116_wit1 : B6407IntFarkas.CapWitness := ⟨true,111,888484660,640,1070,431741,1182555875,1421564422,0,0⟩
theorem gapPlan116_allow1 : Binary6407NativeCaps.allowance (gapPlan116.m-gapPlan116.tilt) gapPlan116.degree (gapPlan116.weight+gapPlan116.s*(gapPlan116.upper-1048574)) (gapPlan116.s*(gapPlan116high.gap-1)) 1 (gapPlan116.price 1) 25423202691798105 gapPlan116_wit1=true := by decide +kernel
def gapPlan116_wit2 : B6407IntFarkas.CapWitness := ⟨true,111,888484660,640,1070,431741,1182555875,2843128844,0,0⟩
theorem gapPlan116_allow2 : Binary6407NativeCaps.allowance (gapPlan116.m-gapPlan116.tilt) gapPlan116.degree (gapPlan116.weight+gapPlan116.s*(gapPlan116.upper-1048574)) (gapPlan116.s*(gapPlan116high.gap-1)) 2 (gapPlan116.price 2) 50846405383596210 gapPlan116_wit2=true := by decide +kernel
def gapPlan117 : Plan := ⟨5527033,5527249,35000,2080,517,395,6162756544,23602589⟩
theorem gapPlan117_q1 : Ticket gapPlan117 1 1940682854337438794 ⟨2100256868730504,4607335151694,1535778383898,0⟩ ⟨2101205869768104,3974870990574,1324956996858,0⟩ := by decide +kernel
theorem gapPlan117_q2 : Ticket gapPlan117 2 3881365708674877588 ⟨4200513648469236,9214670109330,3071556703110,0⟩ ⟨4202411650544436,7949741787090,2649913929030,0⟩ := by decide +kernel
theorem gapPlan117_deg : gapPlan117.degree ≤ 13374 := by decide +kernel
def gapPlan117high : Plan := ⟨5527033,5527249,36500,900,230,120,2666732759,4830897⟩
theorem gapPlan117high_q1 : Ticket gapPlan117high 1 173345673980697109 ⟨81335975516880,11156216739750,3718738913250,0⟩ ⟨81414517167600,11120162476230,3706720825410,0⟩ := by decide +kernel
theorem gapPlan117high_q2 : Ticket gapPlan117high 2 346691347961394218 ⟨162671934194088,22312431169992,7437477056664,0⟩ ⟨162829017495528,22240322642952,7413440880984,0⟩ := by decide +kernel
def gapPlan117_wit1 : B6407IntFarkas.CapWitness := ⟨true,106,1695599821,320,1077,431734,1127259212,1695632162,0,0⟩
theorem gapPlan117_allow1 : Binary6407NativeCaps.allowance (gapPlan117.m-gapPlan117.tilt) gapPlan117.degree (gapPlan117.weight+gapPlan117.s*(gapPlan117.upper-1048574)) (gapPlan117.s*(gapPlan117high.gap-1)) 1 (gapPlan117.price 1) 26653326019302891 gapPlan117_wit1=true := by decide +kernel
def gapPlan117_wit2 : B6407IntFarkas.CapWitness := ⟨true,106,1695599821,320,1077,431734,1127259212,3391264324,0,0⟩
theorem gapPlan117_allow2 : Binary6407NativeCaps.allowance (gapPlan117.m-gapPlan117.tilt) gapPlan117.degree (gapPlan117.weight+gapPlan117.s*(gapPlan117.upper-1048574)) (gapPlan117.s*(gapPlan117high.gap-1)) 2 (gapPlan117.price 2) 53306652038605782 gapPlan117_wit2=true := by decide +kernel
def gapPlan118 : Plan := ⟨5527250,5527460,35000,2091,522,400,6195265051,24573657⟩
theorem gapPlan118_q1 : Ticket gapPlan118 1 2033469618819379910 ⟨2213708788269024,1040692175118,346897391706,0⟩ ⟨2214676650643104,390353551038,130117850346,0⟩ := by decide +kernel
theorem gapPlan118_q2 : Ticket gapPlan118 2 4066939237638759820 ⟨4427417486445984,2081384309034,693794769678,0⟩ ⟨4429353211194144,780707060874,260235686958,0⟩ := by decide +kernel
theorem gapPlan118_deg : gapPlan118.degree ≤ 13374 := by decide +kernel
def gapPlan118high : Plan := ⟨5527250,5527460,36500,900,230,120,2666707439,4793045⟩
theorem gapPlan118high_q1 : Ticket gapPlan118high 1 171990036068069069 ⟨80698560252336,11068797242934,3689599080978,0⟩ ⟨80777101903056,11032742979414,3677580993138,0⟩ := by decide +kernel
theorem gapPlan118high_q2 : Ticket gapPlan118high 2 343980072136138138 ⟨161397103665000,22137592176360,7379197392120,0⟩ ⟨161554186966440,22065483649320,7355161216440,0⟩ := by decide +kernel
def gapPlan118_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1706609869,320,1058,431753,1137846883,1706642420,0,0⟩
theorem gapPlan118_allow1 : Binary6407NativeCaps.allowance (gapPlan118.m-gapPlan118.tilt) gapPlan118.degree (gapPlan118.weight+gapPlan118.s*(gapPlan118.upper-1048574)) (gapPlan118.s*(gapPlan118high.gap-1)) 1 (gapPlan118.price 1) 28008963931930931 gapPlan118_wit1=true := by decide +kernel
def gapPlan118_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1706609869,320,1058,431753,1137846883,3413284840,0,0⟩
theorem gapPlan118_allow2 : Binary6407NativeCaps.allowance (gapPlan118.m-gapPlan118.tilt) gapPlan118.degree (gapPlan118.weight+gapPlan118.s*(gapPlan118.upper-1048574)) (gapPlan118.s*(gapPlan118high.gap-1)) 2 (gapPlan118.price 2) 56017927863861862 gapPlan118_wit2=true := by decide +kernel
def gapPlan119 : Plan := ⟨5527461,5527670,35000,2165,539,381,6414425001,25679896⟩
theorem gapPlan119_q1 : Ticket gapPlan119 1 2198638615349062029 ⟨2477331351191748,85713259457394,28571086485798,0⟩ ⟨2478403148969988,85055692312674,28351897437558,0⟩ := by decide +kernel
theorem gapPlan119_q2 : Ticket gapPlan119 2 4397277230698124058 ⟨4954662605905932,171426515577822,57142171859274,0⟩ ⟨4956806201462412,170111381288382,56703793762794,0⟩ := by decide +kernel
theorem gapPlan119_deg : gapPlan119.degree ≤ 13374 := by decide +kernel
def gapPlan119high : Plan := ⟨5527461,5527670,36500,1000,250,120,2962959439,4282903⟩
theorem gapPlan119high_q1 : Ticket gapPlan119high 1 169801376464367976 ⟨88244291803872,14104223546778,4701407848926,0⟩ ⟨88350017683392,14060897376858,4686965792286,0⟩ := by decide +kernel
theorem gapPlan119high_q2 : Ticket gapPlan119high 2 339602752928735952 ⟨176488562999232,28208443799988,9402814599996,0⟩ ⟨176700014758272,28121791460148,9373930486716,0⟩ := by decide +kernel
def gapPlan119_wit1 : B6407IntFarkas.CapWitness := ⟨true,111,882848564,640,1070,431741,1174045889,1421564422,0,0⟩
theorem gapPlan119_allow1 : Binary6407NativeCaps.allowance (gapPlan119.m-gapPlan119.tilt) gapPlan119.degree (gapPlan119.weight+gapPlan119.s*(gapPlan119.upper-1048574)) (gapPlan119.s*(gapPlan119high.gap-1)) 1 (gapPlan119.price 1) 30197623535632024 gapPlan119_wit1=true := by decide +kernel
def gapPlan119_wit2 : B6407IntFarkas.CapWitness := ⟨true,111,882848564,640,1070,431741,1174045889,2843128844,0,0⟩
theorem gapPlan119_allow2 : Binary6407NativeCaps.allowance (gapPlan119.m-gapPlan119.tilt) gapPlan119.degree (gapPlan119.weight+gapPlan119.s*(gapPlan119.upper-1048574)) (gapPlan119.s*(gapPlan119high.gap-1)) 2 (gapPlan119.price 2) 60395247071264048 gapPlan119_wit2=true := by decide +kernel
def gapPlan120 : Plan := ⟨5527671,5527890,35000,2159,538,196,6396593779,24241129⟩
theorem gapPlan120_q1 : Ticket gapPlan120 1 2070377961882497866 ⟨2326429703051232,366321640472622,122107213490874,0⟩ ⟨2327493470430432,366028177484142,122009392494714,0⟩ := by decide +kernel
theorem gapPlan120_q2 : Ticket gapPlan120 2 4140755923764995732 ⟨4652859310123824,732643265833128,244214421944376,0⟩ ⟨4654986844882224,732056339856168,244018779952056,0⟩ := by decide +kernel
theorem gapPlan120_deg : gapPlan120.degree ≤ 13374 := by decide +kernel
def gapPlan120high : Plan := ⟨5527671,5527890,36500,1000,250,120,2962933039,4326901⟩
theorem gapPlan120high_q1 : Ticket gapPlan120high 1 171541656665267530 ⟨89151025114848,14249133951642,4749711317214,0⟩ ⟨89256750994368,14205807781722,4735269260574,0⟩ := by decide +kernel
theorem gapPlan120high_q2 : Ticket gapPlan120high 2 343083313330535060 ⟨178302029621184,28498264609716,9499421536572,0⟩ ⟨178513481380224,28411612269876,9470537423292,0⟩ := by decide +kernel
def gapPlan120_wit1 : B6407IntFarkas.CapWitness := ⟨true,110,880646554,640,1079,431732,1171942779,1434371308,0,0⟩
theorem gapPlan120_allow1 : Binary6407NativeCaps.allowance (gapPlan120.m-gapPlan120.tilt) gapPlan120.degree (gapPlan120.weight+gapPlan120.s*(gapPlan120.upper-1048574)) (gapPlan120.s*(gapPlan120high.gap-1)) 1 (gapPlan120.price 1) 28457343334732470 gapPlan120_wit1=true := by decide +kernel
def gapPlan120_wit2 : B6407IntFarkas.CapWitness := ⟨true,110,880646554,640,1079,431732,1171942779,2868742616,0,0⟩
theorem gapPlan120_allow2 : Binary6407NativeCaps.allowance (gapPlan120.m-gapPlan120.tilt) gapPlan120.degree (gapPlan120.weight+gapPlan120.s*(gapPlan120.upper-1048574)) (gapPlan120.s*(gapPlan120high.gap-1)) 2 (gapPlan120.price 2) 56914686669464940 gapPlan120_wit2=true := by decide +kernel
def gapPlan121 : Plan := ⟨5527891,5528183,35000,2096,523,13,6209964248,22742669⟩
theorem gapPlan121_q1 : Ticket gapPlan121 1 1886482305903960304 ⟨2058172053360900,803688604473240,267896201491080,0⟩ ⟨2059146472399620,803667991533480,267889330511160,0⟩ := by decide +kernel
theorem gapPlan121_q2 : Ticket gapPlan121 2 3772964611807920608 ⟨4116344016215448,1607377173604722,535792391201574,0⟩ ⟨4118292854292888,1607335947725202,535778649241734,0⟩ := by decide +kernel
theorem gapPlan121_deg : gapPlan121.degree ≤ 13374 := by decide +kernel
def gapPlan121high : Plan := ⟨5527891,5528183,36500,831,211,68,2462134863,5263459⟩
theorem gapPlan121high_q1 : Ticket gapPlan121high 1 174024915308685496 ⟨75351300303168,18499444857270,6166481619090,0⟩ ⟨75412747841568,18482474715750,6160824905250,0⟩ := by decide +kernel
theorem gapPlan121high_q2 : Ticket gapPlan121high 2 348049830617370992 ⟨150702586288212,36998886199374,12332962066458,0⟩ ⟨150825481365012,36964945916334,12321648638778,0⟩ := by decide +kernel
def gapPlan121_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1710542029,320,1058,431753,1139974321,1710574655,0,0⟩
theorem gapPlan121_allow1 : Binary6407NativeCaps.allowance (gapPlan121.m-gapPlan121.tilt) gapPlan121.degree (gapPlan121.weight+gapPlan121.s*(gapPlan121.upper-1048574)) (gapPlan121.s*(gapPlan121high.gap-1)) 1 (gapPlan121.price 1) 25974084691314504 gapPlan121_wit1=true := by decide +kernel
def gapPlan121_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1710542029,320,1058,431753,1139974321,3421149310,0,0⟩
theorem gapPlan121_allow2 : Binary6407NativeCaps.allowance (gapPlan121.m-gapPlan121.tilt) gapPlan121.degree (gapPlan121.weight+gapPlan121.s*(gapPlan121.upper-1048574)) (gapPlan121.s*(gapPlan121high.gap-1)) 2 (gapPlan121.price 2) 51948169382629008 gapPlan121_wit2=true := by decide +kernel
def gapPlan122 : Plan := ⟨5528184,5528605,35000,2056,511,2,6091457485,23071409⟩
theorem gapPlan122_q1 : Ticket gapPlan122 1 1875203569456821518 ⟨2005821763309068,811184492797686,270394830932562,0⟩ ⟨2006738211531468,811180246652406,270393415550802,0⟩ := by decide +kernel
theorem gapPlan122_q2 : Ticket gapPlan122 2 3750407138913643036 ⟨4011643439670912,1622368950432318,540789650144106,0⟩ ⟨4013476336115712,1622360458141758,540786819380586,0⟩ := by decide +kernel
theorem gapPlan122_deg : gapPlan122.degree ≤ 13374 := by decide +kernel
def gapPlan122high : Plan := ⟨5528184,5528605,36500,910,243,77,2696170798,4742083⟩
theorem gapPlan122high_q1 : Ticket gapPlan122high 1 174239510343497101 ⟨83105011770252,21052725800040,7017575266680,0⟩ ⟨83189403847212,21028569446520,7009523148840,0⟩ := by decide +kernel
theorem gapPlan122high_q2 : Ticket gapPlan122high 2 348479020686994202 ⟨166210006012200,42105447159804,14035149053268,0⟩ ⟨166378790166120,42057134452764,14019044817588,0⟩ := by decide +kernel
def gapPlan122_wit1 : B6407IntFarkas.CapWitness := ⟨true,105,1676148736,320,1086,431725,1114517216,1676180706,0,0⟩
theorem gapPlan122_allow1 : Binary6407NativeCaps.allowance (gapPlan122.m-gapPlan122.tilt) gapPlan122.degree (gapPlan122.weight+gapPlan122.s*(gapPlan122.upper-1048574)) (gapPlan122.s*(gapPlan122high.gap-1)) 1 (gapPlan122.price 1) 25759489656502899 gapPlan122_wit1=true := by decide +kernel
def gapPlan122_wit2 : B6407IntFarkas.CapWitness := ⟨true,105,1676148736,320,1086,431725,1114517216,3352361412,0,0⟩
theorem gapPlan122_allow2 : Binary6407NativeCaps.allowance (gapPlan122.m-gapPlan122.tilt) gapPlan122.degree (gapPlan122.weight+gapPlan122.s*(gapPlan122.upper-1048574)) (gapPlan122.s*(gapPlan122high.gap-1)) 2 (gapPlan122.price 2) 51518979313005798 gapPlan122_wit2=true := by decide +kernel
def gapPlan123 : Plan := ⟨5528606,5529213,35000,2056,518,1,6091457750,22853459⟩
theorem gapPlan123_q1 : Ticket gapPlan123 1 1864500531354723019 ⟨1997720277065280,816594417295650,272198139098550,0⟩ ⟨1998647803399200,816591549579570,272197183193190,0⟩ := by decide +kernel
theorem gapPlan123_q2 : Ticket gapPlan123 2 3729001062709446038 ⟨3995440466708568,1633188798856116,544396266285372,0⟩ ⟨3997295519376408,1633183063423956,544394354474652,0⟩ := by decide +kernel
theorem gapPlan123_deg : gapPlan123.degree ≤ 13374 := by decide +kernel
def gapPlan123high : Plan := ⟨5528606,5529213,38000,1100,270,0,3259049199,3987688⟩
theorem gapPlan123high_q1 : Ticket gapPlan123high 1 173108284158809781 ⟨98695114618152,39900385242018,13300128414006,0⟩ ⟨98833631318472,39899984888898,13299994962966,0⟩ := by decide +kernel
theorem gapPlan123high_q2 : Ticket gapPlan123high 2 346216568317619562 ⟨197390204479752,79800760475208,26600253491736,0⟩ ⟨197667237880392,79799959768968,26599986589656,0⟩ := by decide +kernel
def gapPlan123_wit1 : B6407IntFarkas.CapWitness := ⟨true,111,1682440192,320,1030,431781,1174550524,1682472282,0,0⟩
theorem gapPlan123_allow1 : Binary6407NativeCaps.allowance (gapPlan123.m-gapPlan123.tilt) gapPlan123.degree (gapPlan123.weight+gapPlan123.s*(gapPlan123.upper-1048574)) (gapPlan123.s*(gapPlan123high.gap-1)) 1 (gapPlan123.price 1) 26890715841190219 gapPlan123_wit1=true := by decide +kernel
def gapPlan123_wit2 : B6407IntFarkas.CapWitness := ⟨true,111,1682440192,320,1030,431781,1174550524,3364944564,0,0⟩
theorem gapPlan123_allow2 : Binary6407NativeCaps.allowance (gapPlan123.m-gapPlan123.tilt) gapPlan123.degree (gapPlan123.weight+gapPlan123.s*(gapPlan123.upper-1048574)) (gapPlan123.s*(gapPlan123high.gap-1)) 2 (gapPlan123.price 2) 53781431682380438 gapPlan123_wit2=true := by decide +kernel
def gapPlan124 : Plan := ⟨5529214,5530088,35000,2056,513,1,6091456875,22966313⟩
theorem gapPlan124_q1 : Ticket gapPlan124 1 1868777852606275871 ⟨1999800261778128,813211750497006,271070583499002,0⟩ ⟨2000719878873648,813208908643326,271069636214442,0⟩ := by decide +kernel
theorem gapPlan124_q2 : Ticket gapPlan124 2 3737555705212551742 ⟨3999600436473324,1626423465581748,542141155193916,0⟩ ⟨4001439670664364,1626417781874388,542139260624796,0⟩ := by decide +kernel
theorem gapPlan124_deg : gapPlan124.degree ≤ 13374 := by decide +kernel
def gapPlan124high : Plan := ⟨5529214,5530088,38000,1100,270,0,3259049199,3989564⟩
theorem gapPlan124high_q1 : Ticket gapPlan124high 1 173230138542420648 ⟨98741557909704,39919161803346,13306387267782,0⟩ ⟨98880074610024,39918761450226,13306253816742,0⟩ := by decide +kernel
theorem gapPlan124high_q2 : Ticket gapPlan124high 2 346460277084841296 ⟨197483091062856,79838313597864,26612771199288,0⟩ ⟨197760124463496,79837512891624,26612504297208,0⟩ := by decide +kernel
def gapPlan124_wit1 : B6407IntFarkas.CapWitness := ⟨true,110,1678088602,320,1039,431772,1163501107,1678120609,0,0⟩
theorem gapPlan124_allow1 : Binary6407NativeCaps.allowance (gapPlan124.m-gapPlan124.tilt) gapPlan124.degree (gapPlan124.weight+gapPlan124.s*(gapPlan124.upper-1048574)) (gapPlan124.s*(gapPlan124high.gap-1)) 1 (gapPlan124.price 1) 26768861457579352 gapPlan124_wit1=true := by decide +kernel
def gapPlan124_wit2 : B6407IntFarkas.CapWitness := ⟨true,110,1678088602,320,1039,431772,1163501107,3356241218,0,0⟩
theorem gapPlan124_allow2 : Binary6407NativeCaps.allowance (gapPlan124.m-gapPlan124.tilt) gapPlan124.degree (gapPlan124.weight+gapPlan124.s*(gapPlan124.upper-1048574)) (gapPlan124.s*(gapPlan124high.gap-1)) 2 (gapPlan124.price 2) 53537722915158704 gapPlan124_wit2=true := by decide +kernel
def gapPlan125 : Plan := ⟨5530089,5531348,35000,2056,511,1,6091455615,23113078⟩
theorem gapPlan125_q1 : Ticket gapPlan125 1 1878822427854383897 ⟨2009444767185924,815420951731854,271806983910618,0⟩ ⟨2010361215408324,815418120233214,271806040077738,0⟩ := by decide +kernel
theorem gapPlan125_q2 : Ticket gapPlan125 2 3757644855708767794 ⟨4018889447424624,1630841868180738,543613956060246,0⟩ ⟨4020722343869424,1630836205183458,543612068394486,0⟩ := by decide +kernel
theorem gapPlan125_deg : gapPlan125.degree ≤ 13374 := by decide +kernel
def gapPlan125high : Plan := ⟨5530089,5531348,38000,1100,270,0,3259049199,3987978⟩
theorem gapPlan125high_q1 : Ticket gapPlan125high 1 173161449774159317 ⟨98702294018232,39864617735472,13288205911824,0⟩ ⟨98840810718552,39864217770432,13288072590144,0⟩ := by decide +kernel
theorem gapPlan125high_q2 : Ticket gapPlan125high 2 346322899548318634 ⟨197404563279912,79729225471818,26576408490606,0⟩ ⟨197681596680552,79728425541738,26576141847246,0⟩ := by decide +kernel
def gapPlan125_wit1 : B6407IntFarkas.CapWitness := ⟨true,109,1676410880,320,1048,431763,1159095682,1676442855,0,0⟩
theorem gapPlan125_allow1 : Binary6407NativeCaps.allowance (gapPlan125.m-gapPlan125.tilt) gapPlan125.degree (gapPlan125.weight+gapPlan125.s*(gapPlan125.upper-1048574)) (gapPlan125.s*(gapPlan125high.gap-1)) 1 (gapPlan125.price 1) 26837550225840683 gapPlan125_wit1=true := by decide +kernel
def gapPlan125_wit2 : B6407IntFarkas.CapWitness := ⟨true,109,1676410880,320,1048,431763,1159095682,3352885710,0,0⟩
theorem gapPlan125_allow2 : Binary6407NativeCaps.allowance (gapPlan125.m-gapPlan125.tilt) gapPlan125.degree (gapPlan125.weight+gapPlan125.s*(gapPlan125.upper-1048574)) (gapPlan125.s*(gapPlan125high.gap-1)) 2 (gapPlan125.price 2) 53675100451681366 gapPlan125_wit2=true := by decide +kernel
def gapPlan126 : Plan := ⟨5531349,5533163,35000,2033,508,1,6023310044,23297889⟩
theorem gapPlan126_q1 : Ticket gapPlan126 1 1875577231709066976 ⟨1984687737569016,807651520045956,269217173348652,0⟩ ⟨1985577955590456,807648737707476,269216245902492,0⟩ := by decide +kernel
theorem gapPlan126_q2 : Ticket gapPlan126 2 3751154463418133952 ⟨3969375389943372,1615303005422400,538434335140800,0⟩ ⟨3971155825986252,1615297440745440,538432480248480,0⟩ := by decide +kernel
theorem gapPlan126_deg : gapPlan126.degree ≤ 13374 := by decide +kernel
def gapPlan126high : Plan := ⟨5531349,5533163,38000,1100,270,0,3259049199,3986621⟩
theorem gapPlan126high_q1 : Ticket gapPlan126high 1 173102712320212234 ⟨98668699377168,39851048921490,13283682973830,0⟩ ⟨98807216077488,39850648956450,13283549652150,0⟩ := by decide +kernel
theorem gapPlan126high_q2 : Ticket gapPlan126high 2 346205424640424468 ⟨197337373997784,79702087843854,26567362614618,0⟩ ⟨197614407398424,79701287913774,26567095971258,0⟩ := by decide +kernel
def gapPlan126_wit1 : B6407IntFarkas.CapWitness := ⟨true,109,1660262810,320,1048,431763,1152451230,1660294477,0,0⟩
theorem gapPlan126_allow1 : Binary6407NativeCaps.allowance (gapPlan126.m-gapPlan126.tilt) gapPlan126.degree (gapPlan126.weight+gapPlan126.s*(gapPlan126.upper-1048574)) (gapPlan126.s*(gapPlan126high.gap-1)) 1 (gapPlan126.price 1) 26896287679787766 gapPlan126_wit1=true := by decide +kernel
def gapPlan126_wit2 : B6407IntFarkas.CapWitness := ⟨true,109,1660262810,320,1048,431763,1152451230,3320588954,0,0⟩
theorem gapPlan126_allow2 : Binary6407NativeCaps.allowance (gapPlan126.m-gapPlan126.tilt) gapPlan126.degree (gapPlan126.weight+gapPlan126.s*(gapPlan126.upper-1048574)) (gapPlan126.s*(gapPlan126high.gap-1)) 2 (gapPlan126.price 2) 53792575359575532 gapPlan126_wit2=true := by decide +kernel
def gapPlan127 : Plan := ⟨5533164,5535776,35000,2033,510,1,6023307431,23192001⟩
theorem gapPlan127_q1 : Ticket gapPlan127 1 1869425416826914114 ⟨1978776849930912,806942824254954,268980941418318,0⟩ ⟨1979670162282432,806940031685274,268980010561758,0⟩ := by decide +kernel
theorem gapPlan127_q2 : Ticket gapPlan127 2 3738850833653828228 ⟨3957553614533040,1613885613712650,537961871237550,0⟩ ⟨3959340239236080,1613880028573290,537960009524430,0⟩ := by decide +kernel
theorem gapPlan127_deg : gapPlan127.degree ≤ 13374 := by decide +kernel
def gapPlan127high : Plan := ⟨5533164,5535776,38000,1100,270,0,3259049199,3986123⟩
theorem gapPlan127high_q1 : Ticket gapPlan127high 1 173121752022636766 ⟨98656370614272,39846069356742,13282023118914,0⟩ ⟨98794887314592,39845669391702,13281889797234,0⟩ := by decide +kernel
theorem gapPlan127high_q2 : Ticket gapPlan127high 2 346243504045273532 ⟨197312716471992,79692128714358,26564042904786,0⟩ ⟨197589749872632,79691328784278,26563776261426,0⟩ := by decide +kernel
def gapPlan127_wit1 : B6407IntFarkas.CapWitness := ⟨true,109,1662307533,320,1048,431763,1156880865,1662339239,0,0⟩
theorem gapPlan127_allow1 : Binary6407NativeCaps.allowance (gapPlan127.m-gapPlan127.tilt) gapPlan127.degree (gapPlan127.weight+gapPlan127.s*(gapPlan127.upper-1048574)) (gapPlan127.s*(gapPlan127high.gap-1)) 1 (gapPlan127.price 1) 26877247977363234 gapPlan127_wit1=true := by decide +kernel
def gapPlan127_wit2 : B6407IntFarkas.CapWitness := ⟨true,109,1662307533,320,1048,431763,1156880865,3324678478,0,0⟩
theorem gapPlan127_allow2 : Binary6407NativeCaps.allowance (gapPlan127.m-gapPlan127.tilt) gapPlan127.degree (gapPlan127.weight+gapPlan127.s*(gapPlan127.upper-1048574)) (gapPlan127.s*(gapPlan127high.gap-1)) 2 (gapPlan127.price 2) 53754495954726468 gapPlan127_wit2=true := by decide +kernel
def gapPlan128 : Plan := ⟨5535777,5539539,35000,2096,527,1,6209958304,22490944⟩
theorem gapPlan128_q1 : Ticket gapPlan128 1 1870895840534516192 ⟨2041608408291732,833702221045746,277900740348582,0⟩ ⟨2042589405088212,833699246215266,277899748738422,0⟩ := by decide +kernel
theorem gapPlan128_q2 : Ticket gapPlan128 2 3741791681069032384 ⟨4083216725800560,1667404405019466,555801468339822,0⟩ ⟨4085178719393520,1667398455358506,555799485119502,0⟩ := by decide +kernel
theorem gapPlan128_deg : gapPlan128.degree ≤ 13374 := by decide +kernel
def gapPlan128high : Plan := ⟨5535777,5539539,38000,1100,270,0,3259049199,3984329⟩
theorem gapPlan128high_q1 : Ticket gapPlan128high 1 173084626121246625 ⟨98611957359984,39828130924698,13276043641566,0⟩ ⟨98750474060304,39827730959658,13275910319886,0⟩ := by decide +kernel
theorem gapPlan128high_q2 : Ticket gapPlan128high 2 346169252242493250 ⟨197223889963416,79656251850270,26552083950090,0⟩ ⟨197500923364056,79655451920190,26551817306730,0⟩ := by decide +kernel
def gapPlan128_wit1 : B6407IntFarkas.CapWitness := ⟨true,112,857656525,640,1061,431750,1194568663,1408984206,0,0⟩
theorem gapPlan128_allow1 : Binary6407NativeCaps.allowance (gapPlan128.m-gapPlan128.tilt) gapPlan128.degree (gapPlan128.weight+gapPlan128.s*(gapPlan128.upper-1048574)) (gapPlan128.s*(gapPlan128high.gap-1)) 1 (gapPlan128.price 1) 26914373878753375 gapPlan128_wit1=true := by decide +kernel
def gapPlan128_wit2 : B6407IntFarkas.CapWitness := ⟨true,112,857656525,640,1061,431750,1194568663,2817968412,0,0⟩
theorem gapPlan128_allow2 : Binary6407NativeCaps.allowance (gapPlan128.m-gapPlan128.tilt) gapPlan128.degree (gapPlan128.weight+gapPlan128.s*(gapPlan128.upper-1048574)) (gapPlan128.s*(gapPlan128high.gap-1)) 2 (gapPlan128.price 2) 53828747757506750 gapPlan128_wit2=true := by decide +kernel
def gapPlan129 : Plan := ⟨5539540,5544958,35000,2073,521,1,6141809129,22795898⟩
theorem gapPlan129_q1 : Ticket gapPlan129 1 1875816389335540202 ⟨2023783516773948,826195119466788,275398373155596,0⟩ ⟨2024732198717628,826192210766868,275397403588956,0⟩ := by decide +kernel
theorem gapPlan129_q2 : Ticket gapPlan129 2 3751632778671080404 ⟨4047566944761648,1652390202686922,550796734228974,0⟩ ⟨4049464308649008,1652384385287082,550794795095694,0⟩ := by decide +kernel
theorem gapPlan129_deg : gapPlan129.degree ≤ 13374 := by decide +kernel
def gapPlan129high : Plan := ⟨5539540,5544958,38000,1100,270,0,3259049199,3981988⟩
theorem gapPlan129high_q1 : Ticket gapPlan129high 1 173023780014670360 ⟨98554002271752,39804722970732,13268240990244,0⟩ ⟨98692518972072,39804323005692,13268107668564,0⟩ := by decide +kernel
theorem gapPlan129high_q2 : Ticket gapPlan129high 2 346047560029340720 ⟨197107979786952,79609435942338,26536478647446,0⟩ ⟨197385013187592,79608636012258,26536212004086,0⟩ := by decide +kernel
def gapPlan129_wit1 : B6407IntFarkas.CapWitness := ⟨true,111,1696858112,320,1030,431781,1181194699,1696890477,0,0⟩
theorem gapPlan129_allow1 : Binary6407NativeCaps.allowance (gapPlan129.m-gapPlan129.tilt) gapPlan129.degree (gapPlan129.weight+gapPlan129.s*(gapPlan129.upper-1048574)) (gapPlan129.s*(gapPlan129high.gap-1)) 1 (gapPlan129.price 1) 26975219985329640 gapPlan129_wit1=true := by decide +kernel
def gapPlan129_wit2 : B6407IntFarkas.CapWitness := ⟨true,111,1696858112,320,1030,431781,1181194699,3393780954,0,0⟩
theorem gapPlan129_allow2 : Binary6407NativeCaps.allowance (gapPlan129.m-gapPlan129.tilt) gapPlan129.degree (gapPlan129.weight+gapPlan129.s*(gapPlan129.upper-1048574)) (gapPlan129.s*(gapPlan129high.gap-1)) 2 (gapPlan129.price 2) 53950439970659280 gapPlan129_wit2=true := by decide +kernel
def gapPlan130 : Plan := ⟨5544959,5552761,35000,2136,539,1,6328455962,22081094⟩
theorem gapPlan130_q1 : Ticket gapPlan130 1 1875280780485895191 ⟨2084666606390100,853004983704606,284334994568202,0⟩ ⟨2085708204978900,853001883689166,284333961229722,0⟩ := by decide +kernel
theorem gapPlan130_q2 : Ticket gapPlan130 2 3750561560971790382 ⟨4169333118361752,1706009928774678,568669976258226,0⟩ ⟨4171416315539352,1706003728743798,568667909581266,0⟩ := by decide +kernel
theorem gapPlan130_deg : gapPlan130.degree ≤ 13374 := by decide +kernel
def gapPlan130high : Plan := ⟨5544959,5552761,38000,1100,270,0,3259049199,3979276⟩
theorem gapPlan130high_q1 : Ticket gapPlan130high 1 172987384560397944 ⟨98486862502728,39777605341020,13259201780340,0⟩ ⟨98625379203048,39777205375980,13259068458660,0⟩ := by decide +kernel
theorem gapPlan130high_q2 : Ticket gapPlan130high 2 345974769120795888 ⟨196973700248904,79555200682914,26518400227638,0⟩ ⟨197250733649544,79554400752834,26518133584278,0⟩ := by decide +kernel
def gapPlan130_wit1 : B6407IntFarkas.CapWitness := ⟨true,115,875613389,640,1036,431775,1221076686,1372544959,0,0⟩
theorem gapPlan130_allow1 : Binary6407NativeCaps.allowance (gapPlan130.m-gapPlan130.tilt) gapPlan130.degree (gapPlan130.weight+gapPlan130.s*(gapPlan130.upper-1048574)) (gapPlan130.s*(gapPlan130high.gap-1)) 1 (gapPlan130.price 1) 27011615439602056 gapPlan130_wit1=true := by decide +kernel
def gapPlan130_wit2 : B6407IntFarkas.CapWitness := ⟨true,115,875613389,640,1036,431775,1221076686,2745089918,0,0⟩
theorem gapPlan130_allow2 : Binary6407NativeCaps.allowance (gapPlan130.m-gapPlan130.tilt) gapPlan130.degree (gapPlan130.weight+gapPlan130.s*(gapPlan130.upper-1048574)) (gapPlan130.s*(gapPlan130high.gap-1)) 2 (gapPlan130.price 2) 54023230879204112 gapPlan130_wit2=true := by decide +kernel
def gapPlan131 : Plan := ⟨5552762,5563998,35000,2027,515,1,6005502577,23082300⟩
theorem gapPlan131_q1 : Ticket gapPlan131 1 1865067163562268190 ⟨1967837840343612,807929451008244,269309817002748,0⟩ ⟨1968733245426012,807926641776324,269308880592108,0⟩ := by decide +kernel
theorem gapPlan131_q2 : Ticket gapPlan131 2 3730134327124536380 ⟨3935675595426828,1615858867011096,538619622337032,0⟩ ⟨3937466405591628,1615853248547256,538617749515752,0⟩ := by decide +kernel
theorem gapPlan131_deg : gapPlan131.degree ≤ 13374 := by decide +kernel
def gapPlan131high : Plan := ⟨5552762,5563998,38000,1100,270,0,3259049199,3976602⟩
theorem gapPlan131high_q1 : Ticket gapPlan131high 1 172992979565375645 ⟨98420663482680,39750867678096,13250289226032,0⟩ ⟨98559180183000,39750467713056,13250155904352,0⟩ := by decide +kernel
theorem gapPlan131high_q2 : Ticket gapPlan131high 2 345985959130751290 ⟨196841302208808,79501725357066,26500575119022,0⟩ ⟨197118335609448,79500925426986,26500308475662,0⟩ := by decide +kernel
def gapPlan131_wit1 : B6407IntFarkas.CapWitness := ⟨true,110,1666187264,320,1039,431772,1167930650,1666219044,0,0⟩
theorem gapPlan131_allow1 : Binary6407NativeCaps.allowance (gapPlan131.m-gapPlan131.tilt) gapPlan131.degree (gapPlan131.weight+gapPlan131.s*(gapPlan131.upper-1048574)) (gapPlan131.s*(gapPlan131high.gap-1)) 1 (gapPlan131.price 1) 27006020434624355 gapPlan131_wit1=true := by decide +kernel
def gapPlan131_wit2 : B6407IntFarkas.CapWitness := ⟨true,110,1666187264,320,1039,431772,1167930650,3332438088,0,0⟩
theorem gapPlan131_allow2 : Binary6407NativeCaps.allowance (gapPlan131.m-gapPlan131.tilt) gapPlan131.degree (gapPlan131.weight+gapPlan131.s*(gapPlan131.upper-1048574)) (gapPlan131.s*(gapPlan131high.gap-1)) 2 (gapPlan131.price 2) 54012040869248710 gapPlan131_wit2=true := by decide +kernel
def gapPlan132 : Plan := ⟨5563999,5872020,35000,1000,211,0,2962771999,5177140⟩
theorem gapPlan132_q1 : Ticket gapPlan132 1 199999000000000000 ⟨99968474342004,0,0,24721184756904⟩ ⟨100059339156084,0,0,24720993715464⟩ := by decide +kernel
theorem gapPlan132_q2 : Ticket gapPlan132 2 399998000000000000 ⟨199936929370920,0,0,49442364737772⟩ ⟨200118658999080,0,0,49441982654892⟩ := by decide +kernel
theorem gapPlan132_deg : gapPlan132.degree ≤ 13374 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
