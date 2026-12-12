import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
def gapPlan60 : Plan := ⟨5486586,5490681,31000,1393,361,270,4137219481,43167735⟩
theorem gapPlan60_q1 : Ticket gapPlan60 1 2399988000000000000 ⟨1751850674894724,12488812857720,4162937619240,0⟩ ⟨1752146074006404,12286671074280,4095557024760,0⟩ := by decide +kernel
theorem gapPlan60_q2 : Ticket gapPlan60 2 4799976000000000000 ⟨3503701309205760,24977625426324,8325875142108,0⟩ ⟨3504292107429120,24573341859444,8191113953148,0⟩ := by decide +kernel
theorem gapPlan60_deg : gapPlan60.degree ≤ 6118 := by decide +kernel
def gapPlan60_hi : Plan := ⟨5486586,5490681,36000,800,180,140,2376193159,5395481⟩
theorem gapPlan60_hi_q1 : Ticket gapPlan60_hi 1 166085969808652526 ⟨68279775462528,188812387692,62937462564,0⟩ ⟨68328999289248,158776578972,52925526324,0⟩ := by decide +kernel
theorem gapPlan60_hi_q2 : Ticket gapPlan60_hi 2 332171939617305052 ⟨136559538268284,377624740626,125874913542,0⟩ ⟨136657985921724,317553123186,105851041062,0⟩ := by decide +kernel
theorem gapPlan60_hi_deg : gapPlan60_hi.degree ≤ 6118 := by decide +kernel
def gapPlan60_wit1 : B6407IntFarkas.CapWitness := ⟨true,77,1148138292,320,1463,431669,784979610,1904293718,0,0⟩
theorem gapPlan60_allow1 : Binary6407NativeCaps.allowance (gapPlan60.m-gapPlan60.tilt) gapPlan60.degree (gapPlan60.weight+gapPlan60.s*(gapPlan60.upper-1048574)) (gapPlan60.s*(gapPlan60_hi.gap-1)) 1 (gapPlan60.price 1) 33913030191347474 gapPlan60_wit1=true := by decide +kernel
def gapPlan60_wit2 : B6407IntFarkas.CapWitness := ⟨true,77,1148138292,320,1463,431669,784979610,2296320382,0,0⟩
theorem gapPlan60_allow2 : Binary6407NativeCaps.allowance (gapPlan60.m-gapPlan60.tilt) gapPlan60.degree (gapPlan60.weight+gapPlan60.s*(gapPlan60.upper-1048574)) (gapPlan60.s*(gapPlan60_hi.gap-1)) 2 (gapPlan60.price 2) 67826060382694948 gapPlan60_wit2=true := by decide +kernel
def gapPlan61 : Plan := ⟨5490682,5493753,31000,865,199,154,2568118177,23928202⟩
theorem gapPlan61_q1 : Ticket gapPlan61 1 799996000000000000 ⟨357092288898012,1089211449420,363070483140,0⟩ ⟨357155792748252,1049718887820,349906295940,0⟩ := by decide +kernel
theorem gapPlan61_q2 : Ticket gapPlan61 2 1599992000000000000 ⟨714184562872020,2178422853390,726140951130,0⟩ ⟨714311570572500,2099437730190,699812576730,0⟩ := by decide +kernel
theorem gapPlan61_deg : gapPlan61.degree ≤ 6118 := by decide +kernel
def gapPlan61_hi : Plan := ⟨5490682,5493753,36000,800,180,140,2375763079,6150942⟩
theorem gapPlan61_hi_q1 : Ticket gapPlan61_hi 1 189309885496274094 ⟨77841473094420,215070701130,71690233710,0⟩ ⟨77890696921140,185034892410,61678297470,0⟩ := by decide +kernel
theorem gapPlan61_hi_q2 : Ticket gapPlan61_hi 2 378619770992548188 ⟨155682933532068,430141367502,143380455834,0⟩ ⟨155781381185508,370069750062,123356583354,0⟩ := by decide +kernel
theorem gapPlan61_hi_deg : gapPlan61_hi.degree ≤ 6118 := by decide +kernel
def gapPlan61_wit1 : B6407IntFarkas.CapWitness := ⟨true,44,2762158900,80,2480,430652,446035829,3300775778,0,0⟩
theorem gapPlan61_allow1 : Binary6407NativeCaps.allowance (gapPlan61.m-gapPlan61.tilt) gapPlan61.degree (gapPlan61.weight+gapPlan61.s*(gapPlan61.upper-1048574)) (gapPlan61.s*(gapPlan61_hi.gap-1)) 1 (gapPlan61.price 1) 10689114503725906 gapPlan61_wit1=true := by decide +kernel
def gapPlan61_wit2 : B6407IntFarkas.CapWitness := ⟨true,44,1381079450,160,2490,430642,446046138,3300775778,0,0⟩
theorem gapPlan61_allow2 : Binary6407NativeCaps.allowance (gapPlan61.m-gapPlan61.tilt) gapPlan61.degree (gapPlan61.weight+gapPlan61.s*(gapPlan61.upper-1048574)) (gapPlan61.s*(gapPlan61_hi.gap-1)) 2 (gapPlan61.price 2) 21378229007451812 gapPlan61_wit2=true := by decide +kernel
def gapPlan62 : Plan := ⟨5493754,5496825,31000,1143,279,213,3393118511,17819750⟩
theorem gapPlan62_q1 : Ticket gapPlan62 1 799996000000000000 ⟨475257331303188,1800181647414,600060549138,0⟩ ⟨475411998479988,1699007557734,566335852578,0⟩ := by decide +kernel
theorem gapPlan62_q2 : Ticket gapPlan62 2 1599992000000000000 ⟨950514635934468,3600363194046,1200121064682,0⟩ ⟨950823970288068,3398015014686,1132671671562,0⟩ := by decide +kernel
theorem gapPlan62_deg : gapPlan62.degree ≤ 6118 := by decide +kernel
def gapPlan62_hi : Plan := ⟨5493754,5496825,36000,800,180,140,2375332999,6142399⟩
theorem gapPlan62_hi_q1 : Ticket gapPlan62_hi 1 189047273434982195 ⟨77733346291224,214773763536,71591254512,0⟩ ⟨77782570117944,184737954816,61579318272,0⟩ := by decide +kernel
theorem gapPlan62_hi_q2 : Ticket gapPlan62_hi 2 378094546869964390 ⟨155466679925676,429547492314,143182497438,0⟩ ⟨155565127579116,369475874874,123158624958,0⟩ := by decide +kernel
theorem gapPlan62_hi_deg : gapPlan62_hi.degree ≤ 6118 := by decide +kernel
def gapPlan62_wit1 : B6407IntFarkas.CapWitness := ⟨true,60,1853672653,160,1841,431291,613421383,2434998525,0,0⟩
theorem gapPlan62_allow1 : Binary6407NativeCaps.allowance (gapPlan62.m-gapPlan62.tilt) gapPlan62.degree (gapPlan62.weight+gapPlan62.s*(gapPlan62.upper-1048574)) (gapPlan62.s*(gapPlan62_hi.gap-1)) 1 (gapPlan62.price 1) 10951726565017805 gapPlan62_wit1=true := by decide +kernel
def gapPlan62_wit2 : B6407IntFarkas.CapWitness := ⟨true,60,926836327,320,1861,431271,613449733,2434998525,0,0⟩
theorem gapPlan62_allow2 : Binary6407NativeCaps.allowance (gapPlan62.m-gapPlan62.tilt) gapPlan62.degree (gapPlan62.weight+gapPlan62.s*(gapPlan62.upper-1048574)) (gapPlan62.s*(gapPlan62_hi.gap-1)) 2 (gapPlan62.price 2) 21903453130035610 gapPlan62_wit2=true := by decide +kernel
def gapPlan63 : Plan := ⟨5496826,5499897,31000,1462,354,273,4339281121,13953729⟩
theorem gapPlan63_q1 : Ticket gapPlan63 1 799996000000000000 ⟨606999282035856,266076378054,88692126018,0⟩ ⟨607320951901776,55588186134,18529395378,0⟩ := by decide +kernel
theorem gapPlan63_q2 : Ticket gapPlan63 2 1599992000000000000 ⟨1213998520566456,532152737694,177384245898,0⟩ ⟨1214641860298296,111176353854,37058784618,0⟩ := by decide +kernel
theorem gapPlan63_deg : gapPlan63.degree ≤ 6118 := by decide +kernel
def gapPlan63_hi : Plan := ⟨5496826,5499897,36000,800,180,140,2374902919,6146102⟩
theorem gapPlan63_hi_q1 : Ticket gapPlan63_hi 1 189223599516553985 ⟨77780214317940,214902472410,71634157470,0⟩ ⟨77829438144660,184866663690,61622221230,0⟩ := by decide +kernel
theorem gapPlan63_hi_q2 : Ticket gapPlan63_hi 2 378447199033107970 ⟨155560415979108,429804910062,143268303354,0⟩ ⟨155658863632548,369733292622,123244430874,0⟩ := by decide +kernel
theorem gapPlan63_hi_deg : gapPlan63_hi.degree ≤ 6118 := by decide +kernel
def gapPlan63_wit1 : B6407IntFarkas.CapWitness := ⟨true,76,1183003444,320,1482,431650,770322511,1929024806,0,0⟩
theorem gapPlan63_allow1 : Binary6407NativeCaps.allowance (gapPlan63.m-gapPlan63.tilt) gapPlan63.degree (gapPlan63.weight+gapPlan63.s*(gapPlan63.upper-1048574)) (gapPlan63.s*(gapPlan63_hi.gap-1)) 1 (gapPlan63.price 1) 10775400483446015 gapPlan63_wit1=true := by decide +kernel
def gapPlan63_wit2 : B6407IntFarkas.CapWitness := ⟨true,76,591501722,640,1522,431610,770393707,1929024806,0,0⟩
theorem gapPlan63_allow2 : Binary6407NativeCaps.allowance (gapPlan63.m-gapPlan63.tilt) gapPlan63.degree (gapPlan63.weight+gapPlan63.s*(gapPlan63.upper-1048574)) (gapPlan63.s*(gapPlan63_hi.gap-1)) 2 (gapPlan63.price 2) 21550800966892030 gapPlan63_wit2=true := by decide +kernel
def gapPlan64 : Plan := ⟨5499898,5501945,31000,904,213,165,2682680005,5679991⟩
theorem gapPlan64_q1 : Ticket gapPlan64 1 199999000000000000 ⟨93430593608352,53888196258,17962732086,0⟩ ⟨93504660082752,6527260818,2175753606,0⟩ := by decide +kernel
theorem gapPlan64_q2 : Ticket gapPlan64 2 399998000000000000 ⟨186861170765124,107776383390,35925461130,0⟩ ⟨187009303713924,13054512510,4351504170,0⟩ := by decide +kernel
theorem gapPlan64_deg : gapPlan64.degree ≤ 6118 := by decide +kernel
def gapPlan65 : Plan := ⟨5501946,5503993,31000,1266,372,268,3757230259,15246307⟩
theorem gapPlan65_q1 : Ticket gapPlan65 1 799996000000000000 ⟨538685916223224,5713912830420,1904637610140,0⟩ ⟨538933260605304,5525955880740,1841985293580,0⟩ := by decide +kernel
theorem gapPlan65_q2 : Ticket gapPlan65 2 1599992000000000000 ⟨1077371797111284,11427825286566,3809275095522,0⟩ ⟨1077866485875444,11051911387206,3683970462402,0⟩ := by decide +kernel
theorem gapPlan65_deg : gapPlan65.degree ≤ 6118 := by decide +kernel
def gapPlan65_hi : Plan := ⟨5501946,5503993,36000,800,180,140,2374329479,6095074⟩
theorem gapPlan65_hi_q1 : Ticket gapPlan65_hi 1 187654411989004990 ⟨77134364556324,213128841186,71042947062,0⟩ ⟨77183588383044,183093032466,61031010822,0⟩ := by decide +kernel
theorem gapPlan65_hi_q2 : Ticket gapPlan65_hi 2 375308823978009980 ⟨154268716455876,426257647614,142085882538,0⟩ ⟨154367164109316,366186030174,122062010058,0⟩ := by decide +kernel
theorem gapPlan65_hi_deg : gapPlan65_hi.degree ≤ 6118 := by decide +kernel
def gapPlan65_wit1 : B6407IntFarkas.CapWitness := ⟨true,80,1082916864,320,1411,431721,807968252,1833764321,0,0⟩
theorem gapPlan65_allow1 : Binary6407NativeCaps.allowance (gapPlan65.m-gapPlan65.tilt) gapPlan65.degree (gapPlan65.weight+gapPlan65.s*(gapPlan65.upper-1048574)) (gapPlan65.s*(gapPlan65_hi.gap-1)) 1 (gapPlan65.price 1) 12344588010995010 gapPlan65_wit1=true := by decide +kernel
def gapPlan65_wit2 : B6407IntFarkas.CapWitness := ⟨true,80,1082916864,320,1411,431721,807968252,2165875038,0,0⟩
theorem gapPlan65_allow2 : Binary6407NativeCaps.allowance (gapPlan65.m-gapPlan65.tilt) gapPlan65.degree (gapPlan65.weight+gapPlan65.s*(gapPlan65.upper-1048574)) (gapPlan65.s*(gapPlan65_hi.gap-1)) 2 (gapPlan65.price 2) 24689176021990020 gapPlan65_wit2=true := by decide +kernel
def gapPlan66 : Plan := ⟨5503994,5506041,31000,1185,253,199,3515357735,17784545⟩
theorem gapPlan66_q1 : Ticket gapPlan66 1 799996000000000000 ⟨484436059981260,1432781156394,477593718798,0⟩ ⟨484589000044620,1344035468394,448011822798,0⟩ := by decide +kernel
theorem gapPlan66_q2 : Ticket gapPlan66 2 1599992000000000000 ⟨968872092721656,2865562232436,955187410812,0⟩ ⟨969177972848376,2688070856436,896023618812,0⟩ := by decide +kernel
theorem gapPlan66_deg : gapPlan66.degree ≤ 6118 := by decide +kernel
def gapPlan66_hi : Plan := ⟨5503994,5506041,36000,800,180,140,2374042759,6172548⟩
theorem gapPlan66_hi_q1 : Ticket gapPlan66_hi 1 190036851356494342 ⟨78114935310252,215821682478,71940560826,0⟩ ⟨78164159136972,185785873758,61928624586,0⟩ := by decide +kernel
theorem gapPlan66_hi_q2 : Ticket gapPlan66_hi 2 380073702712988684 ⟨156229857963732,431643330198,143881110066,0⟩ ⟨156328305617172,371571712758,123857237586,0⟩ := by decide +kernel
theorem gapPlan66_hi_deg : gapPlan66_hi.degree ≤ 6118 := by decide +kernel
def gapPlan66_wit1 : B6407IntFarkas.CapWitness := ⟨true,55,1857237812,160,2004,431128,559017793,2652409108,0,0⟩
theorem gapPlan66_allow1 : Binary6407NativeCaps.allowance (gapPlan66.m-gapPlan66.tilt) gapPlan66.degree (gapPlan66.weight+gapPlan66.s*(gapPlan66.upper-1048574)) (gapPlan66.s*(gapPlan66_hi.gap-1)) 1 (gapPlan66.price 1) 9962148643505658 gapPlan66_wit1=true := by decide +kernel
def gapPlan66_wit2 : B6407IntFarkas.CapWitness := ⟨true,55,928618906,320,2024,431108,559043629,2652409108,0,0⟩
theorem gapPlan66_allow2 : Binary6407NativeCaps.allowance (gapPlan66.m-gapPlan66.tilt) gapPlan66.degree (gapPlan66.weight+gapPlan66.s*(gapPlan66.upper-1048574)) (gapPlan66.s*(gapPlan66_hi.gap-1)) 2 (gapPlan66.price 2) 19924297287011316 gapPlan66_wit2=true := by decide +kernel
def gapPlan67 : Plan := ⟨5506042,5508089,31000,1523,331,260,4517597081,13771359⟩
theorem gapPlan67_q1 : Ticket gapPlan67 1 799996000000000000 ⟨623788921621296,1447774348014,482591449338,0⟩ ⟨624119168807376,1252834220574,417611406858,0⟩ := by decide +kernel
theorem gapPlan67_q2 : Ticket gapPlan67 2 1599992000000000000 ⟨1247577797941764,2895548591502,965182863834,0⟩ ⟨1248238292313924,2505668336622,835222778874,0⟩ := by decide +kernel
theorem gapPlan67_deg : gapPlan67.degree ≤ 6118 := by decide +kernel
def gapPlan67_hi : Plan := ⟨5506042,5508089,36000,800,180,140,2373756039,6172235⟩
theorem gapPlan67_hi_q1 : Ticket gapPlan67_hi 1 190027212874912884 ⟨78110973740616,215810803224,71936934408,0⟩ ⟨78160197567336,185774994504,61924998168,0⟩ := by decide +kernel
theorem gapPlan67_hi_q2 : Ticket gapPlan67_hi 2 380054425749825768 ⟨156221934824460,431621571690,143873857230,0⟩ ⟨156320382477900,371549954250,123849984750,0⟩ := by decide +kernel
theorem gapPlan67_hi_deg : gapPlan67_hi.degree ≤ 6118 := by decide +kernel
def gapPlan67_wit1 : B6407IntFarkas.CapWitness := ⟨true,71,1198732084,320,1582,431550,722217075,2062984862,0,0⟩
theorem gapPlan67_allow1 : Binary6407NativeCaps.allowance (gapPlan67.m-gapPlan67.tilt) gapPlan67.degree (gapPlan67.weight+gapPlan67.s*(gapPlan67.upper-1048574)) (gapPlan67.s*(gapPlan67_hi.gap-1)) 1 (gapPlan67.price 1) 9971787125087116 gapPlan67_wit1=true := by decide +kernel
def gapPlan67_wit2 : B6407IntFarkas.CapWitness := ⟨true,71,599366042,640,1622,431510,722283829,2062984862,0,0⟩
theorem gapPlan67_allow2 : Binary6407NativeCaps.allowance (gapPlan67.m-gapPlan67.tilt) gapPlan67.degree (gapPlan67.weight+gapPlan67.s*(gapPlan67.upper-1048574)) (gapPlan67.s*(gapPlan67_hi.gap-1)) 2 (gapPlan67.price 2) 19943574250174232 gapPlan67_wit2=true := by decide +kernel
def gapPlan68 : Plan := ⟨5508090,5510137,31000,1493,360,277,4428409667,13676777⟩
theorem gapPlan68_q1 : Ticket gapPlan68 1 799996000000000000 ⟨619436612535576,1131362818704,377120939568,0⟩ ⟨619777938871896,909643685184,303214561728,0⟩ := by decide +kernel
theorem gapPlan68_q2 : Ticket gapPlan68 2 1599992000000000000 ⟨1238873179775268,2262725555382,754241851794,0⟩ ⟨1239555832447908,1819287288342,606429096114,0⟩ := by decide +kernel
theorem gapPlan68_deg : gapPlan68.degree ≤ 6118 := by decide +kernel
def gapPlan68_hi : Plan := ⟨5508090,5510137,36000,800,180,140,2373469319,6147435⟩
theorem gapPlan68_hi_q1 : Ticket gapPlan68_hi 1 189264580085769177 ⟨77797085795016,214948804824,71649601608,0⟩ ⟨77846309621736,184912996104,61637665368,0⟩ := by decide +kernel
theorem gapPlan68_hi_q2 : Ticket gapPlan68_hi 2 378529160171538354 ⟨155594158933260,429897574890,143299191630,0⟩ ⟨155692606586700,369825957450,123275319150,0⟩ := by decide +kernel
theorem gapPlan68_hi_deg : gapPlan68_hi.degree ≤ 6118 := by decide +kernel
def gapPlan68_wit1 : B6407IntFarkas.CapWitness := ⟨true,77,1206910976,320,1463,431669,782880908,1904293718,0,0⟩
theorem gapPlan68_allow1 : Binary6407NativeCaps.allowance (gapPlan68.m-gapPlan68.tilt) gapPlan68.degree (gapPlan68.weight+gapPlan68.s*(gapPlan68.upper-1048574)) (gapPlan68.s*(gapPlan68_hi.gap-1)) 1 (gapPlan68.price 1) 10734419914230823 gapPlan68_wit1=true := by decide +kernel
def gapPlan68_wit2 : B6407IntFarkas.CapWitness := ⟨true,77,603455488,640,1503,431629,782953265,1904293718,0,0⟩
theorem gapPlan68_allow2 : Binary6407NativeCaps.allowance (gapPlan68.m-gapPlan68.tilt) gapPlan68.degree (gapPlan68.weight+gapPlan68.s*(gapPlan68.upper-1048574)) (gapPlan68.s*(gapPlan68_hi.gap-1)) 2 (gapPlan68.price 2) 21468839828461646 gapPlan68_wit2=true := by decide +kernel
def gapPlan69 : Plan := ⟨5510138,5512185,31000,1532,393,298,4543678227,39341142⟩
theorem gapPlan69_q1 : Ticket gapPlan69 1 2399988000000000000 ⟨1923192839383908,4130702352954,1376900784318,0⟩ ⟨1923582402704388,3863373676794,1287791225598,0⟩ := by decide +kernel
theorem gapPlan69_q2 : Ticket gapPlan69 2 4799976000000000000 ⟨3846385629880932,8261404601202,2753801533734,0⟩ ⟨3847164756521892,7726747248882,2575582416294,0⟩ := by decide +kernel
theorem gapPlan69_deg : gapPlan69.degree ≤ 6118 := by decide +kernel
def gapPlan69_hi : Plan := ⟨5510138,5512185,36000,800,180,140,2373182599,5405658⟩
theorem gapPlan69_hi_q1 : Ticket gapPlan69_hi 1 166453790949461674 ⟨68408583431172,189166119858,63055373286,0⟩ ⟨68457807257892,159130311138,53043437046,0⟩ := by decide +kernel
theorem gapPlan69_hi_q2 : Ticket gapPlan69_hi 2 332907581898923348 ⟨136817154205572,378332204958,126110734986,0⟩ ⟨136915601859012,318260587518,106086862506,0⟩ := by decide +kernel
theorem gapPlan69_hi_deg : gapPlan69_hi.degree ≤ 6118 := by decide +kernel
def gapPlan69_wit1 : B6407IntFarkas.CapWitness := ⟨true,84,1259549492,320,1346,431786,851907733,1747469530,0,0⟩
theorem gapPlan69_allow1 : Binary6407NativeCaps.allowance (gapPlan69.m-gapPlan69.tilt) gapPlan69.degree (gapPlan69.weight+gapPlan69.s*(gapPlan69.upper-1048574)) (gapPlan69.s*(gapPlan69_hi.gap-1)) 1 (gapPlan69.price 1) 33545209050538326 gapPlan69_wit1=true := by decide +kernel
def gapPlan69_wit2 : B6407IntFarkas.CapWitness := ⟨true,84,1259549492,320,1346,431786,851907733,2519147032,0,0⟩
theorem gapPlan69_allow2 : Binary6407NativeCaps.allowance (gapPlan69.m-gapPlan69.tilt) gapPlan69.degree (gapPlan69.weight+gapPlan69.s*(gapPlan69.upper-1048574)) (gapPlan69.s*(gapPlan69_hi.gap-1)) 2 (gapPlan69.price 2) 67090418101076652 gapPlan69_wit2=true := by decide +kernel
def gapPlan70_part0 : Plan := ⟨5512186,5513209,31000,900,202,158,2668887387,23133608⟩
theorem gapPlan70_part0_q1 : Ticket gapPlan70_part0 1 799996000000000000 ⟨370252513974672,299996416926,99998805642,0⟩ ⟨370322495313072,257200015086,85733338362,0⟩ := by decide +kernel
theorem gapPlan70_part0_q2 : Ticket gapPlan70_part0 2 1599992000000000000 ⟨740505011943792,599992820964,199997606988,0⟩ ⟨740644974620592,514400017284,171466672428,0⟩ := by decide +kernel
theorem gapPlan70_part0_deg : gapPlan70_part0.degree ≤ 6118 := by decide +kernel
def gapPlan70_part0_hi : Plan := ⟨5512186,5513209,36000,900,202,158,2669677387,5472582⟩
theorem gapPlan70_part0_hi_q1 : Ticket gapPlan70_part0_hi 1 189519284626333765 ⟨87578043958320,72381113838,24127037946,0⟩ ⟨87648025296720,29584711998,9861570666,0⟩ := by decide +kernel
theorem gapPlan70_part0_hi_q2 : Ticket gapPlan70_part0_hi 2 379038569252667530 ⟨175156071911088,144762214788,48254071596,0⟩ ⟨175296034587888,59169411108,19723137036,0⟩ := by decide +kernel
theorem gapPlan70_part0_hi_deg : gapPlan70_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan70_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,45,2856530740,80,2427,430705,452291398,3229019783,0,0⟩
theorem gapPlan70_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan70_part0.m-gapPlan70_part0.tilt) gapPlan70_part0.degree (gapPlan70_part0.weight+gapPlan70_part0.s*(gapPlan70_part0.upper-1048574)) (gapPlan70_part0.s*(gapPlan70_part0_hi.gap-1)) 1 (gapPlan70_part0.price 1) 10479715373666235 gapPlan70_part0_wit1=true := by decide +kernel
def gapPlan70_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,45,1428265370,160,2437,430695,452301850,3229019783,0,0⟩
theorem gapPlan70_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan70_part0.m-gapPlan70_part0.tilt) gapPlan70_part0.degree (gapPlan70_part0.weight+gapPlan70_part0.s*(gapPlan70_part0.upper-1048574)) (gapPlan70_part0.s*(gapPlan70_part0_hi.gap-1)) 2 (gapPlan70_part0.price 2) 20959430747332470 gapPlan70_part0_wit2=true := by decide +kernel
def gapPlan70_part1 : Plan := ⟨5513210,5514233,31000,900,202,158,2668725595,23133608⟩
theorem gapPlan70_part1_q1 : Ticket gapPlan70_part1 1 799996000000000000 ⟨370252513974672,299996416926,99998805642,0⟩ ⟨370322495313072,257200015086,85733338362,0⟩ := by decide +kernel
theorem gapPlan70_part1_q2 : Ticket gapPlan70_part1 2 1599992000000000000 ⟨740505011943792,599992820964,199997606988,0⟩ ⟨740644974620592,514400017284,171466672428,0⟩ := by decide +kernel
theorem gapPlan70_part1_deg : gapPlan70_part1.degree ≤ 6118 := by decide +kernel
def gapPlan70_part1_hi : Plan := ⟨5513210,5514233,36000,900,202,158,2669515595,5472582⟩
theorem gapPlan70_part1_hi_q1 : Ticket gapPlan70_part1_hi 1 189519284626333765 ⟨87578043958320,72381113838,24127037946,0⟩ ⟨87648025296720,29584711998,9861570666,0⟩ := by decide +kernel
theorem gapPlan70_part1_hi_q2 : Ticket gapPlan70_part1_hi 2 379038569252667530 ⟨175156071911088,144762214788,48254071596,0⟩ ⟨175296034587888,59169411108,19723137036,0⟩ := by decide +kernel
theorem gapPlan70_part1_hi_deg : gapPlan70_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan70_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,45,2856530740,80,2427,430705,452291398,3229019783,0,0⟩
theorem gapPlan70_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan70_part1.m-gapPlan70_part1.tilt) gapPlan70_part1.degree (gapPlan70_part1.weight+gapPlan70_part1.s*(gapPlan70_part1.upper-1048574)) (gapPlan70_part1.s*(gapPlan70_part1_hi.gap-1)) 1 (gapPlan70_part1.price 1) 10479715373666235 gapPlan70_part1_wit1=true := by decide +kernel
def gapPlan70_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,45,1428265370,160,2437,430695,452301850,3229019783,0,0⟩
theorem gapPlan70_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan70_part1.m-gapPlan70_part1.tilt) gapPlan70_part1.degree (gapPlan70_part1.weight+gapPlan70_part1.s*(gapPlan70_part1.upper-1048574)) (gapPlan70_part1.s*(gapPlan70_part1_hi.gap-1)) 2 (gapPlan70_part1.price 2) 20959430747332470 gapPlan70_part1_wit2=true := by decide +kernel
def gapPlan71 : Plan := ⟨5514234,5515769,31000,1569,340,266,4651970881,40159364⟩
theorem gapPlan71_q1 : Ticket gapPlan71 1 2399988000000000000 ⟨1928669036267316,8060140169964,2686713389988,0⟩ ⟨1929029207762676,7849185798204,2616395266068,0⟩ := by decide +kernel
theorem gapPlan71_q2 : Ticket gapPlan71 2 4799976000000000000 ⟨3857338024507476,16120280139444,5373426713148,0⟩ ⟨3858058367498196,15698371395924,5232790465308,0⟩ := by decide +kernel
theorem gapPlan71_deg : gapPlan71.degree ≤ 6118 := by decide +kernel
def gapPlan71_hi : Plan := ⟨5514234,5515769,36000,900,202,158,2669272907,4914236⟩
theorem gapPlan71_hi_q1 : Ticket gapPlan71_hi 1 170211857852440996 ⟨78641408021328,65185150590,21728383530,0⟩ ⟨78711389359728,22388748750,7462916250,0⟩ := by decide +kernel
theorem gapPlan71_hi_q2 : Ticket gapPlan71_hi 2 340423715704881992 ⟨157282800037104,130370288292,43456762764,0⟩ ⟨157422762713904,44777484612,14925828204,0⟩ := by decide +kernel
theorem gapPlan71_hi_deg : gapPlan71_hi.degree ≤ 6118 := by decide +kernel
def gapPlan71_wit1 : B6407IntFarkas.CapWitness := ⟨true,73,1234121524,320,1541,431591,741040395,2007228514,0,0⟩
theorem gapPlan71_allow1 : Binary6407NativeCaps.allowance (gapPlan71.m-gapPlan71.tilt) gapPlan71.degree (gapPlan71.weight+gapPlan71.s*(gapPlan71.upper-1048574)) (gapPlan71.s*(gapPlan71_hi.gap-1)) 1 (gapPlan71.price 1) 29787142147559004 gapPlan71_wit1=true := by decide +kernel
def gapPlan71_wit2 : B6407IntFarkas.CapWitness := ⟨true,73,1234121524,320,1541,431591,741040395,2468290126,0,0⟩
theorem gapPlan71_allow2 : Binary6407NativeCaps.allowance (gapPlan71.m-gapPlan71.tilt) gapPlan71.degree (gapPlan71.weight+gapPlan71.s*(gapPlan71.upper-1048574)) (gapPlan71.s*(gapPlan71_hi.gap-1)) 2 (gapPlan71.price 2) 59574284295118008 gapPlan71_wit2=true := by decide +kernel
def gapPlan72 : Plan := ⟨5515770,5517305,31000,1560,358,274,4624950699,39806695⟩
theorem gapPlan72_q1 : Ticket gapPlan72 1 2399988000000000000 ⟨1931123565644640,16298551225314,5432850408438,0⟩ ⟨1931496219355200,16071101299314,5357033766438,0⟩ := by decide +kernel
theorem gapPlan72_q2 : Ticket gapPlan72 2 4799976000000000000 ⟨3862247082774936,32597102041416,10865700680472,0⟩ ⟨3862992390196056,32142202189416,10714067396472,0⟩ := by decide +kernel
theorem gapPlan72_deg : gapPlan72.degree ≤ 6118 := by decide +kernel
def gapPlan72_hi : Plan := ⟨5515770,5517305,36000,900,202,158,2669030219,4878436⟩
theorem gapPlan72_hi_q1 : Ticket gapPlan72_hi 1 168973924170793051 ⟨78068409259728,64723760190,21574586730,0⟩ ⟨78138390598128,21927358350,7309119450,0⟩ := by decide +kernel
theorem gapPlan72_hi_q2 : Ticket gapPlan72_hi 2 337947848341586102 ⟨156136802513904,129447507492,43149169164,0⟩ ⟨156276765190704,43854703812,14618234604,0⟩ := by decide +kernel
theorem gapPlan72_hi_deg : gapPlan72_hi.degree ≤ 6118 := by decide +kernel
def gapPlan72_wit1 : B6407IntFarkas.CapWitness := ⟨true,77,1244921856,320,1463,431669,778683505,1904293718,0,0⟩
theorem gapPlan72_allow1 : Binary6407NativeCaps.allowance (gapPlan72.m-gapPlan72.tilt) gapPlan72.degree (gapPlan72.weight+gapPlan72.s*(gapPlan72.upper-1048574)) (gapPlan72.s*(gapPlan72_hi.gap-1)) 1 (gapPlan72.price 1) 31025075829206949 gapPlan72_wit1=true := by decide +kernel
def gapPlan72_wit2 : B6407IntFarkas.CapWitness := ⟨true,77,1244921856,320,1463,431669,778683505,2489891202,0,0⟩
theorem gapPlan72_allow2 : Binary6407NativeCaps.allowance (gapPlan72.m-gapPlan72.tilt) gapPlan72.degree (gapPlan72.weight+gapPlan72.s*(gapPlan72.upper-1048574)) (gapPlan72.s*(gapPlan72_hi.gap-1)) 2 (gapPlan72.price 2) 62050151658413898 gapPlan72_wit2=true := by decide +kernel
def gapPlan73 : Plan := ⟨5517306,5518841,31000,1548,363,280,4589003991,106407943⟩
theorem gapPlan73_q1 : Ticket gapPlan73 1 6399968000000000000 ⟨5125514115276756,17156059412310,5718686470770,0⟩ ⟨5125885302587796,16921899909270,5640633303090,0⟩ := by decide +kernel
theorem gapPlan73_q2 : Ticket gapPlan73 2 12799936000000000000 ⟨10251028182384312,34312118663484,11437372887828,0⟩ ⟨10251770557006392,33843799657404,11281266552468,0⟩ := by decide +kernel
theorem gapPlan73_deg : gapPlan73.degree ≤ 6118 := by decide +kernel
def gapPlan73_hi : Plan := ⟨5517306,5518841,36000,900,202,158,2668787531,3346428⟩
theorem gapPlan73_hi_q1 : Ticket gapPlan73_hi 1 115997668863258630 ⟨53547775551312,44979241086,14993080362,0⟩ ⟨53617756889712,2182839246,727613082,0⟩ := by decide +kernel
theorem gapPlan73_hi_q2 : Ticket gapPlan73_hi 2 231995337726517260 ⟨107095535097072,89958469284,29986156428,0⟩ ⟨107235497773872,4365665604,1455221868,0⟩ := by decide +kernel
theorem gapPlan73_hi_deg : gapPlan73_hi.degree ≤ 6118 := by decide +kernel
def gapPlan73_wit1 : B6407IntFarkas.CapWitness := ⟨true,78,2484600832,160,1425,431707,789107733,2484624527,0,0⟩
theorem gapPlan73_allow1 : Binary6407NativeCaps.allowance (gapPlan73.m-gapPlan73.tilt) gapPlan73.degree (gapPlan73.weight+gapPlan73.s*(gapPlan73.upper-1048574)) (gapPlan73.s*(gapPlan73_hi.gap-1)) 1 (gapPlan73.price 1) 84001331136741370 gapPlan73_wit1=true := by decide +kernel
def gapPlan73_wit2 : B6407IntFarkas.CapWitness := ⟨true,78,1242300416,320,1445,431687,789144195,2484648222,0,0⟩
theorem gapPlan73_allow2 : Binary6407NativeCaps.allowance (gapPlan73.m-gapPlan73.tilt) gapPlan73.degree (gapPlan73.weight+gapPlan73.s*(gapPlan73.upper-1048574)) (gapPlan73.s*(gapPlan73_hi.gap-1)) 2 (gapPlan73.price 2) 168002662273482740 gapPlan73_wit2=true := by decide +kernel
def gapPlan74 : Plan := ⟨5518842,5519865,31000,1310,294,230,3883183239,15886914⟩
theorem gapPlan74_q1 : Ticket gapPlan74 1 799996000000000000 ⟨538820116204800,632517406830,210839135610,0⟩ ⟨539036297576640,500656083390,166885361130,0⟩ := by decide +kernel
theorem gapPlan74_q2 : Ticket gapPlan74 2 1599992000000000000 ⟨1077640198490976,1265034774204,421678258068,0⟩ ⟨1078072561234656,1001312127324,333770709108,0⟩ := by decide +kernel
theorem gapPlan74_deg : gapPlan74.degree ≤ 6118 := by decide +kernel
def gapPlan74_hi : Plan := ⟨5518842,5519865,36000,900,202,158,2668625739,5478760⟩
theorem gapPlan74_hi_q1 : Ticket gapPlan74_hi 1 189732900417641524 ⟨87676926258576,72460735902,24153578634,0⟩ ⟨87746907596976,29664334062,9888111354,0⟩ := by decide +kernel
theorem gapPlan74_hi_q2 : Ticket gapPlan74_hi 2 379465800835283048 ⟨175353836511600,144921458916,48307152972,0⟩ ⟨175493799188400,59328655236,19776218412,0⟩ := by decide +kernel
theorem gapPlan74_hi_deg : gapPlan74_hi.degree ≤ 6118 := by decide +kernel
def gapPlan74_wit1 : B6407IntFarkas.CapWitness := ⟨true,64,2079011636,160,1729,431403,644782368,2285152462,0,0⟩
theorem gapPlan74_allow1 : Binary6407NativeCaps.allowance (gapPlan74.m-gapPlan74.tilt) gapPlan74.degree (gapPlan74.weight+gapPlan74.s*(gapPlan74.upper-1048574)) (gapPlan74.s*(gapPlan74_hi.gap-1)) 1 (gapPlan74.price 1) 10266099582358476 gapPlan74_wit1=true := by decide +kernel
def gapPlan74_wit2 : B6407IntFarkas.CapWitness := ⟨true,64,1039505818,320,1749,431383,644792405,2285152462,0,0⟩
theorem gapPlan74_allow2 : Binary6407NativeCaps.allowance (gapPlan74.m-gapPlan74.tilt) gapPlan74.degree (gapPlan74.weight+gapPlan74.s*(gapPlan74.upper-1048574)) (gapPlan74.s*(gapPlan74_hi.gap-1)) 2 (gapPlan74.price 2) 20532199164716952 gapPlan74_wit2=true := by decide +kernel
def gapPlan75 : Plan := ⟨5519866,5520889,31000,1352,304,238,4007441555,46173993⟩
theorem gapPlan75_q1 : Ticket gapPlan75 1 2399988000000000000 ⟨1669372299614160,1213935699060,404645233020,0⟩ ⟨1669610379220080,1068315752340,356105250780,0⟩ := by decide +kernel
theorem gapPlan75_q2 : Ticket gapPlan75 2 4799976000000000000 ⟨3338744563073364,2427871371966,809290457322,0⟩ ⟨3339220722285204,2136631478526,712210492842,0⟩ := by decide +kernel
theorem gapPlan75_deg : gapPlan75.degree ≤ 6118 := by decide +kernel
def gapPlan75_hi : Plan := ⟨5519866,5520889,36000,900,202,158,2668463947,4886063⟩
theorem gapPlan75_hi_q1 : Ticket gapPlan75_hi 1 169237676038295629 ⟨78190483604832,64822056966,21607352322,0⟩ ⟨78260464943232,22025655126,7341885042,0⟩ := by decide +kernel
theorem gapPlan75_hi_q2 : Ticket gapPlan75_hi 2 338475352076591258 ⟨156380951204112,129644101044,43214700348,0⟩ ⟨156520913880912,44051297364,14683765788,0⟩ := by decide +kernel
theorem gapPlan75_hi_deg : gapPlan75_hi.degree ≤ 6118 := by decide +kernel
def gapPlan75_wit1 : B6407IntFarkas.CapWitness := ⟨true,66,2146749645,160,1678,431454,665684119,2216938956,0,0⟩
theorem gapPlan75_allow1 : Binary6407NativeCaps.allowance (gapPlan75.m-gapPlan75.tilt) gapPlan75.degree (gapPlan75.weight+gapPlan75.s*(gapPlan75.upper-1048574)) (gapPlan75.s*(gapPlan75_hi.gap-1)) 1 (gapPlan75.price 1) 30761323961704371 gapPlan75_wit1=true := by decide +kernel
def gapPlan75_wit2 : B6407IntFarkas.CapWitness := ⟨true,66,1073374823,320,1698,431434,665714881,2216938956,0,0⟩
theorem gapPlan75_allow2 : Binary6407NativeCaps.allowance (gapPlan75.m-gapPlan75.tilt) gapPlan75.degree (gapPlan75.weight+gapPlan75.s*(gapPlan75.upper-1048574)) (gapPlan75.s*(gapPlan75_hi.gap-1)) 2 (gapPlan75.price 2) 61522647923408742 gapPlan75_wit2=true := by decide +kernel
def gapPlan76 : Plan := ⟨5520890,5521913,31000,1422,333,255,4214684117,43438769⟩
theorem gapPlan76_q1 : Ticket gapPlan76 1 2399988000000000000 ⟨1764582342676656,11366024084946,3788674694982,0⟩ ⟨1764869636786736,11186408945106,3728802981702,0⟩ := by decide +kernel
theorem gapPlan76_q2 : Ticket gapPlan76 2 4799976000000000000 ⟨3529164644729748,22732047908406,7577349302802,0⟩ ⟨3529739232949908,22372817628726,7457605876242,0⟩ := by decide +kernel
theorem gapPlan76_deg : gapPlan76.degree ≤ 6118 := by decide +kernel
def gapPlan76_hi : Plan := ⟨5520890,5521913,36000,900,202,158,2668302155,4862422⟩
theorem gapPlan76_hi_q1 : Ticket gapPlan76_hi 1 168420166996031259 ⟨77812096350000,64517371758,21505790586,0⟩ ⟨77882077688400,21720969918,7240323306,0⟩ := by decide +kernel
theorem gapPlan76_hi_q2 : Ticket gapPlan76_hi 2 336840333992062518 ⟨155624176694448,129034730628,43011576876,0⟩ ⟨155764139371248,43441926948,14480642316,0⟩ := by decide +kernel
theorem gapPlan76_hi_deg : gapPlan76_hi.degree ≤ 6118 := by decide +kernel
def gapPlan76_wit1 : B6407IntFarkas.CapWitness := ⟨true,72,2281701376,160,1541,431591,726346828,2281723136,0,0⟩
theorem gapPlan76_allow1 : Binary6407NativeCaps.allowance (gapPlan76.m-gapPlan76.tilt) gapPlan76.degree (gapPlan76.weight+gapPlan76.s*(gapPlan76.upper-1048574)) (gapPlan76.s*(gapPlan76_hi.gap-1)) 1 (gapPlan76.price 1) 31578833003968741 gapPlan76_wit1=true := by decide +kernel
def gapPlan76_wit2 : B6407IntFarkas.CapWitness := ⟨true,72,1140850688,320,1561,431571,726380391,2281744896,0,0⟩
theorem gapPlan76_allow2 : Binary6407NativeCaps.allowance (gapPlan76.m-gapPlan76.tilt) gapPlan76.degree (gapPlan76.weight+gapPlan76.s*(gapPlan76.upper-1048574)) (gapPlan76.s*(gapPlan76_hi.gap-1)) 2 (gapPlan76.price 2) 63157666007937482 gapPlan76_wit2=true := by decide +kernel
def gapPlan77 : Plan := ⟨5521914,5522937,31000,1547,359,265,4584867327,40022506⟩
theorem gapPlan77_q1 : Ticket gapPlan77 1 2399988000000000000 ⟨1917552984775668,42476226413238,14158742137746,0⟩ ⟨1917920024531988,42258042328518,14086014109506,0⟩ := by decide +kernel
theorem gapPlan77_q2 : Ticket gapPlan77 2 4799976000000000000 ⟨3835105921637700,84952451765358,28317483921786,0⟩ ⟨3835840001150340,84516083595918,28172027865306,0⟩ := by decide +kernel
theorem gapPlan77_deg : gapPlan77.degree ≤ 6118 := by decide +kernel
def gapPlan77_hi : Plan := ⟨5521914,5522937,36000,900,202,158,2668140363,4871148⟩
theorem gapPlan77_hi_q1 : Ticket gapPlan77_hi 1 168721892612288272 ⟨77951760796752,64629832446,21543277482,0⟩ ⟨78021742135152,21833430606,7277810202,0⟩ := by decide +kernel
theorem gapPlan77_hi_q2 : Ticket gapPlan77_hi 2 337443785224576544 ⟨155903505587952,129259652004,43086550668,0⟩ ⟨156043468264752,43666848324,14555616108,0⟩ := by decide +kernel
theorem gapPlan77_hi_deg : gapPlan77_hi.degree ≤ 6118 := by decide +kernel
def gapPlan77_wit1 : B6407IntFarkas.CapWitness := ⟨true,77,1238210970,320,1463,431669,780782206,1904293718,0,0⟩
theorem gapPlan77_allow1 : Binary6407NativeCaps.allowance (gapPlan77.m-gapPlan77.tilt) gapPlan77.degree (gapPlan77.weight+gapPlan77.s*(gapPlan77.upper-1048574)) (gapPlan77.s*(gapPlan77_hi.gap-1)) 1 (gapPlan77.price 1) 31277107387711728 gapPlan77_wit1=true := by decide +kernel
def gapPlan77_wit2 : B6407IntFarkas.CapWitness := ⟨true,77,1238210970,320,1463,431669,780782206,2476469174,0,0⟩
theorem gapPlan77_allow2 : Binary6407NativeCaps.allowance (gapPlan77.m-gapPlan77.tilt) gapPlan77.degree (gapPlan77.weight+gapPlan77.s*(gapPlan77.upper-1048574)) (gapPlan77.s*(gapPlan77_hi.gap-1)) 2 (gapPlan77.price 2) 62554214775423456 gapPlan77_wit2=true := by decide +kernel
def gapPlan78 : Plan := ⟨5522938,5523961,31000,1587,346,271,4703136931,105712409⟩
theorem gapPlan78_q1 : Ticket gapPlan78 1 6399968000000000000 ⟨5205939354160224,16906419960246,5635473320082,0⟩ ⟨5206314121125024,16685145925686,5561715308562,0⟩ := by decide +kernel
theorem gapPlan78_q2 : Ticket gapPlan78 2 12799936000000000000 ⟨10411878659073504,33812839760652,11270946586884,0⟩ ⟨10412628193003104,33370291691532,11123430563844,0⟩ := by decide +kernel
theorem gapPlan78_deg : gapPlan78.degree ≤ 6118 := by decide +kernel
def gapPlan78_hi : Plan := ⟨5522938,5523961,36000,900,202,158,2667978571,3470986⟩
theorem gapPlan78_hi_q1 : Ticket gapPlan78_hi 1 120304820605801190 ⟨55541395097328,46584544590,15528181530,0⟩ ⟨55611376435728,3788142750,1262714250,0⟩ := by decide +kernel
theorem gapPlan78_hi_q2 : Ticket gapPlan78_hi 2 240609641211602380 ⟨111082774189104,93169076292,31056358764,0⟩ ⟨111222736865904,7576272612,2525424204,0⟩ := by decide +kernel
theorem gapPlan78_hi_deg : gapPlan78_hi.degree ≤ 6118 := by decide +kernel
def gapPlan78_wit1 : B6407IntFarkas.CapWitness := ⟨true,74,2500644045,160,1501,431631,753565235,2500667893,0,0⟩
theorem gapPlan78_allow1 : Binary6407NativeCaps.allowance (gapPlan78.m-gapPlan78.tilt) gapPlan78.degree (gapPlan78.weight+gapPlan78.s*(gapPlan78.upper-1048574)) (gapPlan78.s*(gapPlan78_hi.gap-1)) 1 (gapPlan78.price 1) 79694179394198810 gapPlan78_wit1=true := by decide +kernel
def gapPlan78_wit2 : B6407IntFarkas.CapWitness := ⟨true,74,1250322023,320,1521,431611,753600057,2500691742,0,0⟩
theorem gapPlan78_allow2 : Binary6407NativeCaps.allowance (gapPlan78.m-gapPlan78.tilt) gapPlan78.degree (gapPlan78.weight+gapPlan78.s*(gapPlan78.upper-1048574)) (gapPlan78.s*(gapPlan78_hi.gap-1)) 2 (gapPlan78.price 2) 159388358788397620 gapPlan78_wit2=true := by decide +kernel
def gapPlan79 : Plan := ⟨5523962,5524985,31000,1606,367,30,4759234183,103234896⟩
theorem gapPlan79_q1 : Ticket gapPlan79 1 6399968000000000000 ⟨5299516258720860,1780379992691280,593459997563760,0⟩ ⟨5299921364292540,1780355494794960,593451831598320,0⟩ := by decide +kernel
theorem gapPlan79_q2 : Ticket gapPlan79 2 12799936000000000000 ⟨10599032466106416,3560759968136382,1186919989378794,0⟩ ⟨10599842677249776,3560710972343742,1186903657447914,0⟩ := by decide +kernel
theorem gapPlan79_deg : gapPlan79.degree ≤ 6118 := by decide +kernel
def gapPlan79_hi : Plan := ⟨5523962,5524985,36000,1000,210,0,2963413999,3104662⟩
theorem gapPlan79_hi_q1 : Ticket gapPlan79_hi 1 117637350485126794 ⟨59838702929040,22158060261930,7386020087310,0⟩ ⟨59929179246960,22157774684010,7385924894670,0⟩ := by decide +kernel
theorem gapPlan79_hi_q2 : Ticket gapPlan79_hi 2 235274700970253588 ⟨119677386578448,44316113384412,14772037794804,0⟩ ⟨119858339214288,44315542228572,14771847409524,0⟩ := by decide +kernel
theorem gapPlan79_hi_deg : gapPlan79_hi.degree ≤ 6118 := by decide +kernel
def gapPlan79_wit1 : B6407IntFarkas.CapWitness := ⟨true,79,1280416154,320,1428,431704,797507328,1856686375,0,0⟩
theorem gapPlan79_allow1 : Binary6407NativeCaps.allowance (gapPlan79.m-gapPlan79.tilt) gapPlan79.degree (gapPlan79.weight+gapPlan79.s*(gapPlan79.upper-1048574)) (gapPlan79.s*(gapPlan79_hi.gap-1)) 1 (gapPlan79.price 1) 82361649514873206 gapPlan79_wit1=true := by decide +kernel
def gapPlan79_wit2 : B6407IntFarkas.CapWitness := ⟨true,79,1280416154,320,1428,431704,797507328,2560881152,0,0⟩
theorem gapPlan79_allow2 : Binary6407NativeCaps.allowance (gapPlan79.m-gapPlan79.tilt) gapPlan79.degree (gapPlan79.weight+gapPlan79.s*(gapPlan79.upper-1048574)) (gapPlan79.s*(gapPlan79_hi.gap-1)) 2 (gapPlan79.price 2) 164723299029746412 gapPlan79_wit2=true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
