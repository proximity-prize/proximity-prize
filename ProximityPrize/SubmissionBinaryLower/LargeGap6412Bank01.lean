import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
def gapPlan20 : Plan := ⟨5408911,5411546,20972,1288,429,305,3848329136,108312702⟩
theorem gapPlan20_q1 : Ticket gapPlan20 1 5999880000000000000 ⟨4188594560538084,3136143394692,1045381131564,0⟩ ⟨4188884579982084,2884571994132,961523998044,0⟩ := by decide +kernel
theorem gapPlan20_q2 : Ticket gapPlan20 2 11999760000000000000 ⟨8377189082404380,6272286760530,2090762253510,0⟩ ⟨8377769121292380,5769143959410,1923047986470,0⟩ := by decide +kernel
theorem gapPlan20_deg : gapPlan20.degree ≤ 6118 := by decide +kernel
def gapPlan20_hi : Plan := ⟨5408911,5411546,36000,720,245,173,2154097856,12796258⟩
theorem gapPlan20_hi_q1 : Ticket gapPlan20_hi 1 399527621173861296 ⟨156079835917332,63476235540,21158745180,0⟩ ⟨156131282912052,17874378180,5958126060,0⟩ := by decide +kernel
theorem gapPlan20_hi_q2 : Ticket gapPlan20_hi 2 799055242347722592 ⟨312159659636652,126952466274,42317488758,0⟩ ⟨312262553626092,35748751554,11916250518,0⟩ := by decide +kernel
theorem gapPlan20_hi_deg : gapPlan20_hi.degree ≤ 6118 := by decide +kernel
def gapPlan20_wit1 : B6407IntFarkas.CapWitness := ⟨true,91,2287992832,160,1227,431905,927185571,2288014652,0,0⟩
theorem gapPlan20_allow1 : Binary6407NativeCaps.allowance (gapPlan20.m-gapPlan20.tilt) gapPlan20.degree (gapPlan20.weight+gapPlan20.s*(gapPlan20.upper-1048574)) (gapPlan20.s*(gapPlan20_hi.gap-1)) 1 (gapPlan20.price 1) 100462378826138704 gapPlan20_wit1=true := by decide +kernel
def gapPlan20_wit2 : B6407IntFarkas.CapWitness := ⟨true,91,1143996416,320,1247,431885,927228411,2288036472,0,0⟩
theorem gapPlan20_allow2 : Binary6407NativeCaps.allowance (gapPlan20.m-gapPlan20.tilt) gapPlan20.degree (gapPlan20.weight+gapPlan20.s*(gapPlan20.upper-1048574)) (gapPlan20.s*(gapPlan20_hi.gap-1)) 2 (gapPlan20.price 2) 200924757652277408 gapPlan20_wit2=true := by decide +kernel
def gapPlan21 : Plan := ⟨5411547,5413852,20972,1054,378,263,3149952700,129097790⟩
theorem gapPlan21_q1 : Ticket gapPlan21 1 5999880000000000000 ⟨3459414260740392,1807692065640,602564021880,0⟩ ⟨3459583292793192,1651247767080,550415922360,0⟩ := by decide +kernel
theorem gapPlan21_q2 : Ticket gapPlan21 2 11999760000000000000 ⟨6918828494683704,3615384117330,1205128039110,0⟩ ⟨6919166558789304,3302495520210,1100831840070,0⟩ := by decide +kernel
theorem gapPlan21_deg : gapPlan21.degree ≤ 6118 := by decide +kernel
def gapPlan21_hi : Plan := ⟨5411547,5413852,36000,720,245,173,2153698918,12620325⟩
theorem gapPlan21_hi_q1 : Ticket gapPlan21_hi 1 394038804226152730 ⟨153933803072136,62630701542,20876900514,0⟩ ⟨153985250066856,17028844182,5676281394,0⟩ := by decide +kernel
theorem gapPlan21_hi_q2 : Ticket gapPlan21_hi 2 788077608452305460 ⟨307867593946260,125261398278,41753799426,0⟩ ⟨307970487935700,34057683558,11352561186,0⟩ := by decide +kernel
theorem gapPlan21_hi_deg : gapPlan21_hi.degree ≤ 6118 := by decide +kernel
def gapPlan21_wit1 : B6407IntFarkas.CapWitness := ⟨true,81,1919942656,160,1374,431758,820488807,1919960966,0,0⟩
theorem gapPlan21_allow1 : Binary6407NativeCaps.allowance (gapPlan21.m-gapPlan21.tilt) gapPlan21.degree (gapPlan21.weight+gapPlan21.s*(gapPlan21.upper-1048574)) (gapPlan21.s*(gapPlan21_hi.gap-1)) 1 (gapPlan21.price 1) 105951195773847270 gapPlan21_wit1=true := by decide +kernel
def gapPlan21_wit2 : B6407IntFarkas.CapWitness := ⟨true,81,1919942656,160,1374,431758,820488807,3839921932,0,0⟩
theorem gapPlan21_allow2 : Binary6407NativeCaps.allowance (gapPlan21.m-gapPlan21.tilt) gapPlan21.degree (gapPlan21.weight+gapPlan21.s*(gapPlan21.upper-1048574)) (gapPlan21.s*(gapPlan21_hi.gap-1)) 2 (gapPlan21.price 2) 211902391547694540 gapPlan21_wit2=true := by decide +kernel
def gapPlan22 : Plan := ⟨5413853,5415870,20972,1323,530,355,3955669656,32923810⟩
theorem gapPlan22_q1 : Ticket gapPlan22 1 1999960000000000000 ⟨1466231067457488,3754222322670,1251407440890,0⟩ ⟨1466597877147408,3383125943310,1127708647770,0⟩ := by decide +kernel
theorem gapPlan22_q2 : Ticket gapPlan22 2 3999920000000000000 ⟨2932462090378992,7508444531796,2502814843932,0⟩ ⟨2933195709758832,6766251773076,2255417257692,0⟩ := by decide +kernel
theorem gapPlan22_deg : gapPlan22.degree ≤ 6118 := by decide +kernel
def gapPlan22_hi : Plan := ⟨5413853,5415870,36000,720,245,173,2153349804,14808814⟩
theorem gapPlan22_hi_q1 : Ticket gapPlan22_hi 1 462466479527280403 ⟨180629018156004,73148579676,24382859892,0⟩ ⟨180680465150724,27546722316,9182240772,0⟩ := by decide +kernel
theorem gapPlan22_hi_q2 : Ticket gapPlan22_hi 2 924932959054560806 ⟨361258024113996,146297154546,48765718182,0⟩ ⟨361360918103436,55093439826,18364479942,0⟩ := by decide +kernel
theorem gapPlan22_hi_deg : gapPlan22_hi.degree ≤ 6118 := by decide +kernel
def gapPlan22_wit1 : B6407IntFarkas.CapWitness := ⟨true,112,1254044468,320,1022,432110,1138499244,1314468231,0,0⟩
theorem gapPlan22_allow1 : Binary6407NativeCaps.allowance (gapPlan22.m-gapPlan22.tilt) gapPlan22.degree (gapPlan22.weight+gapPlan22.s*(gapPlan22.upper-1048574)) (gapPlan22.s*(gapPlan22_hi.gap-1)) 1 (gapPlan22.price 1) 37523520472719597 gapPlan22_wit1=true := by decide +kernel
def gapPlan22_wit2 : B6407IntFarkas.CapWitness := ⟨true,112,627022234,640,1062,432070,1138604449,1314468231,0,0⟩
theorem gapPlan22_allow2 : Binary6407NativeCaps.allowance (gapPlan22.m-gapPlan22.tilt) gapPlan22.degree (gapPlan22.weight+gapPlan22.s*(gapPlan22.upper-1048574)) (gapPlan22.s*(gapPlan22_hi.gap-1)) 2 (gapPlan22.price 2) 75047040945439194 gapPlan22_wit2=true := by decide +kernel
def gapPlan23 : Plan := ⟨5415871,5417636,20972,1170,407,286,3494945245,39160596⟩
theorem gapPlan23_q1 : Ticket gapPlan23 1 1999960000000000000 ⟨1274809806915948,247079171538,82359723846,0⟩ ⟨1275035255406348,43738179138,14579393046,0⟩ := by decide +kernel
theorem gapPlan23_q2 : Ticket gapPlan23 2 3999920000000000000 ⟨2549619581277504,494158336992,164719445664,0⟩ ⟨2550070478258304,87476352192,29158784064,0⟩ := by decide +kernel
theorem gapPlan23_deg : gapPlan23.degree ≤ 6118 := by decide +kernel
def gapPlan23_hi : Plan := ⟨5415871,5417636,36000,720,245,173,2153044286,14904534⟩
theorem gapPlan23_hi_q1 : Ticket gapPlan23_hi 1 465453747128281552 ⟨181796611864644,73608609996,24536203332,0⟩ ⟨181848058859364,28006752636,9335584212,0⟩ := by decide +kernel
theorem gapPlan23_hi_q2 : Ticket gapPlan23_hi 2 930907494256563104 ⟨363593211531276,147217215186,49072405062,0⟩ ⟨363696105520716,56013500466,18671166822,0⟩ := by decide +kernel
theorem gapPlan23_hi_deg : gapPlan23_hi.degree ≤ 6118 := by decide +kernel
def gapPlan23_wit1 : B6407IntFarkas.CapWitness := ⟨true,87,1054605312,320,1302,431830,881192015,1687896705,0,0⟩
theorem gapPlan23_allow1 : Binary6407NativeCaps.allowance (gapPlan23.m-gapPlan23.tilt) gapPlan23.degree (gapPlan23.weight+gapPlan23.s*(gapPlan23.upper-1048574)) (gapPlan23.s*(gapPlan23_hi.gap-1)) 1 (gapPlan23.price 1) 34536252871718448 gapPlan23_wit1=true := by decide +kernel
def gapPlan23_wit2 : B6407IntFarkas.CapWitness := ⟨true,87,1054605312,320,1302,431830,881192015,2109250854,0,0⟩
theorem gapPlan23_allow2 : Binary6407NativeCaps.allowance (gapPlan23.m-gapPlan23.tilt) gapPlan23.degree (gapPlan23.weight+gapPlan23.s*(gapPlan23.upper-1048574)) (gapPlan23.s*(gapPlan23_hi.gap-1)) 2 (gapPlan23.price 2) 69072505743436896 gapPlan23_wit2=true := by decide +kernel
def gapPlan24 : Plan := ⟨5417637,5419181,20972,1326,450,318,3959851511,156815686⟩
theorem gapPlan24_q1 : Ticket gapPlan24 1 9000000000000000000 ⟨6482940884130744,7322979992814,2440993330938,0⟩ ⟨6483262429962744,7039763651934,2346587883978,0⟩ := by decide +kernel
theorem gapPlan24_q2 : Ticket gapPlan24 2 18000000000000000000 ⟨12965881726919976,14645959939008,4881986646336,0⟩ ⟨12966524818583976,14079527257248,4693175752416,0⟩ := by decide +kernel
theorem gapPlan24_deg : gapPlan24.degree ≤ 6118 := by decide +kernel
def gapPlan24_hi : Plan := ⟨5417637,5419181,36000,720,245,173,2152777001,11130331⟩
theorem gapPlan24_hi_q1 : Ticket gapPlan24_hi 1 347666603781712672 ⟨135758838380208,55469790378,18489930126,0⟩ ⟨135810285374928,9867933018,3289311006,0⟩ := by decide +kernel
theorem gapPlan24_hi_q2 : Ticket gapPlan24_hi 2 695333207563425344 ⟨271517664562404,110939575950,36979858650,0⟩ ⟨271620558551844,19735861230,6578620410,0⟩ := by decide +kernel
theorem gapPlan24_hi_deg : gapPlan24_hi.degree ≤ 6118 := by decide +kernel
def gapPlan24_wit1 : B6407IntFarkas.CapWitness := ⟨true,96,2370620621,160,1164,431968,971092883,2370643229,0,0⟩
theorem gapPlan24_allow1 : Binary6407NativeCaps.allowance (gapPlan24.m-gapPlan24.tilt) gapPlan24.degree (gapPlan24.weight+gapPlan24.s*(gapPlan24.upper-1048574)) (gapPlan24.s*(gapPlan24_hi.gap-1)) 1 (gapPlan24.price 1) 152323396218287328 gapPlan24_wit1=true := by decide +kernel
def gapPlan24_wit2 : B6407IntFarkas.CapWitness := ⟨true,96,2370620621,160,1164,431968,971092883,4741286458,0,0⟩
theorem gapPlan24_allow2 : Binary6407NativeCaps.allowance (gapPlan24.m-gapPlan24.tilt) gapPlan24.degree (gapPlan24.weight+gapPlan24.s*(gapPlan24.upper-1048574)) (gapPlan24.s*(gapPlan24_hi.gap-1)) 2 (gapPlan24.price 2) 304646792436574656 gapPlan24_wit2=true := by decide +kernel
def gapPlan25 : Plan := ⟨5419182,5420533,20972,1186,408,287,3541625461,38774767⟩
theorem gapPlan25_q1 : Ticket gapPlan25 1 1999960000000000000 ⟨1290335708573736,1766370004164,588790001388,0⟩ ⟨1290568350223656,1559072315844,519690771948,0⟩ := by decide +kernel
theorem gapPlan25_q2 : Ticket gapPlan25 2 3999920000000000000 ⟨2580671383868700,3532739963004,1177579987668,0⟩ ⟨2581136667168540,3118144586364,1039381528788,0⟩ := by decide +kernel
theorem gapPlan25_deg : gapPlan25.degree ≤ 6118 := by decide +kernel
def gapPlan25_hi : Plan := ⟨5419182,5420533,36000,720,245,173,2152543105,14912815⟩
theorem gapPlan25_hi_q1 : Ticket gapPlan25_hi 1 465712181687216133 ⟨181897623602016,73648408482,24549469494,0⟩ ⟨181949070596736,28046551122,9348850374,0⟩ := by decide +kernel
theorem gapPlan25_hi_q2 : Ticket gapPlan25_hi 2 931424363374432266 ⟨363795235006020,147296812158,49098937386,0⟩ ⟨363898128995460,56093097438,18697699146,0⟩ := by decide +kernel
theorem gapPlan25_hi_deg : gapPlan25_hi.degree ≤ 6118 := by decide +kernel
def gapPlan25_wit1 : B6407IntFarkas.CapWitness := ⟨true,87,1065038644,320,1302,431830,883289934,1687896705,0,0⟩
theorem gapPlan25_allow1 : Binary6407NativeCaps.allowance (gapPlan25.m-gapPlan25.tilt) gapPlan25.degree (gapPlan25.weight+gapPlan25.s*(gapPlan25.upper-1048574)) (gapPlan25.s*(gapPlan25_hi.gap-1)) 1 (gapPlan25.price 1) 34277818312783867 gapPlan25_wit1=true := by decide +kernel
def gapPlan25_wit2 : B6407IntFarkas.CapWitness := ⟨true,87,1065038644,320,1302,431830,883289934,2130117916,0,0⟩
theorem gapPlan25_allow2 : Binary6407NativeCaps.allowance (gapPlan25.m-gapPlan25.tilt) gapPlan25.degree (gapPlan25.weight+gapPlan25.s*(gapPlan25.upper-1048574)) (gapPlan25.s*(gapPlan25_hi.gap-1)) 2 (gapPlan25.price 2) 68555636625567734 gapPlan25_wit2=true := by decide +kernel
def gapPlan26 : Plan := ⟨5420534,5421716,20972,1111,392,274,3317821527,41039399⟩
theorem gapPlan26_q1 : Ticket gapPlan26 1 1999960000000000000 ⟨1212594821328672,880865265096,293621755032,0⟩ ⟨1212790136180352,702711795096,234237265032,0⟩ := by decide +kernel
theorem gapPlan26_q2 : Ticket gapPlan26 2 3999920000000000000 ⟨2425189613109420,1761730508916,587243502972,0⟩ ⟨2425580242812780,1405423568916,468474522972,0⟩ := by decide +kernel
theorem gapPlan26_deg : gapPlan26.degree ≤ 6118 := by decide +kernel
def gapPlan26_hi : Plan := ⟨5420534,5421716,36000,720,245,173,2152338446,14892811⟩
theorem gapPlan26_hi_q1 : Ticket gapPlan26_hi 1 465087892067399565 ⟨181653614569968,73552269258,24517423086,0⟩ ⟨181705061564688,27950411898,9316803966,0⟩ := by decide +kernel
theorem gapPlan26_hi_q2 : Ticket gapPlan26_hi 2 930175784134799130 ⟨363307216941924,147104533710,49034844570,0⟩ ⟨363410110931364,55900818990,18633606330,0⟩ := by decide +kernel
theorem gapPlan26_hi_deg : gapPlan26_hi.degree ≤ 6118 := by decide +kernel
def gapPlan26_wit1 : B6407IntFarkas.CapWitness := ⟨true,84,2012741632,160,1326,431806,849770337,2012760827,0,0⟩
theorem gapPlan26_allow1 : Binary6407NativeCaps.allowance (gapPlan26.m-gapPlan26.tilt) gapPlan26.degree (gapPlan26.weight+gapPlan26.s*(gapPlan26.upper-1048574)) (gapPlan26.s*(gapPlan26_hi.gap-1)) 1 (gapPlan26.price 1) 34902107932600435 gapPlan26_wit1=true := by decide +kernel
def gapPlan26_wit2 : B6407IntFarkas.CapWitness := ⟨true,84,1006370816,320,1346,431786,849809600,2012780022,0,0⟩
theorem gapPlan26_allow2 : Binary6407NativeCaps.allowance (gapPlan26.m-gapPlan26.tilt) gapPlan26.degree (gapPlan26.weight+gapPlan26.s*(gapPlan26.upper-1048574)) (gapPlan26.s*(gapPlan26_hi.gap-1)) 2 (gapPlan26.price 2) 69804215865200870 gapPlan26_wit2=true := by decide +kernel
def gapPlan27 : Plan := ⟨5421717,5422751,20972,1174,383,274,3504233019,39867588⟩
theorem gapPlan27_q1 : Ticket gapPlan27 1 1999960000000000000 ⟨1268760452101692,597855182634,199285060878,0⟩ ⟨1268976163758492,413913776634,137971258878,0⟩ := by decide +kernel
theorem gapPlan27_q2 : Ticket gapPlan27 2 3999920000000000000 ⟨2537520872378064,1195710350472,398570116824,0⟩ ⟨2537952295691664,827827538472,275942512824,0⟩ := by decide +kernel
theorem gapPlan27_deg : gapPlan27.degree ≤ 6118 := by decide +kernel
def gapPlan27_hi : Plan := ⟨5421717,5422751,36000,720,245,173,2152159391,14948761⟩
theorem gapPlan27_hi_q1 : Ticket gapPlan27_hi 1 466833998240641953 ⟨182336093341368,73821164958,24607054986,0⟩ ⟨182387540336088,28219307598,9406435866,0⟩ := by decide +kernel
theorem gapPlan27_hi_q2 : Ticket gapPlan27_hi 2 933667996481283906 ⟨364672174484724,147642325110,49214108370,0⟩ ⟨364775068474164,56438610390,18812870130,0⟩ := by decide +kernel
theorem gapPlan27_hi_deg : gapPlan27_hi.degree ≤ 6118 := by decide +kernel
def gapPlan27_wit1 : B6407IntFarkas.CapWitness := ⟨true,82,2071776461,160,1358,431774,830949437,2071796219,0,0⟩
theorem gapPlan27_allow1 : Binary6407NativeCaps.allowance (gapPlan27.m-gapPlan27.tilt) gapPlan27.degree (gapPlan27.weight+gapPlan27.s*(gapPlan27.upper-1048574)) (gapPlan27.s*(gapPlan27_hi.gap-1)) 1 (gapPlan27.price 1) 33156001759358047 gapPlan27_wit1=true := by decide +kernel
def gapPlan27_wit2 : B6407IntFarkas.CapWitness := ⟨true,82,1035888231,320,1378,431754,830987832,2071815978,0,0⟩
theorem gapPlan27_allow2 : Binary6407NativeCaps.allowance (gapPlan27.m-gapPlan27.tilt) gapPlan27.degree (gapPlan27.weight+gapPlan27.s*(gapPlan27.upper-1048574)) (gapPlan27.s*(gapPlan27_hi.gap-1)) 2 (gapPlan27.price 2) 66312003518716094 gapPlan27_wit2=true := by decide +kernel
def gapPlan28 : Plan := ⟨5422752,5423657,20972,1178,427,295,3517749641,38335903⟩
theorem gapPlan28_q1 : Ticket gapPlan28 1 1999960000000000000 ⟨1289756088339084,3473519460624,1157839820208,0⟩ ⟨1289994296584044,3252120281424,1084040093808,0⟩ := by decide +kernel
theorem gapPlan28_q2 : Ticket gapPlan28 2 3999920000000000000 ⟨2579512143033528,6947038830888,2315679610296,0⟩ ⟨2579988559523448,6504240472488,2168080157496,0⟩ := by decide +kernel
theorem gapPlan28_deg : gapPlan28.degree ≤ 6118 := by decide +kernel
def gapPlan28_hi : Plan := ⟨5422752,5423657,36000,720,245,173,2152002653,14876374⟩
theorem gapPlan28_hi_q1 : Ticket gapPlan28_hi 1 464574909043100052 ⟨181453115846724,73473273036,24491091012,0⟩ ⟨181504562841444,27871415676,9290471892,0⟩ := by decide +kernel
theorem gapPlan28_hi_q2 : Ticket gapPlan28_hi 2 929149818086200104 ⟨362906219495436,146946541266,48982180422,0⟩ ⟨363009113484876,55742826546,18580942182,0⟩ := by decide +kernel
theorem gapPlan28_hi_deg : gapPlan28_hi.degree ≤ 6118 := by decide +kernel
def gapPlan28_wit1 : B6407IntFarkas.CapWitness := ⟨true,91,1077149696,320,1247,431885,923033106,1614509892,0,0⟩
theorem gapPlan28_allow1 : Binary6407NativeCaps.allowance (gapPlan28.m-gapPlan28.tilt) gapPlan28.degree (gapPlan28.weight+gapPlan28.s*(gapPlan28.upper-1048574)) (gapPlan28.s*(gapPlan28_hi.gap-1)) 1 (gapPlan28.price 1) 35415090956899948 gapPlan28_wit1=true := by decide +kernel
def gapPlan28_wit2 : B6407IntFarkas.CapWitness := ⟨true,91,1077149696,320,1247,431885,923033106,2154340482,0,0⟩
theorem gapPlan28_allow2 : Binary6407NativeCaps.allowance (gapPlan28.m-gapPlan28.tilt) gapPlan28.degree (gapPlan28.weight+gapPlan28.s*(gapPlan28.upper-1048574)) (gapPlan28.s*(gapPlan28_hi.gap-1)) 2 (gapPlan28.price 2) 70830181913799896 gapPlan28_wit2=true := by decide +kernel
def gapPlan29_part0 : Plan := ⟨5423658,5424251,20972,991,374,256,2959889769,44927822⟩
theorem gapPlan29_part0_q1 : Ticket gapPlan29_part0 1 1999960000000000000 ⟨1090369562332584,901357547976,300452515992,0⟩ ⟨1090516136558184,759728857176,253242952392,0⟩ := by decide +kernel
theorem gapPlan29_part0_q2 : Ticket gapPlan29_part0 2 3999920000000000000 ⟨2180739100395240,1802715076026,600905025342,0⟩ ⟨2181032248846440,1519457694426,506485898142,0⟩ := by decide +kernel
theorem gapPlan29_part0_deg : gapPlan29_part0.degree ≤ 6118 := by decide +kernel
def gapPlan29_part0_hi : Plan := ⟨5423658,5424251,36000,720,245,173,2151899891,14841230⟩
theorem gapPlan29_part0_hi_q1 : Ticket gapPlan29_part0_hi 1 463478122492592696 ⟨181024428912996,73304370972,24434790324,0⟩ ⟨181075875907716,27702513612,9234171204,0⟩ := by decide +kernel
theorem gapPlan29_part0_hi_q2 : Ticket gapPlan29_part0_hi 2 926956244985185392 ⟨362048845627980,146608737138,48869579046,0⟩ ⟨362151739617420,55405022418,18468340806,0⟩ := by decide +kernel
theorem gapPlan29_part0_hi_deg : gapPlan29_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan29_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,80,1838468301,160,1391,431741,812127624,1838485834,0,0⟩
theorem gapPlan29_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan29_part0.m-gapPlan29_part0.tilt) gapPlan29_part0.degree (gapPlan29_part0.weight+gapPlan29_part0.s*(gapPlan29_part0.upper-1048574)) (gapPlan29_part0.s*(gapPlan29_part0_hi.gap-1)) 1 (gapPlan29_part0.price 1) 36511877507407304 gapPlan29_part0_wit1=true := by decide +kernel
def gapPlan29_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,80,919234151,320,1411,431721,812165150,1838503368,0,0⟩
theorem gapPlan29_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan29_part0.m-gapPlan29_part0.tilt) gapPlan29_part0.degree (gapPlan29_part0.weight+gapPlan29_part0.s*(gapPlan29_part0.upper-1048574)) (gapPlan29_part0.s*(gapPlan29_part0_hi.gap-1)) 2 (gapPlan29_part0.price 2) 73023755014814608 gapPlan29_part0_wit2=true := by decide +kernel
def gapPlan29_part1 : Plan := ⟨5424252,5424845,20972,1216,422,294,3629919091,37704415⟩
theorem gapPlan29_part1_q1 : Ticket gapPlan29_part1 1 1999960000000000000 ⟨1324385943282336,6729798632922,2243266210974,0⟩ ⟨1324638573148416,6504795878922,2168265292974,0⟩ := by decide +kernel
theorem gapPlan29_part1_q2 : Ticket gapPlan29_part1 2 3999920000000000000 ⟨2648771851438008,13459597087608,4486532362536,0⟩ ⟨2649277111170168,13009591579608,4336530526536,0⟩ := by decide +kernel
theorem gapPlan29_part1_deg : gapPlan29_part1.degree ≤ 6118 := by decide +kernel
def gapPlan29_part1_hi : Plan := ⟨5424252,5424845,36000,720,245,173,2151797129,14907693⟩
theorem gapPlan29_part1_hi_q1 : Ticket gapPlan29_part1_hi 1 465552318649975019 ⟨181835145384552,73623792150,24541264050,0⟩ ⟨181886592379272,28021934790,9340644930,0⟩ := by decide +kernel
theorem gapPlan29_part1_hi_q2 : Ticket gapPlan29_part1_hi 2 931104637299950038 ⟨363670278571092,147247579494,49082526498,0⟩ ⟨363773172560532,56043864774,18681288258,0⟩ := by decide +kernel
theorem gapPlan29_part1_hi_deg : gapPlan29_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan29_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,90,1095290061,320,1260,431872,912572251,1632251759,0,0⟩
theorem gapPlan29_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan29_part1.m-gapPlan29_part1.tilt) gapPlan29_part1.degree (gapPlan29_part1.weight+gapPlan29_part1.s*(gapPlan29_part1.upper-1048574)) (gapPlan29_part1.s*(gapPlan29_part1_hi.gap-1)) 1 (gapPlan29_part1.price 1) 34437681350024981 gapPlan29_part1_wit1=true := by decide +kernel
def gapPlan29_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,90,1095290061,320,1260,431872,912572251,2190621904,0,0⟩
theorem gapPlan29_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan29_part1.m-gapPlan29_part1.tilt) gapPlan29_part1.degree (gapPlan29_part1.weight+gapPlan29_part1.s*(gapPlan29_part1.upper-1048574)) (gapPlan29_part1.s*(gapPlan29_part1_hi.gap-1)) 2 (gapPlan29_part1.price 2) 68875362700049962 gapPlan29_part1_wit2=true := by decide +kernel
def gapPlan30_part0 : Plan := ⟨5424846,5425489,20972,937,320,226,2796873145,49196880⟩
theorem gapPlan30_part0_q1 : Ticket gapPlan30_part0 1 1999960000000000000 ⟨1018280373851052,131913424836,43971141612,0⟩ ⟨1018394278551852,30699772596,10233257532,0⟩ := by decide +kernel
theorem gapPlan30_part0_q2 : Ticket gapPlan30_part0 2 3999920000000000000 ⟨2036560727003628,263826847080,87942282360,0⟩ ⟨2036788536405228,61399542600,20466514200,0⟩ := by decide +kernel
theorem gapPlan30_part0_deg : gapPlan30_part0.degree ≤ 6118 := by decide +kernel
def gapPlan30_part0_hi : Plan := ⟨5424846,5425489,36000,950,323,228,2839002267,11295715⟩
theorem gapPlan30_part0_hi_q1 : Ticket gapPlan30_part0_hi 1 465572097411125869 ⟨239825855213580,263546926578,87848975526,0⟩ ⟨239944128772140,159073682418,53024560806,0⟩ := by decide +kernel
theorem gapPlan30_part0_hi_q2 : Ticket gapPlan30_part0_hi 2 931144194822251738 ⟨479651689193736,527093830224,175697943408,0⟩ ⟨479888236310856,318147341904,106049113968,0⟩ := by decide +kernel
theorem gapPlan30_part0_hi_deg : gapPlan30_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan30_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,69,1678979892,160,1606,431526,699163756,2121927286,0,0⟩
theorem gapPlan30_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan30_part0.m-gapPlan30_part0.tilt) gapPlan30_part0.degree (gapPlan30_part0.weight+gapPlan30_part0.s*(gapPlan30_part0.upper-1048574)) (gapPlan30_part0.s*(gapPlan30_part0_hi.gap-1)) 1 (gapPlan30_part0.price 1) 34417902588874131 gapPlan30_part0_wit1=true := by decide +kernel
def gapPlan30_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,69,839489946,320,1626,431506,699196064,2121927286,0,0⟩
theorem gapPlan30_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan30_part0.m-gapPlan30_part0.tilt) gapPlan30_part0.degree (gapPlan30_part0.weight+gapPlan30_part0.s*(gapPlan30_part0.upper-1048574)) (gapPlan30_part0.s*(gapPlan30_part0_hi.gap-1)) 2 (gapPlan30_part0.price 2) 68835805177748262 gapPlan30_part0_wit2=true := by decide +kernel
def gapPlan30_part1 : Plan := ⟨5425490,5426133,20972,1219,418,295,3638519195,37755213⟩
theorem gapPlan30_part1_q1 : Ticket gapPlan30_part1 1 1999960000000000000 ⟨1325335801044192,235368004590,78456001530,0⟩ ⟨1325587744773792,10944226350,3648075450,0⟩ := by decide +kernel
theorem gapPlan30_part1_q2 : Ticket gapPlan30_part1 2 3999920000000000000 ⟨2650671566983824,470736003204,156912001068,0⟩ ⟨2651175454443024,21888446724,7296148908,0⟩ := by decide +kernel
theorem gapPlan30_part1_deg : gapPlan30_part1.degree ≤ 6118 := by decide +kernel
def gapPlan30_part1_hi : Plan := ⟨5425490,5426133,36000,950,323,228,2838855435,11301785⟩
theorem gapPlan30_part1_hi_q1 : Ticket gapPlan30_part1_hi 1 465821988122923172 ⟨239954742097260,263686123818,87895374606,0⟩ ⟨240073015655820,159212879658,53070959886,0⟩ := by decide +kernel
theorem gapPlan30_part1_hi_q2 : Ticket gapPlan30_part1_hi 2 931643976245846344 ⟨479909462961096,527372224704,175790741568,0⟩ ⟨480146010078216,318425736384,106141912128,0⟩ := by decide +kernel
theorem gapPlan30_part1_hi_deg : gapPlan30_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan30_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,89,1093664768,320,1273,431859,904208545,1650387889,0,0⟩
theorem gapPlan30_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan30_part1.m-gapPlan30_part1.tilt) gapPlan30_part1.degree (gapPlan30_part1.weight+gapPlan30_part1.s*(gapPlan30_part1.upper-1048574)) (gapPlan30_part1.s*(gapPlan30_part1_hi.gap-1)) 1 (gapPlan30_part1.price 1) 34168011877076828 gapPlan30_part1_wit1=true := by decide +kernel
def gapPlan30_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,89,1093664768,320,1273,431859,904208545,2187371256,0,0⟩
theorem gapPlan30_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan30_part1.m-gapPlan30_part1.tilt) gapPlan30_part1.degree (gapPlan30_part1.weight+gapPlan30_part1.s*(gapPlan30_part1.upper-1048574)) (gapPlan30_part1.s*(gapPlan30_part1_hi.gap-1)) 2 (gapPlan30_part1.price 2) 68336023754153656 gapPlan30_part1_wit2=true := by decide +kernel
def gapPlan31_part0 : Plan := ⟨5426134,5426616,20972,1005,347,244,2999715513,45700810⟩
theorem gapPlan31_part0_q1 : Ticket gapPlan31_part0 1 1999960000000000000 ⟨1093778784500316,907904937312,302634979104,0⟩ ⟨1093920683122716,780846310512,260282103504,0⟩ := by decide +kernel
theorem gapPlan31_part0_q2 : Ticket gapPlan31_part0 2 3999920000000000000 ⟨2187557545066620,1815809854878,605269951626,0⟩ ⟨2187841342311420,1561692601278,520564200426,0⟩ := by decide +kernel
theorem gapPlan31_part0_deg : gapPlan31_part0.degree ≤ 6118 := by decide +kernel
def gapPlan31_part0_hi : Plan := ⟨5426134,5426616,36000,950,323,228,2838745311,11292319⟩
theorem gapPlan31_part0_hi_q1 : Ticket gapPlan31_part0_hi 1 465432273783262676 ⟨239753746505676,263469049506,87823016502,0⟩ ⟨239872020064236,158995805346,52998601782,0⟩ := by decide +kernel
theorem gapPlan31_part0_hi_q2 : Ticket gapPlan31_part0_hi 2 930864547566525352 ⟨479507471777928,526938076080,175646025360,0⟩ ⟨479744018895048,317991587760,105997195920,0⟩ := by decide +kernel
theorem gapPlan31_part0_hi_deg : gapPlan31_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan31_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,74,1807535309,160,1501,431631,755664122,1980465467,0,0⟩
theorem gapPlan31_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan31_part0.m-gapPlan31_part0.tilt) gapPlan31_part0.degree (gapPlan31_part0.weight+gapPlan31_part0.s*(gapPlan31_part0.upper-1048574)) (gapPlan31_part0.s*(gapPlan31_part0_hi.gap-1)) 1 (gapPlan31_part0.price 1) 34557726216737324 gapPlan31_part0_wit1=true := by decide +kernel
def gapPlan31_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,74,903767655,320,1521,431611,755699041,1980465467,0,0⟩
theorem gapPlan31_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan31_part0.m-gapPlan31_part0.tilt) gapPlan31_part0.degree (gapPlan31_part0.weight+gapPlan31_part0.s*(gapPlan31_part0.upper-1048574)) (gapPlan31_part0.s*(gapPlan31_part0_hi.gap-1)) 2 (gapPlan31_part0.price 2) 69115452433474648 gapPlan31_part0_wit2=true := by decide +kernel
def gapPlan31_part1 : Plan := ⟨5426617,5427099,20972,1066,364,257,3181504299,43240462⟩
theorem gapPlan31_part1_q1 : Ticket gapPlan31_part1 1 1999960000000000000 ⟨1158418224174684,526378331772,175459443924,0⟩ ⟨1158586023246684,377471536812,125823845604,0⟩ := by decide +kernel
theorem gapPlan31_part1_q2 : Ticket gapPlan31_part1 2 3999920000000000000 ⟨2316836421558540,1052756651520,350918883840,0⟩ ⟨2317172019702540,754943061600,251647687200,0⟩ := by decide +kernel
theorem gapPlan31_part1_deg : gapPlan31_part1.degree ≤ 6118 := by decide +kernel
def gapPlan31_part1_hi : Plan := ⟨5426617,5427099,36000,950,323,228,2838635187,11300111⟩
theorem gapPlan31_part1_hi_q1 : Ticket gapPlan31_part1_hi 1 465753069417858526 ⟨239919197345484,263647735650,87882578550,0⟩ ⟨240037470904044,159174491490,53058163830,0⟩ := by decide +kernel
theorem gapPlan31_part1_hi_q2 : Ticket gapPlan31_part1_hi 2 931506138835717052 ⟨479838373457544,527295448368,175765149456,0⟩ ⟨480074920574664,318348960048,106116320016,0⟩ := by decide +kernel
theorem gapPlan31_part1_hi_deg : gapPlan31_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan31_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,78,1910086042,160,1425,431707,791206250,1910104258,0,0⟩
theorem gapPlan31_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan31_part1.m-gapPlan31_part1.tilt) gapPlan31_part1.degree (gapPlan31_part1.weight+gapPlan31_part1.s*(gapPlan31_part1.upper-1048574)) (gapPlan31_part1.s*(gapPlan31_part1_hi.gap-1)) 1 (gapPlan31_part1.price 1) 34236930582141474 gapPlan31_part1_wit1=true := by decide +kernel
def gapPlan31_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,78,955043021,320,1445,431687,791242809,1910122474,0,0⟩
theorem gapPlan31_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan31_part1.m-gapPlan31_part1.tilt) gapPlan31_part1.degree (gapPlan31_part1.weight+gapPlan31_part1.s*(gapPlan31_part1.upper-1048574)) (gapPlan31_part1.s*(gapPlan31_part1_hi.gap-1)) 2 (gapPlan31_part1.price 2) 68473861164282948 gapPlan31_part1_wit2=true := by decide +kernel
def gapPlan32_part0 : Plan := ⟨5427100,5427462,20972,958,325,230,2859007761,48232375⟩
theorem gapPlan32_part0_q1 : Ticket gapPlan32_part0 1 1999960000000000000 ⟨1040383969241928,102750099300,34250033100,0⟩ ⟨1040507838162288,0,0,0⟩ := by decide +kernel
theorem gapPlan32_part0_q2 : Ticket gapPlan32_part0 2 3999920000000000000 ⟨2080767916913172,205500196566,68500065522,0⟩ ⟨2081015654755248,0,0,0⟩ := by decide +kernel
theorem gapPlan32_part0_deg : gapPlan32_part0.degree ≤ 6118 := by decide +kernel
def gapPlan32_part0_hi : Plan := ⟨5427100,5427462,36000,950,323,228,2838552423,11299829⟩
theorem gapPlan32_part0_hi_q1 : Ticket gapPlan32_part0_hi 1 465741467231797025 ⟨239913209519916,263641268826,87880422942,0⟩ ⟨240031483078476,159168024666,53056008222,0⟩ := by decide +kernel
theorem gapPlan32_part0_hi_q2 : Ticket gapPlan32_part0_hi 2 931482934463594050 ⟨479826397806408,527282514720,175760838240,0⟩ ⟨480062944923528,318336026400,106112008800,0⟩ := by decide +kernel
theorem gapPlan32_part0_hi_deg : gapPlan32_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan32_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,70,1712848896,160,1584,431548,709624671,2092040986,0,0⟩
theorem gapPlan32_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan32_part0.m-gapPlan32_part0.tilt) gapPlan32_part0.degree (gapPlan32_part0.weight+gapPlan32_part0.s*(gapPlan32_part0.upper-1048574)) (gapPlan32_part0.s*(gapPlan32_part0_hi.gap-1)) 1 (gapPlan32_part0.price 1) 34248532768202975 gapPlan32_part0_wit1=true := by decide +kernel
def gapPlan32_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,70,856424448,320,1604,431528,709657463,2092040986,0,0⟩
theorem gapPlan32_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan32_part0.m-gapPlan32_part0.tilt) gapPlan32_part0.degree (gapPlan32_part0.weight+gapPlan32_part0.s*(gapPlan32_part0.upper-1048574)) (gapPlan32_part0.s*(gapPlan32_part0_hi.gap-1)) 2 (gapPlan32_part0.price 2) 68497065536405950 gapPlan32_part0_wit2=true := by decide +kernel
def gapPlan32_part1 : Plan := ⟨5427463,5427824,20972,1320,464,325,3939930454,34569506⟩
theorem gapPlan32_part1_q1 : Ticket gapPlan32_part1 1 1999960000000000000 ⟨1439490382744188,555487056972,185162352324,0⟩ ⟨1439817135852828,258346911132,86115637044,0⟩ := by decide +kernel
theorem gapPlan32_part1_q2 : Ticket gapPlan32_part1 2 3999920000000000000 ⟨2878980723846252,1110974098248,370324699416,0⟩ ⟨2879634230063532,516693806568,172231268856,0⟩ := by decide +kernel
theorem gapPlan32_part1_deg : gapPlan32_part1.degree ≤ 6118 := by decide +kernel
def gapPlan32_part1_hi : Plan := ⟨5427463,5427824,36000,950,323,228,2838469887,11290860⟩
theorem gapPlan32_part1_hi_q1 : Ticket gapPlan32_part1_hi 1 465372195724300783 ⟨239722766940060,263435591718,87811863906,0⟩ ⟨239841040498620,158962347558,52987449186,0⟩ := by decide +kernel
theorem gapPlan32_part1_hi_q2 : Ticket gapPlan32_part1_hi 2 930744391448601566 ⟨479445512646696,526871160504,175623720168,0⟩ ⟨479682059763816,317924672184,105974890728,0⟩ := by decide +kernel
theorem gapPlan32_part1_hi_deg : gapPlan32_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan32_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,1194380493,320,1150,431982,1000422015,1485349100,0,0⟩
theorem gapPlan32_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan32_part1.m-gapPlan32_part1.tilt) gapPlan32_part1.degree (gapPlan32_part1.weight+gapPlan32_part1.s*(gapPlan32_part1.upper-1048574)) (gapPlan32_part1.s*(gapPlan32_part1_hi.gap-1)) 1 (gapPlan32_part1.price 1) 34617804275699217 gapPlan32_part1_wit1=true := by decide +kernel
def gapPlan32_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,1194380493,320,1150,431982,1000422015,2388806548,0,0⟩
theorem gapPlan32_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan32_part1.m-gapPlan32_part1.tilt) gapPlan32_part1.degree (gapPlan32_part1.weight+gapPlan32_part1.s*(gapPlan32_part1.upper-1048574)) (gapPlan32_part1.s*(gapPlan32_part1_hi.gap-1)) 2 (gapPlan32_part1.price 2) 69235608551398434 gapPlan32_part1_wit2=true := by decide +kernel
def gapPlan33_part0 : Plan := ⟨5427825,5428232,20972,1064,364,257,3175286290,43297533⟩
theorem gapPlan33_part0_q1 : Ticket gapPlan33_part0 1 1999960000000000000 ⟨1156600259661360,195057109152,65019036384,0⟩ ⟨1156767379918800,46420409232,15473469744,0⟩ := by decide +kernel
theorem gapPlan33_part0_q2 : Ticket gapPlan33_part0 2 3999920000000000000 ⟨2313200492609196,390114213948,130038071316,0⟩ ⟨2313534733124076,92840814108,30946938036,0⟩ := by decide +kernel
theorem gapPlan33_part0_deg : gapPlan33_part0.degree ≤ 6118 := by decide +kernel
def gapPlan33_part0_hi : Plan := ⟨5427825,5428232,36000,950,323,228,2838376863,11299015⟩
theorem gapPlan33_part0_hi_q1 : Ticket gapPlan33_part0_hi 1 465707941098997823 ⟨239895925512780,263622602178,87874200726,0⟩ ⟨240014199071340,159149358018,53049786006,0⟩ := by decide +kernel
theorem gapPlan33_part0_hi_q2 : Ticket gapPlan33_part0_hi 2 931415882197995646 ⟨479791829792136,527245181424,175748393808,0⟩ ⟨480028376909256,318298693104,106099564368,0⟩ := by decide +kernel
theorem gapPlan33_part0_hi_deg : gapPlan33_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan33_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,78,1907779175,160,1425,431707,791206250,1907797369,0,0⟩
theorem gapPlan33_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan33_part0.m-gapPlan33_part0.tilt) gapPlan33_part0.degree (gapPlan33_part0.weight+gapPlan33_part0.s*(gapPlan33_part0.upper-1048574)) (gapPlan33_part0.s*(gapPlan33_part0_hi.gap-1)) 1 (gapPlan33_part0.price 1) 34282058901002177 gapPlan33_part0_wit1=true := by decide +kernel
def gapPlan33_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,78,953889588,320,1445,431687,791242809,1907815564,0,0⟩
theorem gapPlan33_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan33_part0.m-gapPlan33_part0.tilt) gapPlan33_part0.degree (gapPlan33_part0.weight+gapPlan33_part0.s*(gapPlan33_part0.upper-1048574)) (gapPlan33_part0.s*(gapPlan33_part0_hi.gap-1)) 2 (gapPlan33_part0.price 2) 68564117802004354 gapPlan33_part0_wit2=true := by decide +kernel
def gapPlan33_part1 : Plan := ⟨5428233,5428640,20972,1288,429,305,3843115466,36079558⟩
theorem gapPlan33_part1_q1 : Ticket gapPlan33_part1 1 1999960000000000000 ⟨1395209729196612,1051928257716,350642752572,0⟩ ⟨1395499748640612,800356857156,266785619052,0⟩ := by decide +kernel
theorem gapPlan33_part1_q2 : Ticket gapPlan33_part1 2 3999920000000000000 ⟨2790419419721436,2103856486578,701285495526,0⟩ ⟨2790999458609436,1600713685458,533571228486,0⟩ := by decide +kernel
theorem gapPlan33_part1_deg : gapPlan33_part1.degree ≤ 6118 := by decide +kernel
def gapPlan33_part1_hi : Plan := ⟨5428233,5428640,36000,950,323,228,2838283839,11315587⟩
theorem gapPlan33_part1_hi_q1 : Ticket gapPlan33_part1_hi 1 466505242176683838 ⟨240247805815308,264002631282,88000877094,0⟩ ⟨240366079373868,159529387122,53176462374,0⟩ := by decide +kernel
theorem gapPlan33_part1_hi_q2 : Ticket gapPlan33_part1_hi 2 933010484353367676 ⟨480495590397192,528005239632,176001746544,0⟩ ⟨480732137514312,319058751312,106352917104,0⟩ := by decide +kernel
theorem gapPlan33_part1_hi_deg : gapPlan33_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan33_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,91,1144415847,320,1247,431885,927228411,1614509892,0,0⟩
theorem gapPlan33_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan33_part1.m-gapPlan33_part1.tilt) gapPlan33_part1.degree (gapPlan33_part1.weight+gapPlan33_part1.s*(gapPlan33_part1.upper-1048574)) (gapPlan33_part1.s*(gapPlan33_part1_hi.gap-1)) 1 (gapPlan33_part1.price 1) 33484757823316162 gapPlan33_part1_wit1=true := by decide +kernel
def gapPlan33_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,91,1144415847,320,1247,431885,927228411,2288875350,0,0⟩
theorem gapPlan33_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan33_part1.m-gapPlan33_part1.tilt) gapPlan33_part1.degree (gapPlan33_part1.weight+gapPlan33_part1.s*(gapPlan33_part1.upper-1048574)) (gapPlan33_part1.s*(gapPlan33_part1_hi.gap-1)) 2 (gapPlan33_part1.price 2) 66969515646632324 gapPlan33_part1_wit2=true := by decide +kernel
def gapPlan34_part0 : Plan := ⟨5428641,5428980,20972,1324,469,327,3951579784,34376026⟩
theorem gapPlan34_part0_q1 : Ticket gapPlan34_part0 1 1999960000000000000 ⟨1445317799786532,2313018946440,771006315480,0⟩ ⟨1445649676055172,2010000987720,670000329240,0⟩ := by decide +kernel
theorem gapPlan34_part0_q2 : Ticket gapPlan34_part0 2 3999920000000000000 ⟨2890635557527020,4626037825974,1542012608658,0⟩ ⟨2891299310064300,4020001908534,1340000636178,0⟩ := by decide +kernel
theorem gapPlan34_part0_deg : gapPlan34_part0.degree ≤ 6118 := by decide +kernel
def gapPlan34_part0_hi : Plan := ⟨5428641,5428980,36000,950,323,228,2838206319,11284030⟩
theorem gapPlan34_part0_hi_q1 : Ticket gapPlan34_part0_hi 1 465205725035334393 ⟨239577742654140,263278966158,87759655386,0⟩ ⟨239696016212700,158805721998,52935240666,0⟩ := by decide +kernel
theorem gapPlan34_part0_hi_q2 : Ticket gapPlan34_part0_hi 2 930411450070668786 ⟨479155464074856,526557909384,175519303128,0⟩ ⟨479392011191976,317611421064,105870473688,0⟩ := by decide +kernel
theorem gapPlan34_part0_hi_deg : gapPlan34_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan34_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,100,1201196237,320,1139,431993,1010882233,1470642674,0,0⟩
theorem gapPlan34_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan34_part0.m-gapPlan34_part0.tilt) gapPlan34_part0.degree (gapPlan34_part0.weight+gapPlan34_part0.s*(gapPlan34_part0.upper-1048574)) (gapPlan34_part0.s*(gapPlan34_part0_hi.gap-1)) 1 (gapPlan34_part0.price 1) 34784274964665607 gapPlan34_part0_wit1=true := by decide +kernel
def gapPlan34_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,100,1201196237,320,1139,431993,1010882233,2402438296,0,0⟩
theorem gapPlan34_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan34_part0.m-gapPlan34_part0.tilt) gapPlan34_part0.degree (gapPlan34_part0.weight+gapPlan34_part0.s*(gapPlan34_part0.upper-1048574)) (gapPlan34_part0.s*(gapPlan34_part0_hi.gap-1)) 2 (gapPlan34_part0.price 2) 69568549929331214 gapPlan34_part0_wit2=true := by decide +kernel
def gapPlan34_part1 : Plan := ⟨5428981,5429320,20972,1323,432,309,3946968944,35359773⟩
theorem gapPlan34_part1_q1 : Ticket gapPlan34_part1 1 1999960000000000000 ⟨1429747978375224,779650676100,259883558700,0⟩ ⟨1430057059565784,516023910900,172007970300,0⟩ := by decide +kernel
theorem gapPlan34_part1_q2 : Ticket gapPlan34_part1 2 3999920000000000000 ⟨2859495916314588,1559301330474,519767110158,0⟩ ⟨2860114078695708,1032047800074,344015933358,0⟩ := by decide +kernel
theorem gapPlan34_part1_deg : gapPlan34_part1.degree ≤ 6118 := by decide +kernel
def gapPlan34_part1_hi : Plan := ⟨5428981,5429320,36000,950,323,228,2838128799,11326404⟩
theorem gapPlan34_part1_hi_q1 : Ticket gapPlan34_part1_hi 1 466950681140700133 ⟨240477487762716,264250686726,88083562242,0⟩ ⟨240595761321276,159777442566,53259147522,0⟩ := by decide +kernel
theorem gapPlan34_part1_hi_q2 : Ticket gapPlan34_part1_hi 2 933901362281400266 ⟨480954954292008,528501350520,176167116840,0⟩ ⟨481191501409128,319554862200,106518287400,0⟩ := by decide +kernel
theorem gapPlan34_part1_hi_deg : gapPlan34_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan34_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,92,1167851520,320,1234,431898,933493331,1597149570,0,0⟩
theorem gapPlan34_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan34_part1.m-gapPlan34_part1.tilt) gapPlan34_part1.degree (gapPlan34_part1.weight+gapPlan34_part1.s*(gapPlan34_part1.upper-1048574)) (gapPlan34_part1.s*(gapPlan34_part1_hi.gap-1)) 1 (gapPlan34_part1.price 1) 33039318859299867 gapPlan34_part1_wit1=true := by decide +kernel
def gapPlan34_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,92,1167851520,320,1234,431898,933493331,2335747590,0,0⟩
theorem gapPlan34_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan34_part1.m-gapPlan34_part1.tilt) gapPlan34_part1.degree (gapPlan34_part1.weight+gapPlan34_part1.s*(gapPlan34_part1.upper-1048574)) (gapPlan34_part1.s*(gapPlan34_part1_hi.gap-1)) 2 (gapPlan34_part1.price 2) 66078637718599734 gapPlan34_part1_wit2=true := by decide +kernel
def gapPlan35_part0 : Plan := ⟨5429321,5429660,20972,1284,427,304,3830865703,108671457⟩
theorem gapPlan35_part0_q1 : Ticket gapPlan35_part0 1 5999880000000000000 ⟨4173418299491604,1090558538694,363519512898,0⟩ ⟨4173705241236564,841728900294,280576300098,0⟩ := by decide +kernel
theorem gapPlan35_part0_q2 : Ticket gapPlan35_part0 2 11999760000000000000 ⟨8346836560578744,2181117067452,727039022484,0⟩ ⟨8347410444068664,1683457790652,561152596884,0⟩ := by decide +kernel
theorem gapPlan35_part0_deg : gapPlan35_part0.degree ≤ 6118 := by decide +kernel
def gapPlan35_part0_hi : Plan := ⟨5429321,5429660,36000,950,323,228,2838051279,9692117⟩
theorem gapPlan35_part0_hi_q1 : Ticket gapPlan35_part0_hi 1 399651144309336881 ⟨205775978954028,226773217242,75591072414,0⟩ ⟨205894252512588,122299973082,40766657694,0⟩ := by decide +kernel
theorem gapPlan35_part0_hi_q2 : Ticket gapPlan35_part0_hi 2 799302288618673762 ⟨411551936674632,453546411552,151182137184,0⟩ ⟨411788483791752,244599923232,81533307744,0⟩ := by decide +kernel
theorem gapPlan35_part0_hi_deg : gapPlan35_part0_hi.degree ≤ 6118 := by decide +kernel
def gapPlan35_part0_wit1 : B6407IntFarkas.CapWitness := ⟨true,91,2280547943,160,1227,431905,922990461,2280569692,0,0⟩
theorem gapPlan35_part0_allow1 : Binary6407NativeCaps.allowance (gapPlan35_part0.m-gapPlan35_part0.tilt) gapPlan35_part0.degree (gapPlan35_part0.weight+gapPlan35_part0.s*(gapPlan35_part0.upper-1048574)) (gapPlan35_part0.s*(gapPlan35_part0_hi.gap-1)) 1 (gapPlan35_part0.price 1) 100338855690663119 gapPlan35_part0_wit1=true := by decide +kernel
def gapPlan35_part0_wit2 : B6407IntFarkas.CapWitness := ⟨true,91,1140273972,320,1247,431885,923033106,2280591442,0,0⟩
theorem gapPlan35_part0_allow2 : Binary6407NativeCaps.allowance (gapPlan35_part0.m-gapPlan35_part0.tilt) gapPlan35_part0.degree (gapPlan35_part0.weight+gapPlan35_part0.s*(gapPlan35_part0.upper-1048574)) (gapPlan35_part0.s*(gapPlan35_part0_hi.gap-1)) 2 (gapPlan35_part0.price 2) 200677711381326238 gapPlan35_part0_wit2=true := by decide +kernel
def gapPlan35_part1 : Plan := ⟨5429661,5430000,20972,1399,486,341,4174687632,98273038⟩
theorem gapPlan35_part1_q1 : Ticket gapPlan35_part1 1 5999880000000000000 ⟨4571654620904040,6167212823610,2055737607870,0⟩ ⟨4572039847264680,5821206594570,1940402198190,0⟩ := by decide +kernel
theorem gapPlan35_part1_q2 : Ticket gapPlan35_part1 2 11999760000000000000 ⟨9143309195287464,12334425584616,4111475194872,0⟩ ⟨9144079648008744,11642413126536,3880804375512,0⟩ := by decide +kernel
theorem gapPlan35_part1_deg : gapPlan35_part1.degree ≤ 6118 := by decide +kernel
def gapPlan35_part1_hi : Plan := ⟨5429661,5430000,36000,950,323,228,2837973759,9630491⟩
theorem gapPlan35_part1_hi_q1 : Ticket gapPlan35_part1_hi 1 397113409710445584 ⟨204467447966604,225360009810,75120003270,0⟩ ⟨204585721525164,120886765650,40295588550,0⟩ := by decide +kernel
theorem gapPlan35_part1_hi_q2 : Ticket gapPlan35_part1_hi 2 794226819420891168 ⟨408934874699784,450719996688,150239998896,0⟩ ⟨409171421816904,241773508368,80591169456,0⟩ := by decide +kernel
theorem gapPlan35_part1_hi_deg : gapPlan35_part1_hi.degree ≤ 6118 := by decide +kernel
def gapPlan35_part1_wit1 : B6407IntFarkas.CapWitness := ⟨true,103,1260807783,320,1107,432025,1046456043,1428220289,0,0⟩
theorem gapPlan35_part1_allow1 : Binary6407NativeCaps.allowance (gapPlan35_part1.m-gapPlan35_part1.tilt) gapPlan35_part1.degree (gapPlan35_part1.weight+gapPlan35_part1.s*(gapPlan35_part1.upper-1048574)) (gapPlan35_part1.s*(gapPlan35_part1_hi.gap-1)) 1 (gapPlan35_part1.price 1) 102876590289554416 gapPlan35_part1_wit1=true := by decide +kernel
def gapPlan35_part1_wit2 : B6407IntFarkas.CapWitness := ⟨true,103,1260807783,320,1107,432025,1046456043,2521663662,0,0⟩
theorem gapPlan35_part1_allow2 : Binary6407NativeCaps.allowance (gapPlan35_part1.m-gapPlan35_part1.tilt) gapPlan35_part1.degree (gapPlan35_part1.weight+gapPlan35_part1.s*(gapPlan35_part1.upper-1048574)) (gapPlan35_part1.s*(gapPlan35_part1_hi.gap-1)) 2 (gapPlan35_part1.price 2) 205753180579108832 gapPlan35_part1_wit2=true := by decide +kernel
def gapPlan36 : Plan := ⟨5242874,5259257,31000,200,53,39,603034881,25041071⟩
theorem gapPlan36_q1 : Ticket gapPlan36 1 199999000000000000 ⟨21069493910784,148318878546,49439626182,0⟩ ⟨21070367120544,147697820946,49232606982,0⟩ := by decide +kernel
theorem gapPlan36_q2 : Ticket gapPlan36 2 399998000000000000 ⟨42138986980164,296637751170,98879250390,0⟩ ⟨42140733399684,295395635970,98465211990,0⟩ := by decide +kernel
theorem gapPlan36_deg : gapPlan36.degree ≤ 6118 := by decide +kernel
def gapPlan37 : Plan := ⟨5259258,5275641,31000,200,53,39,602395905,25009270⟩
theorem gapPlan37_q1 : Ticket gapPlan37 1 199999000000000000 ⟨21042736422180,148130553024,49376851008,0⟩ ⟨21043609631940,147509495424,49169831808,0⟩ := by decide +kernel
theorem gapPlan37_q2 : Ticket gapPlan37 2 399998000000000000 ⟨42085472002956,296261100126,98753700042,0⟩ ⟨42087218422476,295018984926,98339661642,0⟩ := by decide +kernel
theorem gapPlan37_deg : gapPlan37.degree ≤ 6118 := by decide +kernel
def gapPlan38 : Plan := ⟨5275642,5292025,31000,200,53,39,601756929,25009270⟩
theorem gapPlan38_q1 : Ticket gapPlan38 1 199999000000000000 ⟨21042736422180,148130553024,49376851008,0⟩ ⟨21043609631940,147509495424,49169831808,0⟩ := by decide +kernel
theorem gapPlan38_q2 : Ticket gapPlan38 2 399998000000000000 ⟨42085472002956,296261100126,98753700042,0⟩ ⟨42087218422476,295018984926,98339661642,0⟩ := by decide +kernel
theorem gapPlan38_deg : gapPlan38.degree ≤ 6118 := by decide +kernel
def gapPlan39 : Plan := ⟨5292026,5308409,31000,200,52,39,601117953,25137000⟩
theorem gapPlan39_q1 : Ticket gapPlan39 1 199999000000000000 ⟨20985513244956,9980706312,3326902104,0⟩ ⟨20986371847356,9370736712,3123578904,0⟩ := by decide +kernel
theorem gapPlan39_q2 : Ticket gapPlan39 2 399998000000000000 ⟨41971025655060,19961412228,6653804076,0⟩ ⟨41972742859860,18741473028,6247157676,0⟩ := by decide +kernel
theorem gapPlan39_deg : gapPlan39.degree ≤ 6118 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
