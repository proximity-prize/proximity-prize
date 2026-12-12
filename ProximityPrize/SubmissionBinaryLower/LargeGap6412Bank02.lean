import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
def gapPlan50 : Plan := ⟨5404621,5404665,20972,1548,661,435,4633803020,17099416⟩
theorem gapPlan50_q1 : Ticket gapPlan50 1 1246808010824930055 ⟨1076128906237932,624891891996,208297297332,0⟩ ⟨1076773855327908,0,0,0⟩ := by decide +kernel
theorem gapPlan50_q2 : Ticket gapPlan50 2 2493616021649860110 ⟨2152257749535996,1249783749126,416594583042,0⟩ ⟨2153547647739192,0,0,0⟩ := by decide +kernel
theorem gapPlan50_deg : gapPlan50.degree ≤ 13374 := by decide +kernel
def gapPlan50high : Plan := ⟨5404621,5404665,21722,886,336,229,2650157672,12158467⟩
theorem gapPlan50high_q1 : Ticket gapPlan50high 1 485157770826404738 ⟨236378398406040,525677737680,175225912560,0⟩ ⟨236483513313240,423935664480,141311888160,0⟩ := by decide +kernel
theorem gapPlan50high_q2 : Ticket gapPlan50high 2 970315541652809476 ⟨472756777369116,1051355432484,350451810828,0⟩ ⟨472967007183516,847871286084,282623762028,0⟩ := by decide +kernel
def gapPlan50_wit1 : B6407IntFarkas.CapWitness := ⟨true,81,1502609408,320,1393,431418,864862271,1941648966,0,0⟩
theorem gapPlan50_allow1 : Binary6407NativeCaps.allowance (gapPlan50.m-gapPlan50.tilt) gapPlan50.degree (gapPlan50.weight+gapPlan50.s*(gapPlan50.upper-1048574)) (gapPlan50.s*(gapPlan50high.gap-1)) 1 (gapPlan50.price 1) 14832229173595262 gapPlan50_wit1=true := by decide +kernel
def gapPlan50_wit2 : B6407IntFarkas.CapWitness := ⟨true,81,1502609408,320,1393,431418,864862271,3883297932,0,0⟩
theorem gapPlan50_allow2 : Binary6407NativeCaps.allowance (gapPlan50.m-gapPlan50.tilt) gapPlan50.degree (gapPlan50.weight+gapPlan50.s*(gapPlan50.upper-1048574)) (gapPlan50.s*(gapPlan50high.gap-1)) 2 (gapPlan50.price 2) 29664458347190524 gapPlan50_wit2=true := by decide +kernel
def gapPlan51 : Plan := ⟨5404666,5404705,20972,1833,755,503,5485587572,16738169⟩
theorem gapPlan51_q1 : Ticket gapPlan51 1 1425594616893355250 ⟨1450757887487424,973163974536,324387991512,0⟩ ⟨1451799808870800,0,0,0⟩ := by decide +kernel
theorem gapPlan51_q2 : Ticket gapPlan51 2 2851189233786710500 ⟨2901515688290964,1946327893614,648775964538,0⟩ ⟨2903599531094688,0,0,0⟩ := by decide +kernel
theorem gapPlan51_deg : gapPlan51.degree ≤ 13374 := by decide +kernel
def gapPlan51high : Plan := ⟨5404666,5404705,21722,1216,425,298,3635435953,9077620⟩
theorem gapPlan51high_q1 : Ticket gapPlan51high 1 483473006161400251 ⟨319875176266092,213385070934,71128356978,0⟩ ⟨320140332660456,0,0,0⟩ := by decide +kernel
theorem gapPlan51high_q2 : Ticket gapPlan51high 2 966946012322800502 ⟨639750317289492,426770119458,142256706486,0⟩ ⟨640280630093160,0,0,0⟩ := by decide +kernel
def gapPlan51_wit1 : B6407IntFarkas.CapWitness := ⟨true,92,1754844365,320,1233,431578,983600675,1754877836,0,0⟩
theorem gapPlan51_allow1 : Binary6407NativeCaps.allowance (gapPlan51.m-gapPlan51.tilt) gapPlan51.degree (gapPlan51.weight+gapPlan51.s*(gapPlan51.upper-1048574)) (gapPlan51.s*(gapPlan51high.gap-1)) 1 (gapPlan51.price 1) 16516993838599749 gapPlan51_wit1=true := by decide +kernel
def gapPlan51_wit2 : B6407IntFarkas.CapWitness := ⟨true,92,1754844365,320,1233,431578,983600675,3509755672,0,0⟩
theorem gapPlan51_allow2 : Binary6407NativeCaps.allowance (gapPlan51.m-gapPlan51.tilt) gapPlan51.degree (gapPlan51.weight+gapPlan51.s*(gapPlan51.upper-1048574)) (gapPlan51.s*(gapPlan51high.gap-1)) 2 (gapPlan51.price 2) 33033987677199498 gapPlan51_wit2=true := by decide +kernel
def gapPlan52 : Plan := ⟨5404706,5404741,20972,1744,717,478,5219158681,17199333⟩
theorem gapPlan52_q1 : Ticket gapPlan52 1 1392720857998078913 ⟨1348214821562808,830799858276,276933286092,0⟩ ⟨1349113938581184,0,0,0⟩ := by decide +kernel
theorem gapPlan52_q2 : Ticket gapPlan52 2 2785441715996157826 ⟨2696429564729412,1661599670490,553866556830,0⟩ ⟨2698227798796872,0,0,0⟩ := by decide +kernel
theorem gapPlan52_deg : gapPlan52.degree ≤ 13374 := by decide +kernel
def gapPlan52high : Plan := ⟨5404706,5404741,21722,1133,397,278,3387320889,9744403⟩
theorem gapPlan52high_q1 : Ticket gapPlan52high 1 483849360996980017 ⟨298441955599644,266261708844,88753902948,0⟩ ⟨298647915047004,79584527484,26528175828,0⟩ := by decide +kernel
theorem gapPlan52high_q2 : Ticket gapPlan52high 2 967698721993960034 ⟨596883880568568,532523391192,177507797064,0⟩ ⟨597295799463288,159169028472,53056342824,0⟩ := by decide +kernel
def gapPlan52_wit1 : B6407IntFarkas.CapWitness := ⟨true,88,1668494132,320,1286,431525,935585378,1788935003,0,0⟩
theorem gapPlan52_allow1 : Binary6407NativeCaps.allowance (gapPlan52.m-gapPlan52.tilt) gapPlan52.degree (gapPlan52.weight+gapPlan52.s*(gapPlan52.upper-1048574)) (gapPlan52.s*(gapPlan52high.gap-1)) 1 (gapPlan52.price 1) 16140639003019983 gapPlan52_wit1=true := by decide +kernel
def gapPlan52_wit2 : B6407IntFarkas.CapWitness := ⟨true,88,1668494132,320,1286,431525,935585378,3577870006,0,0⟩
theorem gapPlan52_allow2 : Binary6407NativeCaps.allowance (gapPlan52.m-gapPlan52.tilt) gapPlan52.degree (gapPlan52.weight+gapPlan52.s*(gapPlan52.upper-1048574)) (gapPlan52.s*(gapPlan52high.gap-1)) 2 (gapPlan52.price 2) 32281278006039966 gapPlan52_wit2=true := by decide +kernel
def gapPlan53 : Plan := ⟨5404742,5404773,20972,3021,1145,784,9035936115,24130546⟩
theorem gapPlan53_q1 : Ticket gapPlan53 1 3285467327498208112 ⟨5455672506442764,3900012892416,1300004297472,0⟩ ⟨5459947962729420,0,0,0⟩ := by decide +kernel
theorem gapPlan53_q2 : Ticket gapPlan53 2 6570934654996416224 ⟨10911344786765616,7800025630464,2600008543488,0⟩ ⟨10919895699441840,0,0,0⟩ := by decide +kernel
theorem gapPlan53_deg : gapPlan53.degree ≤ 13374 := by decide +kernel
def gapPlan53high : Plan := ⟨5404742,5404773,21722,1154,420,290,3450846377,9058096⟩
theorem gapPlan53high_q1 : Ticket gapPlan53high 1 464258048553075868 ⟨292983661468068,686785851810,228928617270,0⟩ ⟨293208348917028,477049627170,159016542390,0⟩ := by decide +kernel
theorem gapPlan53high_q2 : Ticket gapPlan53high 2 928516097106151736 ⟨585967290586860,1373571628794,457857209598,0⟩ ⟨586416665484780,954099179514,318033059838,0⟩ := by decide +kernel
def gapPlan53_wit1 : B6407IntFarkas.CapWitness := ⟨true,140,1402365543,640,866,431945,1476312165,1402419039,0,0⟩
theorem gapPlan53_allow1 : Binary6407NativeCaps.allowance (gapPlan53.m-gapPlan53.tilt) gapPlan53.degree (gapPlan53.weight+gapPlan53.s*(gapPlan53.upper-1048574)) (gapPlan53.s*(gapPlan53high.gap-1)) 1 (gapPlan53.price 1) 35731951446924132 gapPlan53_wit1=true := by decide +kernel
def gapPlan53_wit2 : B6407IntFarkas.CapWitness := ⟨true,140,1402365543,640,866,431945,1476312165,2804838078,0,0⟩
theorem gapPlan53_allow2 : Binary6407NativeCaps.allowance (gapPlan53.m-gapPlan53.tilt) gapPlan53.degree (gapPlan53.weight+gapPlan53.s*(gapPlan53.upper-1048574)) (gapPlan53.s*(gapPlan53high.gap-1)) 2 (gapPlan53.price 2) 71463902893848264 gapPlan53_wit2=true := by decide +kernel
def gapPlan54 : Plan := ⟨5404774,5404802,20972,1665,693,460,4983110299,17562709⟩
theorem gapPlan54_q1 : Ticket gapPlan54 1 1363926089842339613 ⟨1262474369674716,882082586916,294027528972,0⟩ ⟨1263229307056476,90980475876,30326825292,0⟩ := by decide +kernel
theorem gapPlan54_q2 : Ticket gapPlan54 2 2727852179684679226 ⟨2524948667458248,1764165125556,588055041852,0⟩ ⟨2526458542221768,181960903476,60653634492,0⟩ := by decide +kernel
theorem gapPlan54_deg : gapPlan54.degree ≤ 13374 := by decide +kernel
def gapPlan54high : Plan := ⟨5404774,5404802,21722,1069,380,265,3196261047,10283083⟩
theorem gapPlan54high_q1 : Ticket gapPlan54high 1 484044101649501019 ⟨282250231779360,211856698152,70618899384,0⟩ ⟨282425287823520,51138955512,17046318504,0⟩ := by decide +kernel
theorem gapPlan54high_q2 : Ticket gapPlan54high 2 968088203299002038 ⟨564500436107724,423713376378,141237792126,0⟩ ⟨564850548196044,102277891098,34092630366,0⟩ := by decide +kernel
def gapPlan54_wit1 : B6407IntFarkas.CapWitness := ⟨true,85,1600389120,320,1330,431481,905275882,1851339712,0,0⟩
theorem gapPlan54_allow1 : Binary6407NativeCaps.allowance (gapPlan54.m-gapPlan54.tilt) gapPlan54.degree (gapPlan54.weight+gapPlan54.s*(gapPlan54.upper-1048574)) (gapPlan54.s*(gapPlan54high.gap-1)) 1 (gapPlan54.price 1) 15945898350498981 gapPlan54_wit1=true := by decide +kernel
def gapPlan54_wit2 : B6407IntFarkas.CapWitness := ⟨true,85,1600389120,320,1330,431481,905275882,3702679424,0,0⟩
theorem gapPlan54_allow2 : Binary6407NativeCaps.allowance (gapPlan54.m-gapPlan54.tilt) gapPlan54.degree (gapPlan54.weight+gapPlan54.s*(gapPlan54.upper-1048574)) (gapPlan54.s*(gapPlan54high.gap-1)) 2 (gapPlan54.price 2) 31891796700997962 gapPlan54_wit2=true := by decide +kernel
def gapPlan55 : Plan := ⟨5404803,5404828,20972,2014,858,565,6028537747,15543013⟩
theorem gapPlan55_q1 : Ticket gapPlan55 1 1474079135054619150 ⟨1653950487473232,1413348159150,471116053050,0⟩ ⟨1655340249872892,0,0,0⟩ := by decide +kernel
theorem gapPlan55_q2 : Ticket gapPlan55 2 2948158270109238300 ⟨3307900868520264,2826696231414,942232077138,0⟩ ⟨3310680393377508,0,0,0⟩ := by decide +kernel
theorem gapPlan55_deg : gapPlan55.degree ≤ 13374 := by decide +kernel
def gapPlan55high : Plan := ⟨5404803,5404828,21722,1483,528,368,4434133243,7374984⟩
theorem gapPlan55high_q1 : Ticket gapPlan55high 1 482615152017061717 ⟨389909705557716,438862884480,146287628160,0⟩ ⟨390378245251956,8859273120,2953091040,0⟩ := by decide +kernel
theorem gapPlan55high_q2 : Ticket gapPlan55high 2 965230304034123434 ⟨779819358235092,877725711972,292575237324,0⟩ ⟨780756437623572,17718489252,5906163084,0⟩ := by decide +kernel
def gapPlan55_wit1 : B6407IntFarkas.CapWitness := ⟨true,105,976617472,640,1126,431685,1113782511,1502030332,0,0⟩
theorem gapPlan55_allow1 : Binary6407NativeCaps.allowance (gapPlan55.m-gapPlan55.tilt) gapPlan55.degree (gapPlan55.weight+gapPlan55.s*(gapPlan55.upper-1048574)) (gapPlan55.s*(gapPlan55high.gap-1)) 1 (gapPlan55.price 1) 17374847982938283 gapPlan55_wit1=true := by decide +kernel
def gapPlan55_wit2 : B6407IntFarkas.CapWitness := ⟨true,105,976617472,640,1126,431685,1113782511,3004060664,0,0⟩
theorem gapPlan55_allow2 : Binary6407NativeCaps.allowance (gapPlan55.m-gapPlan55.tilt) gapPlan55.degree (gapPlan55.weight+gapPlan55.s*(gapPlan55.upper-1048574)) (gapPlan55.s*(gapPlan55high.gap-1)) 2 (gapPlan55.price 2) 34749695965876566 gapPlan55_wit2=true := by decide +kernel
def gapPlan56 : Plan := ⟨5404829,5404851,20972,1525,625,417,4563619000,21103467⟩
theorem gapPlan56_q1 : Ticket gapPlan56 1 1491619153483482504 ⟨1262874675388740,827911383030,275970461010,0⟩ ⟨1263447318736260,235353496230,78451165410,0⟩ := by decide +kernel
theorem gapPlan56_q2 : Ticket gapPlan56 2 2983238306966965008 ⟨2525749290930768,1655822728044,551940909348,0⟩ ⟨2526894577625808,470706954444,156902318148,0⟩ := by decide +kernel
theorem gapPlan56_deg : gapPlan56.degree ≤ 13374 := by decide +kernel
def gapPlan56high : Plan := ⟨5404829,5404851,21722,1169,443,303,3496690176,9161549⟩
theorem gapPlan56high_q1 : Ticket gapPlan56high 1 482656216744327884 ⟨310007451961152,228636816120,76212272040,0⟩ ⟨310252720371312,0,0,0⟩ := by decide +kernel
theorem gapPlan56high_q2 : Ticket gapPlan56high 2 965312433488655768 ⟨620014870079844,457273608390,152424536130,0⟩ ⟨620505406916064,0,0,0⟩ := by decide +kernel
def gapPlan56_wit1 : B6407IntFarkas.CapWitness := ⟨true,76,1457258496,320,1481,431330,819415296,2067730068,0,0⟩
theorem gapPlan56_allow1 : Binary6407NativeCaps.allowance (gapPlan56.m-gapPlan56.tilt) gapPlan56.degree (gapPlan56.weight+gapPlan56.s*(gapPlan56.upper-1048574)) (gapPlan56.s*(gapPlan56high.gap-1)) 1 (gapPlan56.price 1) 17333783255672116 gapPlan56_wit1=true := by decide +kernel
def gapPlan56_wit2 : B6407IntFarkas.CapWitness := ⟨true,76,1457258496,320,1481,431330,819415296,4135460136,0,0⟩
theorem gapPlan56_allow2 : Binary6407NativeCaps.allowance (gapPlan56.m-gapPlan56.tilt) gapPlan56.degree (gapPlan56.weight+gapPlan56.s*(gapPlan56.upper-1048574)) (gapPlan56.s*(gapPlan56high.gap-1)) 2 (gapPlan56.price 2) 34667566511344232 gapPlan56_wit2=true := by decide +kernel
def gapPlan57 : Plan := ⟨5404852,5404872,20972,1900,757,510,5684771119,19014762⟩
theorem gapPlan57_q1 : Ticket gapPlan57 1 1657662309107831742 ⟨1742023685826660,1029998572218,343332857406,0⟩ ⟨1743148872358728,0,0,0⟩ := by decide +kernel
theorem gapPlan57_q2 : Ticket gapPlan57 2 3315324618215663484 ⟨3484047280029228,2059997092758,686665697586,0⟩ ⟨3486297653127816,0,0,0⟩ := by decide +kernel
theorem gapPlan57_deg : gapPlan57.degree ≤ 13374 := by decide +kernel
def gapPlan57high : Plan := ⟨5404852,5404872,21722,1182,416,291,3533884865,9272882⟩
theorem gapPlan57high_q1 : Ticket gapPlan57high 1 481184952351713896 ⟨309739172991876,247927056336,82642352112,0⟩ ⟨309973934775876,34322900976,11440966992,0⟩ := by decide +kernel
theorem gapPlan57high_q2 : Ticket gapPlan57high 2 962369904703427792 ⟨619478312576628,495854086932,165284695644,0⟩ ⟨619947836144628,68645776212,22881925404,0⟩ := by decide +kernel
def gapPlan57_wit1 : B6407IntFarkas.CapWitness := ⟨true,93,1796472832,320,1220,431591,986104189,1796507097,0,0⟩
theorem gapPlan57_allow1 : Binary6407NativeCaps.allowance (gapPlan57.m-gapPlan57.tilt) gapPlan57.degree (gapPlan57.weight+gapPlan57.s*(gapPlan57.upper-1048574)) (gapPlan57.s*(gapPlan57high.gap-1)) 1 (gapPlan57.price 1) 18805047648286104 gapPlan57_wit1=true := by decide +kernel
def gapPlan57_wit2 : B6407IntFarkas.CapWitness := ⟨true,93,1796472832,320,1220,431591,986104189,3593014194,0,0⟩
theorem gapPlan57_allow2 : Binary6407NativeCaps.allowance (gapPlan57.m-gapPlan57.tilt) gapPlan57.degree (gapPlan57.weight+gapPlan57.s*(gapPlan57.upper-1048574)) (gapPlan57.s*(gapPlan57high.gap-1)) 2 (gapPlan57.price 2) 37610095296572208 gapPlan57_wit2=true := by decide +kernel
def gapPlan58 : Plan := ⟨5404873,5404891,20972,1964,769,521,5875575780,21141737⟩
theorem gapPlan58_q1 : Ticket gapPlan58 1 1892747860622740635 ⟨2052095948392896,1290254290794,430084763598,0⟩ ⟨2053274795802336,116797810554,38932603518,0⟩ := by decide +kernel
theorem gapPlan58_q2 : Ticket gapPlan58 2 3785495721245481270 ⟨4104191799712428,2580508522962,860169507654,0⟩ ⟨4106549494531308,233595562482,77865187494,0⟩ := by decide +kernel
theorem gapPlan58_deg : gapPlan58.degree ≤ 13374 := by decide +kernel
def gapPlan58high : Plan := ⟨5404873,5404891,21722,1168,412,288,3492071839,9330836⟩
theorem gapPlan58high_q1 : Ticket gapPlan58high 1 478764536415441477 ⟨304654769293404,245265059862,81755019954,0⟩ ⟨304881707325564,38373820902,12791273634,0⟩ := by decide +kernel
theorem gapPlan58high_q2 : Ticket gapPlan58high 2 957529072830882954 ⟨609309505932228,490530094398,163510031466,0⟩ ⟨609763381996548,76747616478,25582538826,0⟩ := by decide +kernel
def gapPlan58_wit1 : B6407IntFarkas.CapWitness := ⟨true,94,1845074330,320,1208,431603,1001274876,1845109522,0,0⟩
theorem gapPlan58_allow1 : Binary6407NativeCaps.allowance (gapPlan58.m-gapPlan58.tilt) gapPlan58.degree (gapPlan58.weight+gapPlan58.s*(gapPlan58.upper-1048574)) (gapPlan58.s*(gapPlan58high.gap-1)) 1 (gapPlan58.price 1) 21225463584558523 gapPlan58_wit1=true := by decide +kernel
def gapPlan58_wit2 : B6407IntFarkas.CapWitness := ⟨true,94,1845074330,320,1208,431603,1001274876,3690219044,0,0⟩
theorem gapPlan58_allow2 : Binary6407NativeCaps.allowance (gapPlan58.m-gapPlan58.tilt) gapPlan58.degree (gapPlan58.weight+gapPlan58.s*(gapPlan58.upper-1048574)) (gapPlan58.s*(gapPlan58high.gap-1)) 2 (gapPlan58.price 2) 42450927169117046 gapPlan58_wit2=true := by decide +kernel
def gapPlan59 : Plan := ⟨5404892,5404908,20972,1645,688,456,4923370915,17435786⟩
theorem gapPlan59_q1 : Ticket gapPlan59 1 1340227752738535888 ⟨1226368534561044,745087901328,248362633776,0⟩ ⟨1227115523030772,0,0,0⟩ := by decide +kernel
theorem gapPlan59_q2 : Ticket gapPlan59 2 2680455505477071776 ⟨2452736998778604,1490175761832,496725253944,0⟩ ⟨2454230975745276,0,0,0⟩ := by decide +kernel
theorem gapPlan59_deg : gapPlan59.degree ≤ 13374 := by decide +kernel
def gapPlan59high : Plan := ⟨5404892,5404908,21722,1145,399,280,3423046819,9667459⟩
theorem gapPlan59high_q1 : Ticket gapPlan59high 1 484270075520638898 ⟨301616230392720,190464383430,63488127810,0⟩ ⟨301828170893100,0,0,0⟩ := by decide +kernel
theorem gapPlan59high_q2 : Ticket gapPlan59high 2 968540151041277796 ⟨603232429582476,380928748014,126976249338,0⟩ ⟨603656310595800,0,0,0⟩ := by decide +kernel
def gapPlan59_wit1 : B6407IntFarkas.CapWitness := ⟨true,85,1584083764,320,1330,431481,898941573,1851339712,0,0⟩
theorem gapPlan59_allow1 : Binary6407NativeCaps.allowance (gapPlan59.m-gapPlan59.tilt) gapPlan59.degree (gapPlan59.weight+gapPlan59.s*(gapPlan59.upper-1048574)) (gapPlan59.s*(gapPlan59high.gap-1)) 1 (gapPlan59.price 1) 15719924479361102 gapPlan59_wit1=true := by decide +kernel
def gapPlan59_wit2 : B6407IntFarkas.CapWitness := ⟨true,85,1584083764,320,1330,431481,898941573,3702679424,0,0⟩
theorem gapPlan59_allow2 : Binary6407NativeCaps.allowance (gapPlan59.m-gapPlan59.tilt) gapPlan59.degree (gapPlan59.weight+gapPlan59.s*(gapPlan59.upper-1048574)) (gapPlan59.s*(gapPlan59high.gap-1)) 2 (gapPlan59.price 2) 31439848958722204 gapPlan59_wit2=true := by decide +kernel
def gapPlan60 : Plan := ⟨5404909,5404923,20972,1801,730,489,5389146280,18373145⟩
theorem gapPlan60_q1 : Ticket gapPlan60 1 1528045767424996982 ⟨1525202438782272,916567645158,305522548386,0⟩ ⟨1526165506544700,0,0,0⟩ := by decide +kernel
theorem gapPlan60_q2 : Ticket gapPlan60 2 3056091534849993964 ⟨3050404794543192,1833135242688,611045080896,0⟩ ⟨3052330930099800,0,0,0⟩ := by decide +kernel
theorem gapPlan60_deg : gapPlan60.degree ≤ 13374 := by decide +kernel
def gapPlan60high : Plan := ⟨5404909,5404923,21722,1025,360,252,3064443111,10733231⟩
theorem gapPlan60high_q1 : Ticket gapPlan60high 1 482448257869885528 ⟨269325065967648,162891015984,54297005328,0⟩ ⟨269477801969568,24043199184,8014399728,0⟩ := by decide +kernel
theorem gapPlan60high_q2 : Ticket gapPlan60high 2 964896515739771056 ⟨538650106840164,325782017352,108594005784,0⟩ ⟨538955578844004,48086383752,16028794584,0⟩ := by decide +kernel
def gapPlan60_wit1 : B6407IntFarkas.CapWitness := ⟨true,90,1713845044,320,1259,431552,951993470,1749617750,0,0⟩
theorem gapPlan60_allow1 : Binary6407NativeCaps.allowance (gapPlan60.m-gapPlan60.tilt) gapPlan60.degree (gapPlan60.weight+gapPlan60.s*(gapPlan60.upper-1048574)) (gapPlan60.s*(gapPlan60high.gap-1)) 1 (gapPlan60.price 1) 17541742130114472 gapPlan60_wit1=true := by decide +kernel
def gapPlan60_wit2 : B6407IntFarkas.CapWitness := ⟨true,90,1713845044,320,1259,431552,951993470,3499235500,0,0⟩
theorem gapPlan60_allow2 : Binary6407NativeCaps.allowance (gapPlan60.m-gapPlan60.tilt) gapPlan60.degree (gapPlan60.weight+gapPlan60.s*(gapPlan60.upper-1048574)) (gapPlan60.s*(gapPlan60high.gap-1)) 2 (gapPlan60.price 2) 35083484260228944 gapPlan60_wit2=true := by decide +kernel
def gapPlan61 : Plan := ⟨5404924,5404937,20972,2534,983,668,7580320603,20625905⟩
theorem gapPlan61_q1 : Ticket gapPlan61 1 2375527918797130070 ⟨3317886645586932,2483461011150,827820337050,0⟩ ⟨3320400438661332,2326367790,775455930,0⟩ := by decide +kernel
theorem gapPlan61_q2 : Ticket gapPlan61 2 4751055837594260140 ⟨6635773130292624,4966921907100,1655640635700,0⟩ ⟨6640800716441424,4652620380,1550873460,0⟩ := by decide +kernel
theorem gapPlan61_deg : gapPlan61.degree ≤ 13374 := by decide +kernel
def gapPlan61high : Plan := ⟨5404924,5404937,21722,1296,461,321,3874907468,8291528⟩
theorem gapPlan61high_q1 : Ticket gapPlan61high 1 473679879902212702 ⟨334631587012284,551263657248,183754552416,0⟩ ⟨334943919861084,265060538928,88353512976,0⟩ := by decide +kernel
theorem gapPlan61high_q2 : Ticket gapPlan61high 2 947359759804425404 ⟨669263133659724,1102527249498,367509083166,0⟩ ⟨669887799357324,530121012858,176707004286,0⟩ := by decide +kernel
def gapPlan61_wit1 : B6407IntFarkas.CapWitness := ⟨true,120,1186254029,640,997,431814,1271686031,1315828225,0,0⟩
theorem gapPlan61_allow1 : Binary6407NativeCaps.allowance (gapPlan61.m-gapPlan61.tilt) gapPlan61.degree (gapPlan61.weight+gapPlan61.s*(gapPlan61.upper-1048574)) (gapPlan61.s*(gapPlan61high.gap-1)) 1 (gapPlan61.price 1) 26310120097787298 gapPlan61_wit1=true := by decide +kernel
def gapPlan61_wit2 : B6407IntFarkas.CapWitness := ⟨true,120,1186254029,640,997,431814,1271686031,2631656450,0,0⟩
theorem gapPlan61_allow2 : Binary6407NativeCaps.allowance (gapPlan61.m-gapPlan61.tilt) gapPlan61.degree (gapPlan61.weight+gapPlan61.s*(gapPlan61.upper-1048574)) (gapPlan61.s*(gapPlan61high.gap-1)) 2 (gapPlan61.price 2) 52620240195574596 gapPlan61_wit2=true := by decide +kernel
def gapPlan62 : Plan := ⟨5404938,5404949,20972,1898,789,524,5680328875,16153078⟩
theorem gapPlan62_q1 : Ticket gapPlan62 1 1429911012690154106 ⟨1507981475802492,1093530729942,364510243314,0⟩ ⟨1509149627195064,0,0,0⟩ := by decide +kernel
theorem gapPlan62_q2 : Ticket gapPlan62 2 2859822025380308212 ⟨3015962858237436,2187061395318,729020465106,0⟩ ⟨3018299161065624,0,0,0⟩ := by decide +kernel
theorem gapPlan62_deg : gapPlan62.degree ≤ 13374 := by decide +kernel
def gapPlan62high : Plan := ⟨5404938,5404949,21722,1346,473,331,4024137266,8180078⟩
theorem gapPlan62high_q1 : Ticket gapPlan62high 1 483350860054658835 ⟨354081463666668,340622635104,113540878368,0⟩ ⟨354427844321388,26095117824,8698372608,0⟩ := by decide +kernel
theorem gapPlan62high_q2 : Ticket gapPlan62high 2 966701720109317670 ⟨708162884040084,681245230230,227081743410,0⟩ ⟨708855645349524,52190195670,17396731890,0⟩ := by decide +kernel
def gapPlan62_wit1 : B6407IntFarkas.CapWitness := ⟨true,97,911736832,640,1212,431599,1026614449,1624645053,0,0⟩
theorem gapPlan62_allow1 : Binary6407NativeCaps.allowance (gapPlan62.m-gapPlan62.tilt) gapPlan62.degree (gapPlan62.weight+gapPlan62.s*(gapPlan62.upper-1048574)) (gapPlan62.s*(gapPlan62high.gap-1)) 1 (gapPlan62.price 1) 16639139945341165 gapPlan62_wit1=true := by decide +kernel
def gapPlan62_wit2 : B6407IntFarkas.CapWitness := ⟨true,97,911736832,640,1212,431599,1026614449,3249290106,0,0⟩
theorem gapPlan62_allow2 : Binary6407NativeCaps.allowance (gapPlan62.m-gapPlan62.tilt) gapPlan62.degree (gapPlan62.weight+gapPlan62.s*(gapPlan62.upper-1048574)) (gapPlan62.s*(gapPlan62high.gap-1)) 2 (gapPlan62.price 2) 33278279890682330 gapPlan62_wit2=true := by decide +kernel
def gapPlan63 : Plan := ⟨5404950,5404960,20972,1999,829,551,5982499171,16334677⟩
theorem gapPlan63_q1 : Ticket gapPlan63 1 1521607334301608554 ⟨1689563073345156,1294348657014,431449552338,0⟩ ⟨1690910567969280,0,0,0⟩ := by decide +kernel
theorem gapPlan63_q2 : Ticket gapPlan63 2 3043214668603217108 ⟨3379126043242488,2588697238392,862899079464,0⟩ ⟨3381821032541160,0,0,0⟩ := by decide +kernel
theorem gapPlan63_deg : gapPlan63.degree ≤ 13374 := by decide +kernel
def gapPlan63high : Plan := ⟨5404950,5404960,21722,650,284,185,1946058189,15630920⟩
theorem gapPlan63high_q1 : Ticket gapPlan63high 1 482334833264794124 ⟨175351636594164,151882415676,50627471892,0⟩ ⟨175398179049204,100960072236,33653357412,0⟩ := by decide +kernel
theorem gapPlan63high_q2 : Ticket gapPlan63high 2 964669666529588248 ⟨350703261969564,303764821776,101254940592,0⟩ ⟨350796346879644,201920134896,67306711632,0⟩ := by decide +kernel
def gapPlan63_wit1 : B6407IntFarkas.CapWitness := ⟨true,102,959394612,640,1157,431654,1077138076,1545778789,0,0⟩
theorem gapPlan63_allow1 : Binary6407NativeCaps.allowance (gapPlan63.m-gapPlan63.tilt) gapPlan63.degree (gapPlan63.weight+gapPlan63.s*(gapPlan63.upper-1048574)) (gapPlan63.s*(gapPlan63high.gap-1)) 1 (gapPlan63.price 1) 17655166735205876 gapPlan63_wit1=true := by decide +kernel
def gapPlan63_wit2 : B6407IntFarkas.CapWitness := ⟨true,102,959394612,640,1157,431654,1077138076,3091557578,0,0⟩
theorem gapPlan63_allow2 : Binary6407NativeCaps.allowance (gapPlan63.m-gapPlan63.tilt) gapPlan63.degree (gapPlan63.weight+gapPlan63.s*(gapPlan63.upper-1048574)) (gapPlan63.s*(gapPlan63high.gap-1)) 2 (gapPlan63.price 2) 35310333470411752 gapPlan63_wit2=true := by decide +kernel
def gapPlan64 : Plan := ⟨5404961,5404970,20972,2046,844,562,6122940019,16500876⟩
theorem gapPlan64_q1 : Ticket gapPlan64 1 1570045057418306650 ⟨1783263305244276,1337655645738,445885215246,0⟩ ⟨1784727096393624,0,0,0⟩ := by decide +kernel
theorem gapPlan64_q2 : Ticket gapPlan64 2 3140090114836613300 ⟨3566526502403244,2675311214202,891770404734,0⟩ ⟨3569454084753456,0,0,0⟩ := by decide +kernel
theorem gapPlan64_deg : gapPlan64.degree ≤ 13374 := by decide +kernel
def gapPlan64high : Plan := ⟨5404961,5404970,21722,1375,534,361,4113335223,7700796⟩
theorem gapPlan64high_q1 : Ticket gapPlan64high 1 481840971762704710 ⟨364820980763928,1112248079514,370749359838,0⟩ ⟨365222401066968,717029091594,239009697198,0⟩ := by decide +kernel
theorem gapPlan64high_q2 : Ticket gapPlan64high 2 963681943525409420 ⟨729641914144392,2224496016792,741498672264,0⟩ ⟨730444754750472,1434058040952,478019346984,0⟩ := by decide +kernel
def gapPlan64_wit1 : B6407IntFarkas.CapWitness := ⟨true,103,979972916,640,1146,431665,1096105511,1530915531,0,0⟩
theorem gapPlan64_allow1 : Binary6407NativeCaps.allowance (gapPlan64.m-gapPlan64.tilt) gapPlan64.degree (gapPlan64.weight+gapPlan64.s*(gapPlan64.upper-1048574)) (gapPlan64.s*(gapPlan64high.gap-1)) 1 (gapPlan64.price 1) 18149028237295290 gapPlan64_wit1=true := by decide +kernel
def gapPlan64_wit2 : B6407IntFarkas.CapWitness := ⟨true,103,979972916,640,1146,431665,1096105511,3061831062,0,0⟩
theorem gapPlan64_allow2 : Binary6407NativeCaps.allowance (gapPlan64.m-gapPlan64.tilt) gapPlan64.degree (gapPlan64.weight+gapPlan64.s*(gapPlan64.upper-1048574)) (gapPlan64.s*(gapPlan64high.gap-1)) 2 (gapPlan64.price 2) 36298056474590580 gapPlan64_wit2=true := by decide +kernel
def gapPlan65 : Plan := ⟨5404971,5404979,20972,1664,693,460,4980066107,17642793⟩
theorem gapPlan65_q1 : Ticket gapPlan65 1 1369596959090623166 ⟨1267087145299512,738275772060,246091924020,0⟩ ⟨1267876003298832,0,0,0⟩ := by decide +kernel
theorem gapPlan65_q2 : Ticket gapPlan65 2 2739193918181246332 ⟨2534174218772724,1476551504214,492183834738,0⟩ ⟨2535751934797968,0,0,0⟩ := by decide +kernel
theorem gapPlan65_deg : gapPlan65.degree ≤ 13374 := by decide +kernel
def gapPlan65high : Plan := ⟨5404971,5404979,21722,1179,424,294,3525293837,9280760⟩
theorem gapPlan65high_q1 : Ticket gapPlan65high 1 483971608997456967 ⟨311572359080868,635213579004,211737859668,0⟩ ⟨311809599591108,415889551404,138629850468,0⟩ := by decide +kernel
theorem gapPlan65high_q2 : Ticket gapPlan65high 2 967943217994913934 ⟨623144684585412,1270427090580,423475696860,0⟩ ⟨623619165605892,831779035380,277259678460,0⟩ := by decide +kernel
def gapPlan65_wit1 : B6407IntFarkas.CapWitness := ⟨true,85,1599812404,320,1330,431481,905275882,1851339712,0,0⟩
theorem gapPlan65_allow1 : Binary6407NativeCaps.allowance (gapPlan65.m-gapPlan65.tilt) gapPlan65.degree (gapPlan65.weight+gapPlan65.s*(gapPlan65.upper-1048574)) (gapPlan65.s*(gapPlan65high.gap-1)) 1 (gapPlan65.price 1) 16018391002543033 gapPlan65_wit1=true := by decide +kernel
def gapPlan65_wit2 : B6407IntFarkas.CapWitness := ⟨true,85,1599812404,320,1330,431481,905275882,3702679424,0,0⟩
theorem gapPlan65_allow2 : Binary6407NativeCaps.allowance (gapPlan65.m-gapPlan65.tilt) gapPlan65.degree (gapPlan65.weight+gapPlan65.s*(gapPlan65.upper-1048574)) (gapPlan65.s*(gapPlan65high.gap-1)) 2 (gapPlan65.price 2) 32036782005086066 gapPlan65_wit2=true := by decide +kernel
def gapPlan66 : Plan := ⟨5404980,5404987,20972,2281,884,601,6823421848,20938820⟩
theorem gapPlan66_q1 : Ticket gapPlan66 1 2169352767769767963 ⟨2727887359359828,1671396225534,557132075178,0⟩ ⟨2729809607717472,0,0,0⟩ := by decide +kernel
theorem gapPlan66_q2 : Ticket gapPlan66 2 4338705535539535926 ⟨5455774588425588,3342792374982,1114264124994,0⟩ ⟨5459619085191600,0,0,0⟩ := by decide +kernel
theorem gapPlan66_deg : gapPlan66.degree ≤ 13374 := by decide +kernel
def gapPlan66high : Plan := ⟨5404980,5404987,21722,1195,418,293,3572586370,9090621⟩
theorem gapPlan66high_q1 : Ticket gapPlan66high 1 475912744511455125 ⟨309479341141344,213017318370,71005772790,0⟩ ⟨309724340436564,0,0,0⟩ := by decide +kernel
theorem gapPlan66high_q2 : Ticket gapPlan66high 2 951825489022910250 ⟨618958648234224,426034614348,142011538116,0⟩ ⟨619448646839592,0,0,0⟩ := by decide +kernel
def gapPlan66_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1067424154,640,1098,431713,1146631119,1460690048,0,0⟩
theorem gapPlan66_allow1 : Binary6407NativeCaps.allowance (gapPlan66.m-gapPlan66.tilt) gapPlan66.degree (gapPlan66.weight+gapPlan66.s*(gapPlan66.upper-1048574)) (gapPlan66.s*(gapPlan66high.gap-1)) 1 (gapPlan66.price 1) 24077255488544875 gapPlan66_wit1=true := by decide +kernel
def gapPlan66_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1067424154,640,1098,431713,1146631119,2921380096,0,0⟩
theorem gapPlan66_allow2 : Binary6407NativeCaps.allowance (gapPlan66.m-gapPlan66.tilt) gapPlan66.degree (gapPlan66.weight+gapPlan66.s*(gapPlan66.upper-1048574)) (gapPlan66.s*(gapPlan66high.gap-1)) 2 (gapPlan66.price 2) 48154510977089750 gapPlan66_wit2=true := by decide +kernel
def gapPlan67 : Plan := ⟨5404988,5404994,20972,1694,689,461,5069051077,18601762⟩
theorem gapPlan67_q1 : Ticket gapPlan67 1 1456784461967936298 ⟨1368445114725516,780399937404,260133312468,0⟩ ⟨1369239890514180,0,0,0⟩ := by decide +kernel
theorem gapPlan67_q2 : Ticket gapPlan67 2 2913568923935872596 ⟨2736890155878468,1560799834722,520266611574,0⟩ ⟨2738479707482520,0,0,0⟩ := by decide +kernel
theorem gapPlan67_deg : gapPlan67.degree ≤ 13374 := by decide +kernel
def gapPlan67high : Plan := ⟨5404988,5404994,21722,1356,529,356,4056486591,7818495⟩
theorem gapPlan67high_q1 : Ticket gapPlan67high 1 483197834055736602 ⟨361019994289368,1711571001444,570523667148,0⟩ ⟨361406423941368,1330965447444,443655149148,0⟩ := by decide +kernel
theorem gapPlan67high_q2 : Ticket gapPlan67high 2 966395668111473204 ⟨722039942395068,3423141786042,1141047262014,0⟩ ⟨722812801699068,2661930678042,887310226014,0⟩ := by decide +kernel
def gapPlan67_wit1 : B6407IntFarkas.CapWitness := ⟨true,85,1614125466,320,1330,431481,900208435,1851339712,0,0⟩
theorem gapPlan67_allow1 : Binary6407NativeCaps.allowance (gapPlan67.m-gapPlan67.tilt) gapPlan67.degree (gapPlan67.weight+gapPlan67.s*(gapPlan67.upper-1048574)) (gapPlan67.s*(gapPlan67high.gap-1)) 1 (gapPlan67.price 1) 16792165944263398 gapPlan67_wit1=true := by decide +kernel
def gapPlan67_wit2 : B6407IntFarkas.CapWitness := ⟨true,85,1614125466,320,1330,431481,900208435,3702679424,0,0⟩
theorem gapPlan67_allow2 : Binary6407NativeCaps.allowance (gapPlan67.m-gapPlan67.tilt) gapPlan67.degree (gapPlan67.weight+gapPlan67.s*(gapPlan67.upper-1048574)) (gapPlan67.s*(gapPlan67high.gap-1)) 2 (gapPlan67.price 2) 33584331888526796 gapPlan67_wit2=true := by decide +kernel
def gapPlan68 : Plan := ⟨5404995,5405000,20972,1433,601,398,4288916467,20720798⟩
theorem gapPlan68_q1 : Ticket gapPlan68 1 1388436916382470552 ⟨1107465326913948,492820700796,164273566932,0⟩ ⟨1107961498627284,0,0,0⟩ := by decide +kernel
theorem gapPlan68_q2 : Ticket gapPlan68 2 2776873832764941104 ⟨2214930600376848,985641378876,328547126292,0⟩ ⟨2215922943818664,0,0,0⟩ := by decide +kernel
theorem gapPlan68_deg : gapPlan68.degree ≤ 13374 := by decide +kernel
def gapPlan68high : Plan := ⟨5404995,5405000,21722,1166,478,316,3489179615,8939205⟩
theorem gapPlan68high_q1 : Ticket gapPlan68high 1 483601020852940930 ⟨312700470612672,1741806915210,580602305070,0⟩ ⟨312956266276992,1479453708330,493151236110,0⟩ := by decide +kernel
theorem gapPlan68high_q2 : Ticket gapPlan68high 2 967202041705881860 ⟨625400906239632,3483613636812,1161204545604,0⟩ ⟨625912497568272,2958907223052,986302407684,0⟩ := by decide +kernel
def gapPlan68_wit1 : B6407IntFarkas.CapWitness := ⟨true,74,1381394023,320,1519,431292,789069297,2122869536,0,0⟩
theorem gapPlan68_allow1 : Binary6407NativeCaps.allowance (gapPlan68.m-gapPlan68.tilt) gapPlan68.degree (gapPlan68.weight+gapPlan68.s*(gapPlan68.upper-1048574)) (gapPlan68.s*(gapPlan68high.gap-1)) 1 (gapPlan68.price 1) 16388979147059070 gapPlan68_wit1=true := by decide +kernel
def gapPlan68_wit2 : B6407IntFarkas.CapWitness := ⟨true,74,1381394023,320,1519,431292,789069297,4245739072,0,0⟩
theorem gapPlan68_allow2 : Binary6407NativeCaps.allowance (gapPlan68.m-gapPlan68.tilt) gapPlan68.degree (gapPlan68.weight+gapPlan68.s*(gapPlan68.upper-1048574)) (gapPlan68.s*(gapPlan68high.gap-1)) 2 (gapPlan68.price 2) 32777958294118140 gapPlan68_wit2=true := by decide +kernel
def gapPlan69 : Plan := ⟨5242874,5273575,35000,894,319,222,2705141021,5080233⟩
theorem gapPlan69_q1 : Ticket gapPlan69 1 199999000000000000 ⟨97677483775140,103028441382,34342813794,0⟩ ⟨97780117122180,8486378262,2828792754,0⟩ := by decide +kernel
theorem gapPlan69_q2 : Ticket gapPlan69 2 399998000000000000 ⟨195354948319776,206056863288,68685621096,0⟩ ⟨195560215013856,16972737048,5657579016,0⟩ := by decide +kernel
theorem gapPlan69_deg : gapPlan69.degree ≤ 13374 := by decide +kernel
def gapPlan70 : Plan := ⟨5273576,5301236,35000,910,379,245,2751614039,4715490⟩
theorem gapPlan70_q1 : Ticket gapPlan70 1 199999000000000000 ⟨101237715017724,1507616180676,502538726892,0⟩ ⟨101360769729564,1382000108436,460666702812,0⟩ := by decide +kernel
theorem gapPlan70_q2 : Ticket gapPlan70 2 399998000000000000 ⟨202475408561784,3015232042716,1005077347572,0⟩ ⟨202721517985464,2763999898236,921333299412,0⟩ := by decide +kernel
theorem gapPlan70_deg : gapPlan70.degree ≤ 13374 := by decide +kernel
def gapPlan71 : Plan := ⟨5301237,5326075,35000,766,312,207,2311226350,5650553⟩
theorem gapPlan71_q1 : Ticket gapPlan71 1 199999000000000000 ⟨85005395930928,361363636260,120454545420,0⟩ ⟨85077398996208,287597925540,95865975180,0⟩ := by decide +kernel
theorem gapPlan71_q2 : Ticket gapPlan71 2 399998000000000000 ⟨170010776815932,722727209124,240909069708,0⟩ ⟨170154782946492,575195787684,191731929228,0⟩ := by decide +kernel
theorem gapPlan71_deg : gapPlan71.degree ≤ 13374 := by decide +kernel
def gapPlan72 : Plan := ⟨5326076,5348325,35000,606,259,167,1825400800,7015116⟩
theorem gapPlan72_q1 : Ticket gapPlan72 1 199999000000000000 ⟨67638786698556,737527101768,245842367256,0⟩ ⟨67675815355356,698512240008,232837413336,0⟩ := by decide +kernel
theorem gapPlan72_q2 : Ticket gapPlan72 2 399998000000000000 ⟨135277563754344,1475054098632,491684699544,0⟩ ⟨135351621067944,1397024375112,465674791704,0⟩ := by decide +kernel
theorem gapPlan72_deg : gapPlan72.degree ≤ 13374 := by decide +kernel
def gapPlan73 : Plan := ⟨5348326,5368225,35000,395,190,119,1189276272,1130500⟩
theorem gapPlan73_q1 : Ticket gapPlan73 1 22152565300986393 ⟨4915026889176,12576804030,4192268010,0⟩ ⟨4926745715076,0,0,0⟩ := by decide +kernel
theorem gapPlan73_q2 : Ticket gapPlan73 2 44305130601972786 ⟨9830049429000,25153597440,8384532480,0⟩ ⟨9853487087880,0,0,0⟩ := by decide +kernel
theorem gapPlan73_deg : gapPlan73.degree ≤ 13374 := by decide +kernel
def gapPlan73high : Plan := ⟨5348326,5368225,35300,792,295,202,2378796437,5626106⟩
theorem gapPlan73high_q1 : Ticket gapPlan73high 1 199512644466382876 ⟨86636240557188,222980024610,74326674870,0⟩ ⟨86710163950788,152527542930,50842514310,0⟩ := by decide +kernel
theorem gapPlan73high_q2 : Ticket gapPlan73high 2 399025288932765752 ⟨173272465713120,445960010124,148653336708,0⟩ ⟨173420312500320,305055046764,101685015588,0⟩ := by decide +kernel
def gapPlan73_wit1 : B6407IntFarkas.CapWitness := ⟨true,39,1607886439,80,2788,430023,419922351,3980380380,0,0⟩
theorem gapPlan73_allow1 : Binary6407NativeCaps.allowance (gapPlan73.m-gapPlan73.tilt) gapPlan73.degree (gapPlan73.weight+gapPlan73.s*(gapPlan73.upper-1048574)) (gapPlan73.s*(gapPlan73high.gap-1)) 1 (gapPlan73.price 1) 486355533617124 gapPlan73_wit1=true := by decide +kernel
def gapPlan73_wit2 : B6407IntFarkas.CapWitness := ⟨true,39,1607886439,80,2788,430023,419922351,7960760760,0,0⟩
theorem gapPlan73_allow2 : Binary6407NativeCaps.allowance (gapPlan73.m-gapPlan73.tilt) gapPlan73.degree (gapPlan73.weight+gapPlan73.s*(gapPlan73.upper-1048574)) (gapPlan73.s*(gapPlan73high.gap-1)) 2 (gapPlan73.price 2) 972711067234248 gapPlan73_wit2=true := by decide +kernel
def gapPlan74 : Plan := ⟨5368226,5385973,35000,564,263,167,1694677160,1930513⟩
theorem gapPlan74_q1 : Ticket gapPlan74 1 53323754757286703 ⟨16849077898572,34112098656,11370699552,0⟩ ⟨16882940305548,0,0,0⟩ := by decide +kernel
theorem gapPlan74_q2 : Ticket gapPlan74 2 106647509514573406 ⟨33698147066544,68224180464,22741393488,0⟩ ⟨33765871891728,0,0,0⟩ := by decide +kernel
theorem gapPlan74_deg : gapPlan74.degree ≤ 13374 := by decide +kernel
def gapPlan74high : Plan := ⟨5368226,5385973,35300,884,329,226,2651195781,5020162⟩
theorem gapPlan74high_q1 : Ticket gapPlan74high 1 198883266985701668 ⟨96276882736116,110595908034,36865302678,0⟩ ⟨96379665031956,12463916994,4154638998,0⟩ := by decide +kernel
theorem gapPlan74high_q2 : Ticket gapPlan74high 2 397766533971403336 ⟨192553746290628,221191794882,73730598294,0⟩ ⟨192759310882308,24927812802,8309270934,0⟩ := by decide +kernel
def gapPlan74_wit1 : B6407IntFarkas.CapWitness := ⟨true,52,2268279604,80,2105,430706,569821819,3004060664,0,0⟩
theorem gapPlan74_allow1 : Binary6407NativeCaps.allowance (gapPlan74.m-gapPlan74.tilt) gapPlan74.degree (gapPlan74.weight+gapPlan74.s*(gapPlan74.upper-1048574)) (gapPlan74.s*(gapPlan74high.gap-1)) 1 (gapPlan74.price 1) 1115733014298332 gapPlan74_wit1=true := by decide +kernel
def gapPlan74_wit2 : B6407IntFarkas.CapWitness := ⟨true,52,2268279604,80,2105,430706,569821819,6008121328,0,0⟩
theorem gapPlan74_allow2 : Binary6407NativeCaps.allowance (gapPlan74.m-gapPlan74.tilt) gapPlan74.degree (gapPlan74.weight+gapPlan74.s*(gapPlan74.upper-1048574)) (gapPlan74.s*(gapPlan74high.gap-1)) 2 (gapPlan74.price 2) 2231466028596664 gapPlan74_wit2=true := by decide +kernel
def gapPlan75 : Plan := ⟨5385974,5401750,35000,979,410,271,2934694909,4138492⟩
theorem gapPlan75_q1 : Ticket gapPlan75 1 189970170605097649 ⟨103119759535104,153595171926,51198390642,0⟩ ⟨103279448701020,0,0,0⟩ := by decide +kernel
theorem gapPlan75_q2 : Ticket gapPlan75 2 379940341210195298 ⟨206239494146592,307190308428,102396769476,0⟩ ⟨206558872502040,0,0,0⟩ := by decide +kernel
theorem gapPlan75_deg : gapPlan75.degree ≤ 13374 := by decide +kernel
def gapPlan75high : Plan := ⟨5385974,5401750,35300,712,280,189,2133360961,6036143⟩
theorem gapPlan75high_q1 : Ticket gapPlan75high 1 196365370270565200 ⟨77109966783960,68926443588,22975481196,0⟩ ⟨77166117834360,12672299988,4224099996,0⟩ := by decide +kernel
theorem gapPlan75high_q2 : Ticket gapPlan75high 2 392730740541130400 ⟨154219920791604,137852876160,45950958720,0⟩ ⟨154332222892404,25344588960,8448196320,0⟩ := by decide +kernel
def gapPlan75_wit1 : B6407IntFarkas.CapWitness := ⟨true,82,1887751373,160,1357,431454,871498521,1918255605,0,0⟩
theorem gapPlan75_allow1 : Binary6407NativeCaps.allowance (gapPlan75.m-gapPlan75.tilt) gapPlan75.degree (gapPlan75.weight+gapPlan75.s*(gapPlan75.upper-1048574)) (gapPlan75.s*(gapPlan75high.gap-1)) 1 (gapPlan75.price 1) 3633629729434800 gapPlan75_wit1=true := by decide +kernel
def gapPlan75_wit2 : B6407IntFarkas.CapWitness := ⟨true,82,1887751373,160,1357,431454,871498521,3836511210,0,0⟩
theorem gapPlan75_allow2 : Binary6407NativeCaps.allowance (gapPlan75.m-gapPlan75.tilt) gapPlan75.degree (gapPlan75.weight+gapPlan75.s*(gapPlan75.upper-1048574)) (gapPlan75.s*(gapPlan75high.gap-1)) 2 (gapPlan75.price 2) 7267259458869600 gapPlan75_wit2=true := by decide +kernel
def gapPlan76 : Plan := ⟨5401751,5415776,35000,1060,440,292,3173229471,7029971⟩
theorem gapPlan76_q1 : Ticket gapPlan76 1 347867360405349965 ⟨204478166596008,198205479684,66068493228,0⟩ ⟨204675497147472,0,0,0⟩ := by decide +kernel
theorem gapPlan76_q2 : Ticket gapPlan76 2 695734720810699930 ⟨408956304100644,396410932422,132136977474,0⟩ ⟨409350965221536,0,0,0⟩ := by decide +kernel
theorem gapPlan76_deg : gapPlan76.degree ≤ 13374 := by decide +kernel
def gapPlan76high : Plan := ⟨5401751,5415776,35750,1015,365,253,3035728197,4295147⟩
theorem gapPlan76high_q1 : Ticket gapPlan76high 1 193327991239834635 ⟨106844178300900,224963689374,74987896458,0⟩ ⟨106995451394820,85061495214,28353831738,0⟩ := by decide +kernel
theorem gapPlan76high_q2 : Ticket gapPlan76high 2 386655982479669270 ⟨213688331720088,449927327772,149975775924,0⟩ ⟨213990877907928,170122939452,56707646484,0⟩ := by decide +kernel
def gapPlan76_wit1 : B6407IntFarkas.CapWitness := ⟨true,88,1018953728,320,1286,431525,944659887,1788935003,0,0⟩
theorem gapPlan76_allow1 : Binary6407NativeCaps.allowance (gapPlan76.m-gapPlan76.tilt) gapPlan76.degree (gapPlan76.weight+gapPlan76.s*(gapPlan76.upper-1048574)) (gapPlan76.s*(gapPlan76high.gap-1)) 1 (gapPlan76.price 1) 6671008760165365 gapPlan76_wit1=true := by decide +kernel
def gapPlan76_wit2 : B6407IntFarkas.CapWitness := ⟨true,88,1018953728,320,1286,431525,944659887,3577870006,0,0⟩
theorem gapPlan76_allow2 : Binary6407NativeCaps.allowance (gapPlan76.m-gapPlan76.tilt) gapPlan76.degree (gapPlan76.weight+gapPlan76.s*(gapPlan76.upper-1048574)) (gapPlan76.s*(gapPlan76high.gap-1)) 2 (gapPlan76.price 2) 13342017520330730 gapPlan76_wit2=true := by decide +kernel
def gapPlan77 : Plan := ⟨5415777,5428209,35000,1746,660,452,5217984307,12021880⟩
theorem gapPlan77_q1 : Ticket gapPlan77 1 946564520831560870 ⟨906559498639332,721100359566,240366786522,0⟩ ⟨907400995284048,0,0,0⟩ := by decide +kernel
theorem gapPlan77_q2 : Ticket gapPlan77 2 1893129041663121740 ⟨1813118921857932,1442200661946,480733553982,0⟩ ⟨1814801915185488,0,0,0⟩ := by decide +kernel
theorem gapPlan77_deg : gapPlan77.degree ≤ 13374 := by decide +kernel
def gapPlan77high : Plan := ⟨5415777,5428209,35750,744,308,204,2224758059,5275261⟩
theorem gapPlan77high_q1 : Ticket gapPlan77high 1 183085678829840264 ⟨75468315627792,161287270452,53762423484,0⟩ ⟨75535164591792,91561473252,30520491084,0⟩ := by decide +kernel
theorem gapPlan77high_q2 : Ticket gapPlan77high 2 366171357659680528 ⟨150936616947324,322574510898,107524836966,0⟩ ⟨151070314875324,183122916498,61040972166,0⟩ := by decide +kernel
def gapPlan77_wit1 : B6407IntFarkas.CapWitness := ⟨true,133,810837607,640,908,431903,1402094497,1188173248,0,0⟩
theorem gapPlan77_allow1 : Binary6407NativeCaps.allowance (gapPlan77.m-gapPlan77.tilt) gapPlan77.degree (gapPlan77.weight+gapPlan77.s*(gapPlan77.upper-1048574)) (gapPlan77.s*(gapPlan77high.gap-1)) 1 (gapPlan77.price 1) 16913321170159736 gapPlan77_wit1=true := by decide +kernel
def gapPlan77_wit2 : B6407IntFarkas.CapWitness := ⟨true,133,810837607,640,908,431903,1402094497,2376346496,0,0⟩
theorem gapPlan77_allow2 : Binary6407NativeCaps.allowance (gapPlan77.m-gapPlan77.tilt) gapPlan77.degree (gapPlan77.weight+gapPlan77.s*(gapPlan77.upper-1048574)) (gapPlan77.s*(gapPlan77high.gap-1)) 2 (gapPlan77.price 2) 33826642340319472 gapPlan77_wit2=true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
