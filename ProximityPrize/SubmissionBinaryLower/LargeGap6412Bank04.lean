import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
def gapPlan80 : Plan := ⟨5524986,5526009,31000,1412,304,9,4184328741,44689048⟩
theorem gapPlan80_q1 : Ticket gapPlan80 1 2399988000000000000 ⟨1733926236980820,620027180349822,206675726783274,0⟩ ⟨1734187123522740,620021369355822,206673789785274,0⟩ := by decide +kernel
theorem gapPlan80_q2 : Ticket gapPlan80 2 4799976000000000000 ⟨3467852435160684,1240054346824938,413351448941646,0⟩ ⟨3468374208244524,1240042724836938,413347574945646,0⟩ := by decide +kernel
theorem gapPlan80_deg : gapPlan80.degree ≤ 6118 := by decide +kernel
def gapPlan80_hi : Plan := ⟨5524986,5526009,36000,1000,210,0,2963413999,4496318⟩
theorem gapPlan80_hi_q1 : Ticket gapPlan80_hi 1 170225683693167936 ⟨86669318479632,32093715907818,10697905302606,0⟩ ⟨86759794797552,32093430329898,10697810109966,0⟩ := by decide +kernel
theorem gapPlan80_hi_q2 : Ticket gapPlan80_hi 2 340451367386335872 ⟨173338617679632,64187424676188,21395808225396,0⟩ ⟨173519570315472,64186853520348,21395617840116,0⟩ := by decide +kernel
theorem gapPlan80_hi_deg : gapPlan80_hi.degree ≤ 6118 := by decide +kernel
def gapPlan80_wit1 : B6407IntFarkas.CapWitness := ⟨true,66,2218157671,160,1678,431454,665684119,2218178825,0,0⟩
theorem gapPlan80_allow1 : Binary6407NativeCaps.allowance (gapPlan80.m-gapPlan80.tilt) gapPlan80.degree (gapPlan80.weight+gapPlan80.s*(gapPlan80.upper-1048574)) (gapPlan80.s*(gapPlan80_hi.gap-1)) 1 (gapPlan80.price 1) 29773316306832064 gapPlan80_wit1=true := by decide +kernel
def gapPlan80_wit2 : B6407IntFarkas.CapWitness := ⟨true,66,1109078836,320,1698,431434,665714881,2218199980,0,0⟩
theorem gapPlan80_allow2 : Binary6407NativeCaps.allowance (gapPlan80.m-gapPlan80.tilt) gapPlan80.degree (gapPlan80.weight+gapPlan80.s*(gapPlan80.upper-1048574)) (gapPlan80.s*(gapPlan80_hi.gap-1)) 2 (gapPlan80.price 2) 59546632613664128 gapPlan80_wit2=true := by decide +kernel
def gapPlan81 : Plan := ⟨5526010,5527545,31000,1511,354,38,4477610253,40867555⟩
theorem gapPlan81_q1 : Ticket gapPlan81 1 2399988000000000000 ⟨1874824618783008,605983291421850,201994430473950,0⟩ ⟨1875169512626208,605955465573930,201985155191310,0⟩ := by decide +kernel
theorem gapPlan81_q2 : Ticket gapPlan81 2 4799976000000000000 ⟨3749649191688768,1211966568015192,403988856005064,0⟩ ⟨3750338979375168,1211910916319352,403970305439784,0⟩ := by decide +kernel
theorem gapPlan81_deg : gapPlan81.degree ≤ 6118 := by decide +kernel
def gapPlan81_hi : Plan := ⟨5526010,5527545,36000,1000,210,0,2963413999,4449191⟩
theorem gapPlan81_hi_q1 : Ticket gapPlan81_hi 1 168490104881719259 ⟨85760727262368,31757255141922,10585751713974,0⟩ ⟨85851203580288,31756969564002,10585656521334,0⟩ := by decide +kernel
theorem gapPlan81_hi_q2 : Ticket gapPlan81_hi 2 336980209763438518 ⟨171521435245104,63514503144396,21171501048132,0⟩ ⟨171702387880944,63513931988556,21171310662852,0⟩ := by decide +kernel
theorem gapPlan81_hi_deg : gapPlan81_hi.degree ≤ 6118 := by decide +kernel
def gapPlan81_wit1 : B6407IntFarkas.CapWitness := ⟨true,76,1212625716,320,1482,431650,770322511,1929024806,0,0⟩
theorem gapPlan81_allow1 : Binary6407NativeCaps.allowance (gapPlan81.m-gapPlan81.tilt) gapPlan81.degree (gapPlan81.weight+gapPlan81.s*(gapPlan81.upper-1048574)) (gapPlan81.s*(gapPlan81_hi.gap-1)) 1 (gapPlan81.price 1) 31508895118280741 gapPlan81_wit1=true := by decide +kernel
def gapPlan81_wit2 : B6407IntFarkas.CapWitness := ⟨true,76,1212625716,320,1482,431650,770322511,2425297690,0,0⟩
theorem gapPlan81_allow2 : Binary6407NativeCaps.allowance (gapPlan81.m-gapPlan81.tilt) gapPlan81.degree (gapPlan81.weight+gapPlan81.s*(gapPlan81.upper-1048574)) (gapPlan81.s*(gapPlan81_hi.gap-1)) 2 (gapPlan81.price 2) 63017790236561482 gapPlan81_wit2=true := by decide +kernel
def gapPlan82 : Plan := ⟨5527546,5529593,31000,1413,330,0,4187303981,14570026⟩
theorem gapPlan82_q1 : Ticket gapPlan82 1 799996000000000000 ⟨583751998362552,229602239619354,76534079873118,0⟩ ⟨584033188323672,229601609213274,76533869737758,0⟩ := by decide +kernel
theorem gapPlan82_q2 : Ticket gapPlan82 2 1599992000000000000 ⟨1167503956656120,459204463478556,153068154492852,0⟩ ⟨1168066336578360,459203202666396,153067734222132,0⟩ := by decide +kernel
theorem gapPlan82_deg : gapPlan82.degree ≤ 6118 := by decide +kernel
def gapPlan82_hi : Plan := ⟨5527546,5529593,36000,1000,210,0,2963413999,5004553⟩
theorem gapPlan82_hi_q1 : Ticket gapPlan82_hi 1 189481928189664640 ⟨96467902249152,35722233262098,11907411087366,0⟩ ⟨96558378567072,35721947684178,11907315894726,0⟩ := by decide +kernel
theorem gapPlan82_hi_q2 : Ticket gapPlan82_hi 2 378963856379329280 ⟨192935785218672,71444459384748,23814819794916,0⟩ ⟨193116737854512,71443888228908,23814629409636,0⟩ := by decide +kernel
theorem gapPlan82_hi_deg : gapPlan82_hi.degree ≤ 6118 := by decide +kernel
def gapPlan82_wit1 : B6407IntFarkas.CapWitness := ⟨true,71,1133196084,320,1582,431550,720117795,2062984862,0,0⟩
theorem gapPlan82_allow1 : Binary6407NativeCaps.allowance (gapPlan82.m-gapPlan82.tilt) gapPlan82.degree (gapPlan82.weight+gapPlan82.s*(gapPlan82.upper-1048574)) (gapPlan82.s*(gapPlan82_hi.gap-1)) 1 (gapPlan82.price 1) 10517071810335360 gapPlan82_wit1=true := by decide +kernel
def gapPlan82_wit2 : B6407IntFarkas.CapWitness := ⟨true,71,1133196084,320,1582,431550,720117795,2266435396,0,0⟩
theorem gapPlan82_allow2 : Binary6407NativeCaps.allowance (gapPlan82.m-gapPlan82.tilt) gapPlan82.degree (gapPlan82.weight+gapPlan82.s*(gapPlan82.upper-1048574)) (gapPlan82.s*(gapPlan82_hi.gap-1)) 2 (gapPlan82.price 2) 21034143620670720 gapPlan82_wit2=true := by decide +kernel
def gapPlan83 : Plan := ⟨5529594,5532665,31000,1178,278,0,3490901691,52309331⟩
theorem gapPlan83_q1 : Ticket gapPlan83 1 2399988000000000000 ⟨1462474574053536,578275589920698,192758529973566,0⟩ ⟨1462638909218976,578275147713258,192758382571086,0⟩ := by decide +kernel
theorem gapPlan83_q2 : Ticket gapPlan83 2 4799976000000000000 ⟨2924949120148272,1156551168786210,385517056262070,0⟩ ⟨2925277790479152,1156550284371330,385516761457110,0⟩ := by decide +kernel
theorem gapPlan83_deg : gapPlan83.degree ≤ 6118 := by decide +kernel
def gapPlan83_hi : Plan := ⟨5529594,5532665,36000,1000,210,0,2963413999,4435017⟩
theorem gapPlan83_hi_q1 : Ticket gapPlan83_hi 1 167999472496589991 ⟨85487457758400,31622626754046,10540875584682,0⟩ ⟨85577934076320,31622341477806,10540780492602,0⟩ := by decide +kernel
theorem gapPlan83_hi_q2 : Ticket gapPlan83_hi 2 335998944993179982 ⟨170974896237168,63245246376186,21081748792062,0⟩ ⟨171155848873008,63244675823706,21081558607902,0⟩ := by decide +kernel
theorem gapPlan83_hi_deg : gapPlan83_hi.degree ≤ 6118 := by decide +kernel
def gapPlan83_wit1 : B6407IntFarkas.CapWitness := ⟨true,60,1894986548,160,1841,431291,611320842,2434998525,0,0⟩
theorem gapPlan83_allow1 : Binary6407NativeCaps.allowance (gapPlan83.m-gapPlan83.tilt) gapPlan83.degree (gapPlan83.weight+gapPlan83.s*(gapPlan83.upper-1048574)) (gapPlan83.s*(gapPlan83_hi.gap-1)) 1 (gapPlan83.price 1) 31999527503410009 gapPlan83_wit1=true := by decide +kernel
def gapPlan83_wit2 : B6407IntFarkas.CapWitness := ⟨true,60,947493274,320,1861,431271,611349094,2434998525,0,0⟩
theorem gapPlan83_allow2 : Binary6407NativeCaps.allowance (gapPlan83.m-gapPlan83.tilt) gapPlan83.degree (gapPlan83.weight+gapPlan83.s*(gapPlan83.upper-1048574)) (gapPlan83.s*(gapPlan83_hi.gap-1)) 2 (gapPlan83.price 2) 63999055006820018 gapPlan83_wit2=true := by decide +kernel
def gapPlan84 : Plan := ⟨5532666,5536761,31000,1102,249,0,3265682227,18840591⟩
theorem gapPlan84_q1 : Ticket gapPlan84 1 799996000000000000 ⟨453307252384128,174920916125376,58306972041792,0⟩ ⟨453436630083648,174920544732096,58306848244032,0⟩ := by decide +kernel
theorem gapPlan84_q2 : Ticket gapPlan84 2 1599992000000000000 ⟨906614480706780,349841822965920,116613940988640,0⟩ ⟨906873236105820,349841080179360,116613693393120,0⟩ := by decide +kernel
theorem gapPlan84_deg : gapPlan84.degree ≤ 6118 := by decide +kernel
def gapPlan84_hi : Plan := ⟨5532666,5536761,36000,1000,210,0,2963413999,5006456⟩
theorem gapPlan84_hi_q1 : Ticket gapPlan84_hi 1 189604803955444642 ⟨96504591388848,35698075986780,11899358662260,0⟩ ⟨96595067706768,35697790710540,11899263570180,0⟩ := by decide +kernel
theorem gapPlan84_hi_q2 : Ticket gapPlan84_hi 2 379209607910889284 ⟨193009163498064,71396144841654,23798714947218,0⟩ ⟨193190116133904,71395574289174,23798524763058,0⟩ := by decide +kernel
theorem gapPlan84_hi_deg : gapPlan84_hi.degree ≤ 6118 := by decide +kernel
def gapPlan84_wit1 : B6407IntFarkas.CapWitness := ⟨true,54,1753219072,160,2040,431092,550658257,2700634728,0,0⟩
theorem gapPlan84_allow1 : Binary6407NativeCaps.allowance (gapPlan84.m-gapPlan84.tilt) gapPlan84.degree (gapPlan84.weight+gapPlan84.s*(gapPlan84.upper-1048574)) (gapPlan84.s*(gapPlan84_hi.gap-1)) 1 (gapPlan84.price 1) 10394196044555358 gapPlan84_wit1=true := by decide +kernel
def gapPlan84_wit2 : B6407IntFarkas.CapWitness := ⟨true,54,876609536,320,2060,431072,550683708,2700634728,0,0⟩
theorem gapPlan84_allow2 : Binary6407NativeCaps.allowance (gapPlan84.m-gapPlan84.tilt) gapPlan84.degree (gapPlan84.weight+gapPlan84.s*(gapPlan84.upper-1048574)) (gapPlan84.s*(gapPlan84_hi.gap-1)) 2 (gapPlan84.price 2) 20788392089110716 gapPlan84_wit2=true := by decide +kernel
def gapPlan85 : Plan := ⟨5536762,5542905,31000,1574,348,0,4664413635,13253046⟩
theorem gapPlan85_q1 : Ticket gapPlan85 1 799996000000000000 ⟨645311335061772,246196351024128,82065450341376,0⟩ ⟨645681574464972,246195607867488,82065202622496,0⟩ := by decide +kernel
theorem gapPlan85_q2 : Ticket gapPlan85 2 1599992000000000000 ⟨1290622621426524,492392683469340,164130894489780,0⟩ ⟨1291363100232924,492391197156060,164130399052020,0⟩ := by decide +kernel
theorem gapPlan85_deg : gapPlan85.degree ≤ 6118 := by decide +kernel
def gapPlan85_hi : Plan := ⟨5536762,5542905,36000,1000,210,0,2963413999,5012342⟩
theorem gapPlan85_hi_q1 : Ticket gapPlan85_hi 1 189929282168845475 ⟨96618071302800,35740054385496,11913351461832,0⟩ ⟨96708547620720,35739769109256,11913256369752,0⟩ := by decide +kernel
theorem gapPlan85_hi_q2 : Ticket gapPlan85_hi 2 379858564337690950 ⟨193236123325968,71480101639086,23826700546362,0⟩ ⟨193417075961808,71479531086606,23826510362202,0⟩ := by decide +kernel
theorem gapPlan85_hi_deg : gapPlan85_hi.degree ≤ 6118 := by decide +kernel
def gapPlan85_wit1 : B6407IntFarkas.CapWitness := ⟨true,75,1245655860,320,1501,431631,757763008,1954406711,0,0⟩
theorem gapPlan85_allow1 : Binary6407NativeCaps.allowance (gapPlan85.m-gapPlan85.tilt) gapPlan85.degree (gapPlan85.weight+gapPlan85.s*(gapPlan85.upper-1048574)) (gapPlan85.s*(gapPlan85_hi.gap-1)) 1 (gapPlan85.price 1) 10069717831154525 gapPlan85_wit1=true := by decide +kernel
def gapPlan85_wit2 : B6407IntFarkas.CapWitness := ⟨true,75,622827930,640,1541,431591,757833044,1954406711,0,0⟩
theorem gapPlan85_allow2 : Binary6407NativeCaps.allowance (gapPlan85.m-gapPlan85.tilt) gapPlan85.degree (gapPlan85.weight+gapPlan85.s*(gapPlan85.upper-1048574)) (gapPlan85.s*(gapPlan85_hi.gap-1)) 2 (gapPlan85.price 2) 20139435662309050 gapPlan85_wit2=true := by decide +kernel
def gapPlan86 : Plan := ⟨5542906,5551097,31000,1000,210,0,2963413999,21133658⟩
theorem gapPlan86_q1 : Ticket gapPlan86 1 799996000000000000 ⟨407431111138512,150715764693792,50238588231264,0⟩ ⟨407521587456432,150715479417552,50238493139184,0⟩ := by decide +kernel
theorem gapPlan86_q2 : Ticket gapPlan86 2 1599992000000000000 ⟨814862202997392,301431522255678,100477174085226,0⟩ ⟨815043155633232,301430951703198,100476983901066,0⟩ := by decide +kernel
theorem gapPlan86_deg : gapPlan86.degree ≤ 6118 := by decide +kernel
def gapPlan86_hi : Plan := ⟨5542906,5551097,36000,1000,210,0,2963413999,5014664⟩
theorem gapPlan86_hi_q1 : Ticket gapPlan86_hi 1 190068138674809574 ⟨96662838608304,35756614671228,11918871557076,0⟩ ⟨96753314926224,35756329394988,11918776464996,0⟩ := by decide +kernel
theorem gapPlan86_hi_q2 : Ticket gapPlan86_hi 2 380136277349619148 ⟨193325657936976,71513222210550,23837740736850,0⟩ ⟨193506610572816,71512651658070,23837550552690,0⟩ := by decide +kernel
theorem gapPlan86_hi_deg : gapPlan86_hi.degree ≤ 6118 := by decide +kernel
def gapPlan86_wit1 : B6407IntFarkas.CapWitness := ⟨true,46,3127063348,80,2375,430757,469062212,3160317234,0,0⟩
theorem gapPlan86_allow1 : Binary6407NativeCaps.allowance (gapPlan86.m-gapPlan86.tilt) gapPlan86.degree (gapPlan86.weight+gapPlan86.s*(gapPlan86.upper-1048574)) (gapPlan86.s*(gapPlan86_hi.gap-1)) 1 (gapPlan86.price 1) 9930861325190426 gapPlan86_wit1=true := by decide +kernel
def gapPlan86_wit2 : B6407IntFarkas.CapWitness := ⟨true,46,1563531674,160,2385,430747,469073053,3160317234,0,0⟩
theorem gapPlan86_allow2 : Binary6407NativeCaps.allowance (gapPlan86.m-gapPlan86.tilt) gapPlan86.degree (gapPlan86.weight+gapPlan86.s*(gapPlan86.upper-1048574)) (gapPlan86.s*(gapPlan86_hi.gap-1)) 2 (gapPlan86.price 2) 19861722650380852 gapPlan86_wit2=true := by decide +kernel
def gapPlan87_part0 : Plan := ⟨5551098,5559289,31000,1000,210,0,2963413999,5274279⟩
theorem gapPlan87_part0_q1 : Ticket gapPlan87_part0 1 199999000000000000 ⟨101668120269984,37608164447418,12536054815806,0⟩ ⟨101758596587904,37607879171178,12535959723726,0⟩ := by decide +kernel
theorem gapPlan87_part0_q2 : Ticket gapPlan87_part0 2 399998000000000000 ⟨203336221260336,75216321762930,25072107254310,0⟩ ⟨203517173896176,75215751210450,25071917070150,0⟩ := by decide +kernel
theorem gapPlan87_part0_deg : gapPlan87_part0.degree ≤ 6118 := by decide +kernel
def gapPlan87_part1 : Plan := ⟨5559290,5567481,31000,1000,210,0,2963413999,5271447⟩
theorem gapPlan87_part1_q1 : Ticket gapPlan87_part1 1 199999000000000000 ⟨101613520352160,0,0,25058644593084⟩ ⟨101703996670080,0,0,25058454408924⟩ := by decide +kernel
theorem gapPlan87_part1_q2 : Ticket gapPlan87_part1 2 399998000000000000 ⟨203227021424688,0,0,50117284431564⟩ ⟨203407974060528,0,0,50116904063244⟩ := by decide +kernel
theorem gapPlan87_part1_deg : gapPlan87_part1.degree ≤ 6118 := by decide +kernel
def gapPlan87_part2 : Plan := ⟨5567482,5583865,31000,1000,210,0,2963413999,5267204⟩
theorem gapPlan87_part2_q1 : Ticket gapPlan87_part2 1 199999000000000000 ⟨101531716873584,0,0,25038470808312⟩ ⟨101622193191504,0,0,25038280624152⟩ := by decide +kernel
theorem gapPlan87_part2_q2 : Ticket gapPlan87_part2 2 399998000000000000 ⟨203063414467536,0,0,50076936862020⟩ ⟨203244367103376,0,0,50076556493700⟩ := by decide +kernel
theorem gapPlan87_part2_deg : gapPlan87_part2.degree ≤ 6118 := by decide +kernel
def gapPlan87_part3 : Plan := ⟨5583866,5616633,31000,1000,210,0,2963413999,5258739⟩
theorem gapPlan87_part3_q1 : Ticket gapPlan87_part3 1 199999000000000000 ⟨101368514788704,0,0,24998223085452⟩ ⟨101458991106624,0,0,24998032901292⟩ := by decide +kernel
theorem gapPlan87_part3_q2 : Ticket gapPlan87_part3 2 399998000000000000 ⟨202737010297776,0,0,49996441416300⟩ ⟨202917962933616,0,0,49996061047980⟩ := by decide +kernel
theorem gapPlan87_part3_deg : gapPlan87_part3.degree ≤ 6118 := by decide +kernel
def gapPlan88 : Plan := ⟨5616634,5682169,31000,1000,210,0,2963413999,5239094⟩
theorem gapPlan88_q1 : Ticket gapPlan88 1 199999000000000000 ⟨100989766418064,0,0,24904818889872⟩ ⟨101080242735984,0,0,24904628705712⟩ := by decide +kernel
theorem gapPlan88_q2 : Ticket gapPlan88 2 399998000000000000 ⟨201979513556496,0,0,49809633025140⟩ ⟨202160466192336,0,0,49809252656820⟩ := by decide +kernel
theorem gapPlan88_deg : gapPlan88.degree ≤ 6118 := by decide +kernel
def gapPlan89 : Plan := ⟨5682170,5747705,31000,1000,210,0,2963413999,5220982⟩
theorem gapPlan89_q1 : Ticket gapPlan89 1 199999000000000000 ⟨100640573723280,0,0,24818703502224⟩ ⟨100731050041200,0,0,24818513318064⟩ := by decide +kernel
theorem gapPlan89_q2 : Ticket gapPlan89 2 399998000000000000 ⟨201281128166928,0,0,49637402249844⟩ ⟨201462080802768,0,0,49637021881524⟩ := by decide +kernel
theorem gapPlan89_deg : gapPlan89.degree ≤ 6118 := by decide +kernel
def gapPlan90 : Plan := ⟨5747706,5813241,31000,1000,210,0,2963413999,5202995⟩
theorem gapPlan90_q1 : Ticket gapPlan90 1 199999000000000000 ⟨100293790982496,0,0,24733182440076⟩ ⟨100384267300416,0,0,24732992255916⟩ := by decide +kernel
theorem gapPlan90_q2 : Ticket gapPlan90 2 399998000000000000 ⟨200587562685360,0,0,49466360125548⟩ ⟨200768515321200,0,0,49465979757228⟩ := by decide +kernel
theorem gapPlan90_deg : gapPlan90.degree ≤ 6118 := by decide +kernel
def gapPlan91 : Plan := ⟨5813242,5872020,31000,1000,210,0,2963413999,5186501⟩
theorem gapPlan91_q1 : Ticket gapPlan91 1 199999000000000000 ⟨99975792732288,0,0,24654760001700⟩ ⟨100066269050208,0,0,24654569817540⟩ := by decide +kernel
theorem gapPlan91_q2 : Ticket gapPlan91 2 399998000000000000 ⟨199951566184944,0,0,49309515248796⟩ ⟨200132518820784,0,0,49309134880476⟩ := by decide +kernel
theorem gapPlan91_deg : gapPlan91.degree ≤ 6118 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
