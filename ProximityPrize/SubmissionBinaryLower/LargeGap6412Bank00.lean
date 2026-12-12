import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
def gapPlan0 : Plan := ⟨5242874,5259920,20972,965,349,242,2920490707,11741850⟩
theorem gapPlan0_q1 : Ticket gapPlan0 1 499990000000000000 ⟨264759485473404,237751078788,79250359596,0⟩ ⟨264890078371644,116063074548,38687691516,0⟩ := by decide +kernel
theorem gapPlan0_q2 : Ticket gapPlan0 2 999980000000000000 ⟨529518948396504,475502137776,158500712592,0⟩ ⟨529780134192984,232126129296,77375376432,0⟩ := by decide +kernel
theorem gapPlan0_deg : gapPlan0.degree ≤ 13374 := by decide +kernel
def gapPlan1 : Plan := ⟨5259921,5275291,20972,1218,435,303,3680895434,9332517⟩
theorem gapPlan1_q1 : Ticket gapPlan1 1 499990000000000000 ⟨333296944455036,254957704200,84985901400,0⟩ ⟨333557029771356,15320985480,5106995160,0⟩ := by decide +kernel
theorem gapPlan1_q2 : Ticket gapPlan1 2 999980000000000000 ⟨666593853191688,509915382192,169971794064,0⟩ ⟨667114023824328,30641944752,10213981584,0⟩ := by decide +kernel
theorem gapPlan1_deg : gapPlan1.degree ≤ 13374 := by decide +kernel
def gapPlan2 : Plan := ⟨5275292,5289127,20972,963,347,241,2907272492,11772907⟩
theorem gapPlan2_q1 : Ticket gapPlan2 1 499990000000000000 ⟨263902191364704,166472605800,55490868600,0⟩ ⟨264031573822464,46222350840,15407450280,0⟩ := by decide +kernel
theorem gapPlan2_q2 : Ticket gapPlan2 2 999980000000000000 ⟨527804360311428,332945197902,110981732634,0⟩ ⟨528063125226948,92444687982,30814895994,0⟩ := by decide +kernel
theorem gapPlan2_deg : gapPlan2.degree ≤ 13374 := by decide +kernel
def gapPlan3 : Plan := ⟨5289128,5301569,20972,1036,414,275,3127768916,10538828⟩
theorem gapPlan3_q1 : Ticket gapPlan3 1 499990000000000000 ⟨287383037355432,2128013313660,709337771220,0⟩ ⟨287558653340232,1952311746780,650770582260,0⟩ := by decide +kernel
theorem gapPlan3_q2 : Ticket gapPlan3 2 999980000000000000 ⟨574766047439016,4256026426098,1418675475366,0⟩ ⟨575117279408616,3904623292338,1301541097446,0⟩ := by decide +kernel
theorem gapPlan3_deg : gapPlan3.degree ≤ 13374 := by decide +kernel
def gapPlan4 : Plan := ⟨5301570,5312739,20972,953,389,259,2875571650,11365021⟩
theorem gapPlan4_q1 : Ticket gapPlan4 1 499990000000000000 ⟨264985271299356,569132789490,189710929830,0⟩ ⟨265124325475356,425951091090,141983697030,0⟩ := by decide +kernel
theorem gapPlan4_q2 : Ticket gapPlan4 2 999980000000000000 ⟨529970519280744,1138265529444,379421843148,0⟩ ⟨530248627632744,851902132644,283967377548,0⟩ := by decide +kernel
theorem gapPlan4_deg : gapPlan4.degree ≤ 13374 := by decide +kernel
def gapPlan5 : Plan := ⟨5312740,5322750,20972,255,132,80,770783179,590867⟩
theorem gapPlan5_q1 : Ticket gapPlan5 1 7708548965231327 ⟨1111522954560,4382758368,1460919456,0⟩ ⟨1114709038560,377574048,125858016,0⟩ := by decide +kernel
theorem gapPlan5_q2 : Ticket gapPlan5 2 15417097930462654 ⟨2223044027028,8765509608,2921836536,0⟩ ⟨2229416195028,755140968,251713656,0⟩ := by decide +kernel
theorem gapPlan5_deg : gapPlan5.degree ≤ 13374 := by decide +kernel
def gapPlan5high : Plan := ⟨5312740,5322750,21272,1074,386,268,3233273199,10550887⟩
theorem gapPlan5high_q1 : Ticket gapPlan5high 1 499863958382715829 ⟨293834275828224,394964552646,131654850882,0⟩ ⟨294013450116864,229117918086,76372639362,0⟩ := by decide +kernel
theorem gapPlan5high_q2 : Ticket gapPlan5high 2 999727916765431658 ⟨587668523804232,789929068536,263309689512,0⟩ ⟨588026872381512,458235799416,152745266472,0⟩ := by decide +kernel
def gapPlan5_wit1 : B6407IntFarkas.CapWitness := ⟨true,18,2847652796,30,5876,426935,193114383,8379748168,0,0⟩
theorem gapPlan5_allow1 : Binary6407NativeCaps.allowance (gapPlan5.m-gapPlan5.tilt) gapPlan5.degree (gapPlan5.weight+gapPlan5.s*(gapPlan5.upper-1048574)) (gapPlan5.s*(gapPlan5high.gap-1)) 1 (gapPlan5.price 1) 126041617284171 gapPlan5_wit1=true := by decide +kernel
def gapPlan5_wit2 : B6407IntFarkas.CapWitness := ⟨true,18,2847652796,30,5876,426935,193114383,16759496336,0,0⟩
theorem gapPlan5_allow2 : Binary6407NativeCaps.allowance (gapPlan5.m-gapPlan5.tilt) gapPlan5.degree (gapPlan5.weight+gapPlan5.s*(gapPlan5.upper-1048574)) (gapPlan5.s*(gapPlan5high.gap-1)) 2 (gapPlan5.price 2) 252083234568342 gapPlan5_wit2=true := by decide +kernel
def gapPlan6 : Plan := ⟨5322751,5331715,20972,1094,403,278,3291865509,10267910⟩
theorem gapPlan6_q1 : Ticket gapPlan6 1 499990000000000000 ⟨300189346530492,244487667690,81495889230,0⟩ ⟨300382680169692,61534801530,20511600510,0⟩ := by decide +kernel
theorem gapPlan6_q2 : Ticket gapPlan6 2 999980000000000000 ⟨600378663822024,488975312340,162991770780,0⟩ ⟨600765331100424,123069580020,41023193340,0⟩ := by decide +kernel
theorem gapPlan6_deg : gapPlan6.degree ≤ 13374 := by decide +kernel
def gapPlan7 : Plan := ⟨5331716,5339737,20972,1116,463,307,3359861420,9634043⟩
theorem gapPlan7_q1 : Ticket gapPlan7 1 499990000000000000 ⟨310553327799468,497134272888,165711424296,0⟩ ⟨310779775164588,260647302168,86882434056,0⟩ := by decide +kernel
theorem gapPlan7_q2 : Ticket gapPlan7 2 999980000000000000 ⟨621106623359904,994268495232,331422831744,0⟩ ⟨621559518090144,521294553792,173764851264,0⟩ := by decide +kernel
theorem gapPlan7_deg : gapPlan7.degree ≤ 13374 := by decide +kernel
def gapPlan8 : Plan := ⟨5339738,5346902,20972,1147,428,294,3447339271,9742662⟩
theorem gapPlan8_q1 : Ticket gapPlan8 1 499990000000000000 ⟨315035847389508,315853231572,105284410524,0⟩ ⟨315261111649188,100450532772,33483510924,0⟩ := by decide +kernel
theorem gapPlan8_q2 : Ticket gapPlan8 2 999980000000000000 ⟨630071662439292,631706431680,210568810560,0⟩ ⟨630522190958652,200901034080,66967011360,0⟩ := by decide +kernel
theorem gapPlan8_deg : gapPlan8.degree ≤ 13374 := by decide +kernel
def gapPlan9 : Plan := ⟨5346903,5353303,20972,670,292,190,2015533429,2074054⟩
theorem gapPlan9_q1 : Ticket gapPlan9 1 66115812375492428 ⟨24682845678204,53192874294,17730958098,0⟩ ⟨24735201785688,0,0,0⟩ := by decide +kernel
theorem gapPlan9_q2 : Ticket gapPlan9 2 132231624750984856 ⟨49365679451436,106385724090,35461908030,0⟩ ⟨49470391682736,0,0,0⟩ := by decide +kernel
theorem gapPlan9_deg : gapPlan9.degree ≤ 13374 := by decide +kernel
def gapPlan9high : Plan := ⟨5346903,5353303,21272,1412,512,355,4240482918,7974022⟩
theorem gapPlan9high_q1 : Ticket gapPlan9high 1 499159551799868668 ⟨385487481600828,351281173320,117093724440,0⟩ ⟨385919229192108,0,0,0⟩ := by decide +kernel
theorem gapPlan9high_q2 : Ticket gapPlan9high 2 998319103599737336 ⟨770974914849756,702562304664,234187434888,0⟩ ⟨771838410060300,0,0,0⟩ := by decide +kernel
def gapPlan9_wit1 : B6407IntFarkas.CapWitness := ⟨true,36,2617874842,80,3014,429797,391118714,4303113924,0,0⟩
theorem gapPlan9_allow1 : Binary6407NativeCaps.allowance (gapPlan9.m-gapPlan9.tilt) gapPlan9.degree (gapPlan9.weight+gapPlan9.s*(gapPlan9.upper-1048574)) (gapPlan9.s*(gapPlan9high.gap-1)) 1 (gapPlan9.price 1) 830448200131332 gapPlan9_wit1=true := by decide +kernel
def gapPlan9_wit2 : B6407IntFarkas.CapWitness := ⟨true,36,2617874842,80,3014,429797,391118714,8606227848,0,0⟩
theorem gapPlan9_allow2 : Binary6407NativeCaps.allowance (gapPlan9.m-gapPlan9.tilt) gapPlan9.degree (gapPlan9.weight+gapPlan9.s*(gapPlan9.upper-1048574)) (gapPlan9.s*(gapPlan9high.gap-1)) 2 (gapPlan9.price 2) 1660896400262664 gapPlan9_wit2=true := by decide +kernel
def gapPlan10 : Plan := ⟨5353304,5359019,20972,479,259,155,1443143962,1325976⟩
theorem gapPlan10_q1 : Ticket gapPlan10 1 33126681376472310 ⟨9021649471452,26401835286,8800611762,0⟩ ⟨9045066543768,0,0,0⟩ := by decide +kernel
theorem gapPlan10_q2 : Ticket gapPlan10 2 66253362752944620 ⟨18043292136300,52803651582,17601217194,0⟩ ⟨18090126293592,0,0,0⟩ := by decide +kernel
theorem gapPlan10_deg : gapPlan10.degree ≤ 13374 := by decide +kernel
def gapPlan10high : Plan := ⟨5353304,5359019,21272,620,252,168,1862956119,17474049⟩
theorem gapPlan10high_q1 : Ticket gapPlan10high 1 499509218731977440 ⟨172015880072064,269356012164,89785337388,0⟩ ⟨172053944045664,230177120724,76725706908,0⟩ := by decide +kernel
theorem gapPlan10high_q2 : Ticket gapPlan10high 2 999018437463954880 ⟨344031750299676,538712009010,179570669670,0⟩ ⟨344107878246876,460354226130,153451408710,0⟩ := by decide +kernel
def gapPlan10_wit1 : B6407IntFarkas.CapWitness := ⟨true,32,2047449498,80,3380,429431,350314506,4824703491,0,0⟩
theorem gapPlan10_allow1 : Binary6407NativeCaps.allowance (gapPlan10.m-gapPlan10.tilt) gapPlan10.degree (gapPlan10.weight+gapPlan10.s*(gapPlan10.upper-1048574)) (gapPlan10.s*(gapPlan10high.gap-1)) 1 (gapPlan10.price 1) 480781268022560 gapPlan10_wit1=true := by decide +kernel
def gapPlan10_wit2 : B6407IntFarkas.CapWitness := ⟨true,32,2047449498,80,3380,429431,350314506,9649406982,0,0⟩
theorem gapPlan10_allow2 : Binary6407NativeCaps.allowance (gapPlan10.m-gapPlan10.tilt) gapPlan10.degree (gapPlan10.weight+gapPlan10.s*(gapPlan10.upper-1048574)) (gapPlan10.s*(gapPlan10high.gap-1)) 2 (gapPlan10.price 2) 961562536045120 gapPlan10_wit2=true := by decide +kernel
def gapPlan11 : Plan := ⟨5359020,5364098,20972,1062,436,288,3189550391,10158124⟩
theorem gapPlan11_q1 : Ticket gapPlan11 1 499990000000000000 ⟨294980239174404,1668101099166,556033699722,0⟩ ⟨295173673592004,1469441921166,489813973722,0⟩ := by decide +kernel
theorem gapPlan11_q2 : Ticket gapPlan11 2 999980000000000000 ⟨589960449306684,3336202034946,1112067344982,0⟩ ⟨590347318141884,2938883678946,979627892982,0⟩ := by decide +kernel
theorem gapPlan11_deg : gapPlan11.degree ≤ 13374 := by decide +kernel
def gapPlan12 : Plan := ⟨5364099,5368634,20972,974,377,256,2922877847,11323540⟩
theorem gapPlan12_q1 : Ticket gapPlan12 1 499990000000000000 ⟨268705706522676,221509673802,73836557934,0⟩ ⟨268847808200436,81216601722,27072200574,0⟩ := by decide +kernel
theorem gapPlan12_q2 : Ticket gapPlan12 2 999980000000000000 ⟨537411389313348,443019328578,147673109526,0⟩ ⟨537695592668868,162433184418,54144394806,0⟩ := by decide +kernel
theorem gapPlan12_deg : gapPlan12.degree ≤ 13374 := by decide +kernel
def gapPlan13 : Plan := ⟨5368635,5372679,20972,967,401,266,2902513173,4823680⟩
theorem gapPlan13_q1 : Ticket gapPlan13 1 217396749854415731 ⟨116693610463668,154241798076,51413932692,0⟩ ⟨116840785997268,430766316,143588772,0⟩ := by decide +kernel
theorem gapPlan13_q2 : Ticket gapPlan13 2 434793499708831462 ⟨233387196730272,308483565552,102827855184,0⟩ ⟨233681547797472,861502032,287167344,0⟩ := by decide +kernel
theorem gapPlan13_deg : gapPlan13.degree ≤ 13374 := by decide +kernel
def gapPlan13high : Plan := ⟨5368635,5372679,21272,1115,417,286,3343909729,9958221⟩
theorem gapPlan13high_q1 : Ticket gapPlan13high 1 497428118746070403 ⟨304614559800588,436603299948,145534433316,0⟩ ⟨304821858439788,238157609148,79385869716,0⟩ := by decide +kernel
theorem gapPlan13high_q2 : Ticket gapPlan13high 2 994856237492140806 ⟨609229089008304,873206556912,291068852304,0⟩ ⟨609643686286704,476315175312,158771725104,0⟩ := by decide +kernel
def gapPlan13_wit1 : B6407IntFarkas.CapWitness := ⟨true,49,1854511514,160,2241,430570,525933566,3184304304,0,0⟩
theorem gapPlan13_allow1 : Binary6407NativeCaps.allowance (gapPlan13.m-gapPlan13.tilt) gapPlan13.degree (gapPlan13.weight+gapPlan13.s*(gapPlan13.upper-1048574)) (gapPlan13.s*(gapPlan13high.gap-1)) 1 (gapPlan13.price 1) 2561881253929597 gapPlan13_wit1=true := by decide +kernel
def gapPlan13_wit2 : B6407IntFarkas.CapWitness := ⟨true,49,1854511514,160,2241,430570,525933566,6368608608,0,0⟩
theorem gapPlan13_allow2 : Binary6407NativeCaps.allowance (gapPlan13.m-gapPlan13.tilt) gapPlan13.degree (gapPlan13.weight+gapPlan13.s*(gapPlan13.upper-1048574)) (gapPlan13.s*(gapPlan13high.gap-1)) 2 (gapPlan13.price 2) 5123762507859194 gapPlan13_wit2=true := by decide +kernel
def gapPlan14 : Plan := ⟨5372680,5376285,20972,868,365,241,2604804074,5165799⟩
theorem gapPlan14_q1 : Ticket gapPlan14 1 210011508905243943 ⟨101387635914624,115661017170,38553672390,0⟩ ⟨101495244363744,1802582370,600860790,0⟩ := by decide +kernel
theorem gapPlan14_q2 : Ticket gapPlan14 2 420023017810487886 ⟨202775252198964,231322012902,77107337634,0⟩ ⟨202990469097204,3605143302,1201714434,0⟩ := by decide +kernel
theorem gapPlan14_deg : gapPlan14.degree ≤ 13374 := by decide +kernel
def gapPlan14high : Plan := ⟨5372680,5376285,21272,1440,608,397,4321066122,7360386⟩
theorem gapPlan14high_q1 : Ticket gapPlan14high 1 497479797621459997 ⟨398522354589564,2871806134428,957268711476,0⟩ ⟨399016280448924,2354555448108,784851816036,0⟩ := by decide +kernel
theorem gapPlan14high_q2 : Ticket gapPlan14high 2 994959595242919994 ⟨797044655023404,5743611881640,1914537293880,0⟩ ⟨798032506742124,4709110509000,1569703503000,0⟩ := by decide +kernel
def gapPlan14_wit1 : B6407IntFarkas.CapWitness := ⟨true,44,3347474023,80,2479,430332,481441854,3538115893,0,0⟩
theorem gapPlan14_allow1 : Binary6407NativeCaps.allowance (gapPlan14.m-gapPlan14.tilt) gapPlan14.degree (gapPlan14.weight+gapPlan14.s*(gapPlan14.upper-1048574)) (gapPlan14.s*(gapPlan14high.gap-1)) 1 (gapPlan14.price 1) 2510202378540003 gapPlan14_wit1=true := by decide +kernel
def gapPlan14_wit2 : B6407IntFarkas.CapWitness := ⟨true,44,3347474023,80,2479,430332,481441854,7076231786,0,0⟩
theorem gapPlan14_allow2 : Binary6407NativeCaps.allowance (gapPlan14.m-gapPlan14.tilt) gapPlan14.degree (gapPlan14.weight+gapPlan14.s*(gapPlan14.upper-1048574)) (gapPlan14.s*(gapPlan14high.gap-1)) 2 (gapPlan14.price 2) 5020404757080006 gapPlan14_wit2=true := by decide +kernel
def gapPlan15 : Plan := ⟨5376286,5379494,20972,1329,538,360,3985839587,6512671⟩
theorem gapPlan15_q1 : Ticket gapPlan15 1 399880334759876775 ⟨294130247315952,366728910678,122242970226,0⟩ ⟨294516674322060,0,0,0⟩ := by decide +kernel
theorem gapPlan15_q2 : Ticket gapPlan15 2 799760669519753550 ⟨588260449459224,733457767590,244485922530,0⟩ ⟨589033303507284,0,0,0⟩ := by decide +kernel
theorem gapPlan15_deg : gapPlan15.degree ≤ 13374 := by decide +kernel
def gapPlan15high : Plan := ⟨5376286,5379494,21272,1066,399,274,3195170691,10369567⟩
theorem gapPlan15high_q1 : Ticket gapPlan15high 1 495426579180693976 ⟨290037733579044,163202742486,54400914162,0⟩ ⟨290226148744320,0,0,0⟩ := by decide +kernel
theorem gapPlan15high_q2 : Ticket gapPlan15high 2 990853158361387952 ⟨580075439184960,326405469960,108801823320,0⟩ ⟨580452269525520,0,0,0⟩ := by decide +kernel
def gapPlan15_wit1 : B6407IntFarkas.CapWitness := ⟨true,64,1263167079,320,1747,431064,695462063,2449464849,0,0⟩
theorem gapPlan15_allow1 : Binary6407NativeCaps.allowance (gapPlan15.m-gapPlan15.tilt) gapPlan15.degree (gapPlan15.weight+gapPlan15.s*(gapPlan15.upper-1048574)) (gapPlan15.s*(gapPlan15high.gap-1)) 1 (gapPlan15.price 1) 4563420819306024 gapPlan15_wit1=true := by decide +kernel
def gapPlan15_wit2 : B6407IntFarkas.CapWitness := ⟨true,64,1263167079,320,1747,431064,695462063,4898929698,0,0⟩
theorem gapPlan15_allow2 : Binary6407NativeCaps.allowance (gapPlan15.m-gapPlan15.tilt) gapPlan15.degree (gapPlan15.weight+gapPlan15.s*(gapPlan15.upper-1048574)) (gapPlan15.s*(gapPlan15high.gap-1)) 2 (gapPlan15.price 2) 9126841638612048 gapPlan15_wit2=true := by decide +kernel
def gapPlan16 : Plan := ⟨5379495,5382347,20972,987,417,275,2960379138,5953140⟩
theorem gapPlan16_q1 : Ticket gapPlan16 1 275742883378292164 ⟨151445631056868,162879703938,54293234646,0⟩ ⟨151608453381336,0,0,0⟩ := by decide +kernel
theorem gapPlan16_q2 : Ticket gapPlan16 2 551485766756584328 ⟨302891236669536,325759381740,108586460580,0⟩ ⟨303216881335896,0,0,0⟩ := by decide +kernel
theorem gapPlan16_deg : gapPlan16.degree ≤ 13374 := by decide +kernel
def gapPlan16high : Plan := ⟨5379495,5382347,21272,1114,429,291,3338840194,9844983⟩
theorem gapPlan16high_q1 : Ticket gapPlan16high 1 496715632960236610 ⟨304874698149000,747337022910,249112340970,0⟩ ⟨305086529050440,539887223070,179962407690,0⟩ := by decide +kernel
theorem gapPlan16high_q2 : Ticket gapPlan16high 2 993431265920473220 ⟨609749365326756,1494673970814,498224656938,0⟩ ⟨610173027129636,1079774371134,359924790378,0⟩ := by decide +kernel
def gapPlan16_wit1 : B6407IntFarkas.CapWitness := ⟨true,51,1906940314,160,2155,430656,545716841,3061831062,0,0⟩
theorem gapPlan16_allow1 : Binary6407NativeCaps.allowance (gapPlan16.m-gapPlan16.tilt) gapPlan16.degree (gapPlan16.weight+gapPlan16.s*(gapPlan16.upper-1048574)) (gapPlan16.s*(gapPlan16high.gap-1)) 1 (gapPlan16.price 1) 3274367039763390 gapPlan16_wit1=true := by decide +kernel
def gapPlan16_wit2 : B6407IntFarkas.CapWitness := ⟨true,51,1906940314,160,2155,430656,545716841,6123662124,0,0⟩
theorem gapPlan16_allow2 : Binary6407NativeCaps.allowance (gapPlan16.m-gapPlan16.tilt) gapPlan16.degree (gapPlan16.weight+gapPlan16.s*(gapPlan16.upper-1048574)) (gapPlan16.s*(gapPlan16high.gap-1)) 2 (gapPlan16.price 2) 6548734079526780 gapPlan16_wit2=true := by decide +kernel
def gapPlan17 : Plan := ⟨5382348,5384899,20972,897,384,252,2690065343,11833873⟩
theorem gapPlan17_q1 : Ticket gapPlan17 1 499990000000000000 ⟨250301692376280,290167013736,96722337912,0⟩ ⟨250422213264600,160771843656,53590614552,0⟩ := by decide +kernel
theorem gapPlan17_q2 : Ticket gapPlan17 2 999980000000000000 ⟨500603363599524,580334003424,193444667808,0⟩ ⟨500844405376164,321543663264,107181221088,0⟩ := by decide +kernel
theorem gapPlan17_deg : gapPlan17.degree ≤ 13374 := by decide +kernel
def gapPlan18 : Plan := ⟨5384900,5387164,20972,1203,529,344,3607744475,6110125⟩
theorem gapPlan18_q1 : Ticket gapPlan18 1 350675631672706504 ⟨235637742433548,331031356164,110343785388,0⟩ ⟨235935222291948,4966115364,1655371788,0⟩ := by decide +kernel
theorem gapPlan18_q2 : Ticket gapPlan18 2 701351263345413008 ⟨471275446293648,662062660452,220687553484,0⟩ ⟨471870406010448,9932178852,3310726284,0⟩ := by decide +kernel
theorem gapPlan18_deg : gapPlan18.degree ≤ 13374 := by decide +kernel
def gapPlan18high : Plan := ⟨5384900,5387164,21272,1010,415,275,3027280719,10581711⟩
theorem gapPlan18high_q1 : Ticket gapPlan18high 1 495776830857186098 ⟨278034109988388,1017973727172,339324575724,0⟩ ⟨278200578960708,846171642852,282057214284,0⟩ := by decide +kernel
theorem gapPlan18high_q2 : Ticket gapPlan18high 2 991553661714372196 ⟨556068193699104,2035947358836,678649119612,0⟩ ⟨556401131643744,1692343190196,564114396732,0⟩ := by decide +kernel
def gapPlan18_wit1 : B6407IntFarkas.CapWitness := ⟨true,64,2361078580,160,1727,431084,684254068,2449464849,0,0⟩
theorem gapPlan18_allow1 : Binary6407NativeCaps.allowance (gapPlan18.m-gapPlan18.tilt) gapPlan18.degree (gapPlan18.weight+gapPlan18.s*(gapPlan18.upper-1048574)) (gapPlan18.s*(gapPlan18high.gap-1)) 1 (gapPlan18.price 1) 4213169142813902 gapPlan18_wit1=true := by decide +kernel
def gapPlan18_wit2 : B6407IntFarkas.CapWitness := ⟨true,64,2361078580,160,1727,431084,684254068,4898929698,0,0⟩
theorem gapPlan18_allow2 : Binary6407NativeCaps.allowance (gapPlan18.m-gapPlan18.tilt) gapPlan18.degree (gapPlan18.weight+gapPlan18.s*(gapPlan18.upper-1048574)) (gapPlan18.s*(gapPlan18high.gap-1)) 2 (gapPlan18.price 2) 8426338285627804 gapPlan18_wit2=true := by decide +kernel
def gapPlan19 : Plan := ⟨5387165,5389173,20972,1227,516,341,3677786314,7717148⟩
theorem gapPlan19_q1 : Ticket gapPlan19 1 443659521672733040 ⟨302749873442460,303529310046,101176436682,0⟩ ⟨303066482235336,0,0,0⟩ := by decide +kernel
theorem gapPlan19_q2 : Ticket gapPlan19 2 887319043345466080 ⟨605499707647356,607058582562,202352860854,0⟩ ⟨606132925258128,0,0,0⟩ := by decide +kernel
theorem gapPlan19_deg : gapPlan19.degree ≤ 13374 := by decide +kernel
def gapPlan19high : Plan := ⟨5387165,5389173,21272,924,358,243,2767935260,11803015⟩
theorem gapPlan19high_q1 : Ticket gapPlan19high 1 494801389269866561 ⟨252177793129632,203834236950,67944745650,0⟩ ⟨252299184762432,83859817590,27953272530,0⟩ := by decide +kernel
theorem gapPlan19high_q2 : Ticket gapPlan19high 2 989602778539733122 ⟨504355564891944,407668457070,135889485690,0⟩ ⟨504598348157544,167719618350,55906539450,0⟩ := by decide +kernel
def gapPlan19_wit1 : B6407IntFarkas.CapWitness := ⟨true,62,2366950605,160,1782,431029,668196191,2527225638,0,0⟩
theorem gapPlan19_allow1 : Binary6407NativeCaps.allowance (gapPlan19.m-gapPlan19.tilt) gapPlan19.degree (gapPlan19.weight+gapPlan19.s*(gapPlan19.upper-1048574)) (gapPlan19.s*(gapPlan19high.gap-1)) 1 (gapPlan19.price 1) 5188610730133439 gapPlan19_wit1=true := by decide +kernel
def gapPlan19_wit2 : B6407IntFarkas.CapWitness := ⟨true,62,2366950605,160,1782,431029,668196191,5054451276,0,0⟩
theorem gapPlan19_allow2 : Binary6407NativeCaps.allowance (gapPlan19.m-gapPlan19.tilt) gapPlan19.degree (gapPlan19.weight+gapPlan19.s*(gapPlan19.upper-1048574)) (gapPlan19.s*(gapPlan19high.gap-1)) 2 (gapPlan19.price 2) 10377221460266878 gapPlan19_wit2=true := by decide +kernel
def gapPlan20 : Plan := ⟨5389174,5390962,20972,1329,558,369,3982815785,8215691⟩
theorem gapPlan20_q1 : Ticket gapPlan20 1 511350114497057383 ⟨377836441178112,380230403562,126743467854,0⟩ ⟨378241284831204,0,0,0⟩ := by decide +kernel
theorem gapPlan20_q2 : Ticket gapPlan20 2 1022700228994114766 ⟨755672836358544,760460762988,253486920996,0⟩ ⟨756482523694152,0,0,0⟩ := by decide +kernel
theorem gapPlan20_deg : gapPlan20.degree ≤ 13374 := by decide +kernel
def gapPlan20high : Plan := ⟨5389174,5390962,21272,1330,545,363,3985151005,8005646⟩
theorem gapPlan20high_q1 : Ticket gapPlan20high 1 494038248218534173 ⟨364299632895948,572707322208,190902440736,0⟩ ⟨364679295281868,180453627648,60151209216,0⟩ := by decide +kernel
theorem gapPlan20high_q2 : Ticket gapPlan20high 2 988076496437068346 ⟨728599220278404,1145414574990,381804858330,0⟩ ⟨729358545050244,360907185870,120302395290,0⟩ := by decide +kernel
def gapPlan20_wit1 : B6407IntFarkas.CapWitness := ⟨true,67,1281150157,320,1672,431139,720173450,2341400224,0,0⟩
theorem gapPlan20_allow1 : Binary6407NativeCaps.allowance (gapPlan20.m-gapPlan20.tilt) gapPlan20.degree (gapPlan20.weight+gapPlan20.s*(gapPlan20.upper-1048574)) (gapPlan20.s*(gapPlan20high.gap-1)) 1 (gapPlan20.price 1) 5951751781465827 gapPlan20_wit1=true := by decide +kernel
def gapPlan20_wit2 : B6407IntFarkas.CapWitness := ⟨true,67,1281150157,320,1672,431139,720173450,4682800448,0,0⟩
theorem gapPlan20_allow2 : Binary6407NativeCaps.allowance (gapPlan20.m-gapPlan20.tilt) gapPlan20.degree (gapPlan20.weight+gapPlan20.s*(gapPlan20.upper-1048574)) (gapPlan20.s*(gapPlan20high.gap-1)) 2 (gapPlan20.price 2) 11903503562931654 gapPlan20_wit2=true := by decide +kernel
def gapPlan21 : Plan := ⟨5390963,5392564,20972,1184,521,339,3548988507,8858334⟩
theorem gapPlan21_q1 : Ticket gapPlan21 1 499990000000000000 ⟨331050834123156,292659427944,97553142648,0⟩ ⟨331347145397700,0,0,0⟩ := by decide +kernel
theorem gapPlan21_q2 : Ticket gapPlan21 2 999980000000000000 ⟨662101630869156,585318824370,195106274790,0⟩ ⟨662694253439256,0,0,0⟩ := by decide +kernel
theorem gapPlan21_deg : gapPlan21.degree ≤ 13374 := by decide +kernel
def gapPlan22 : Plan := ⟨5392565,5393967,20972,1131,491,321,3389330708,9385287⟩
theorem gapPlan22_q1 : Ticket gapPlan22 1 503313904796284157 ⟨317862261828720,261675783360,87225261120,0⟩ ⟨318109477360560,0,0,0⟩ := by decide +kernel
theorem gapPlan22_q2 : Ticket gapPlan22 2 1006627809592568314 ⟨635724489784836,523351540062,174450513354,0⟩ ⟨636218920866288,0,0,0⟩ := by decide +kernel
theorem gapPlan22_deg : gapPlan22.degree ≤ 13374 := by decide +kernel
def gapPlan22high : Plan := ⟨5392565,5393967,21272,1612,681,449,4829885076,6517687⟩
theorem gapPlan22high_q1 : Ticket gapPlan22high 1 493979511820780104 ⟨442354939876296,745521928974,248507309658,0⟩ ⟨443048369704296,11151466974,3717155658,0⟩ := by decide +kernel
theorem gapPlan22high_q2 : Ticket gapPlan22high 2 987959023641560208 ⟨884709811864428,1491043748418,497014582806,0⟩ ⟨886096671520428,22302824418,7434274806,0⟩ := by decide +kernel
def gapPlan22_wit1 : B6407IntFarkas.CapWitness := ⟨true,60,2209139917,160,1840,430971,637233731,2610085495,0,0⟩
theorem gapPlan22_allow1 : Binary6407NativeCaps.allowance (gapPlan22.m-gapPlan22.tilt) gapPlan22.degree (gapPlan22.weight+gapPlan22.s*(gapPlan22.upper-1048574)) (gapPlan22.s*(gapPlan22high.gap-1)) 1 (gapPlan22.price 1) 6010488179219896 gapPlan22_wit1=true := by decide +kernel
def gapPlan22_wit2 : B6407IntFarkas.CapWitness := ⟨true,60,2209139917,160,1840,430971,637233731,5220170990,0,0⟩
theorem gapPlan22_allow2 : Binary6407NativeCaps.allowance (gapPlan22.m-gapPlan22.tilt) gapPlan22.degree (gapPlan22.weight+gapPlan22.s*(gapPlan22.upper-1048574)) (gapPlan22.s*(gapPlan22high.gap-1)) 2 (gapPlan22.price 2) 12020976358439792 gapPlan22_wit2=true := by decide +kernel
def gapPlan23 : Plan := ⟨5393968,5395223,20972,1220,515,340,3654865379,11715687⟩
theorem gapPlan23_q1 : Ticket gapPlan23 1 670177444239808980 ⟨455271115978500,371424410190,123808136730,0⟩ ⟨455571271534020,53003138670,17667712890,0⟩ := by decide +kernel
theorem gapPlan23_q2 : Ticket gapPlan23 2 1340354888479617960 ⟨910542193092648,742848789852,247616263284,0⟩ ⟨911142504203688,106006246812,35335415604,0⟩ := by decide +kernel
theorem gapPlan23_deg : gapPlan23.degree ≤ 13374 := by decide +kernel
def gapPlan23high : Plan := ⟨5393968,5395223,21272,1434,566,382,4293989389,7497247⟩
theorem gapPlan23high_q1 : Ticket gapPlan23high 1 492144151962289028 ⟨389371860073824,440478683046,146826227682,0⟩ ⟨389848013116860,0,0,0⟩ := by decide +kernel
theorem gapPlan23high_q2 : Ticket gapPlan23high 2 984288303924578056 ⟨778743668201712,880957310004,293652436668,0⟩ ⟨779695974325176,0,0,0⟩ := by decide +kernel
def gapPlan23_wit1 : B6407IntFarkas.CapWitness := ⟨true,62,2357303706,160,1782,431029,666954274,2527225638,0,0⟩
theorem gapPlan23_allow1 : Binary6407NativeCaps.allowance (gapPlan23.m-gapPlan23.tilt) gapPlan23.degree (gapPlan23.weight+gapPlan23.s*(gapPlan23.upper-1048574)) (gapPlan23.s*(gapPlan23high.gap-1)) 1 (gapPlan23.price 1) 7845848037710972 gapPlan23_wit1=true := by decide +kernel
def gapPlan23_wit2 : B6407IntFarkas.CapWitness := ⟨true,62,2357303706,160,1782,431029,666954274,5054451276,0,0⟩
theorem gapPlan23_allow2 : Binary6407NativeCaps.allowance (gapPlan23.m-gapPlan23.tilt) gapPlan23.degree (gapPlan23.weight+gapPlan23.s*(gapPlan23.upper-1048574)) (gapPlan23.s*(gapPlan23high.gap-1)) 2 (gapPlan23.price 2) 15691696075421944 gapPlan23_wit2=true := by decide +kernel
def gapPlan24 : Plan := ⟨5395224,5396342,20972,1208,534,347,3619753189,10905463⟩
theorem gapPlan24_q1 : Ticket gapPlan24 1 629062160927519839 ⟨425247500948832,308669093838,102889697946,0⟩ ⟨425566492081740,0,0,0⟩ := by decide +kernel
theorem gapPlan24_q2 : Ticket gapPlan24 2 1258124321855039678 ⟨850494962898936,617338160694,205779386898,0⟩ ⟨851132945182740,0,0,0⟩ := by decide +kernel
theorem gapPlan24_deg : gapPlan24.degree ≤ 13374 := by decide +kernel
def gapPlan24high : Plan := ⟨5395224,5396342,21272,1269,494,335,3799174437,8526171⟩
theorem gapPlan24high_q1 : Ticket gapPlan24high 1 492427333981966833 ⟨344435950375392,289798690806,96599563602,0⟩ ⟨344767710281628,0,0,0⟩ := by decide +kernel
theorem gapPlan24high_q2 : Ticket gapPlan24high 2 984854667963933666 ⟨688871860346880,579597349212,193199116404,0⟩ ⟨689535380180952,0,0,0⟩ := by decide +kernel
def gapPlan24_wit1 : B6407IntFarkas.CapWitness := ⟨true,64,2376492647,160,1727,431084,690462860,2449464849,0,0⟩
theorem gapPlan24_allow1 : Binary6407NativeCaps.allowance (gapPlan24.m-gapPlan24.tilt) gapPlan24.degree (gapPlan24.weight+gapPlan24.s*(gapPlan24.upper-1048574)) (gapPlan24.s*(gapPlan24high.gap-1)) 1 (gapPlan24.price 1) 7562666018033167 gapPlan24_wit1=true := by decide +kernel
def gapPlan24_wit2 : B6407IntFarkas.CapWitness := ⟨true,64,2376492647,160,1727,431084,690462860,4898929698,0,0⟩
theorem gapPlan24_allow2 : Binary6407NativeCaps.allowance (gapPlan24.m-gapPlan24.tilt) gapPlan24.degree (gapPlan24.weight+gapPlan24.s*(gapPlan24.upper-1048574)) (gapPlan24.s*(gapPlan24high.gap-1)) 2 (gapPlan24.price 2) 15125332036066334 gapPlan24_wit2=true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
