import ProximityPrize.SubmissionBinaryLower.LargeGap6412CoverCore
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
def gapPlan78 : Plan := ⟨5428210,5439191,35000,1890,680,473,5641518972,17009874⟩
theorem gapPlan78_q1 : Ticket gapPlan78 1 1424201768673763586 ⟨1468173962983524,952297621596,317432540532,0⟩ ⟨1469153019571044,45279642636,15093214212,0⟩ := by decide +kernel
theorem gapPlan78_q2 : Ticket gapPlan78 2 2848403537347527172 ⟨2936347839643956,1904595189516,634865063172,0⟩ ⟨2938305952818996,90559231596,30186410532,0⟩ := by decide +kernel
theorem gapPlan78_deg : gapPlan78.degree ≤ 13374 := by decide +kernel
def gapPlan78high : Plan := ⟨5428210,5439191,36500,1000,340,240,2984381839,4018132⟩
theorem gapPlan78high_q1 : Ticket gapPlan78high 1 174875279961568242 ⟨94515459723660,113100825510,37700275170,0⟩ ⟨94659267315720,0,0,0⟩ := by decide +kernel
theorem gapPlan78high_q2 : Ticket gapPlan78high 2 349750559923136484 ⟨189030895919028,226201624182,75400541394,0⟩ ⟨189318511121040,0,0,0⟩ := by decide +kernel
def gapPlan78_wit1 : B6407IntFarkas.CapWitness := ⟨true,139,862689690,640,872,431939,1473348149,1137251537,0,0⟩
theorem gapPlan78_allow1 : Binary6407NativeCaps.allowance (gapPlan78.m-gapPlan78.tilt) gapPlan78.degree (gapPlan78.weight+gapPlan78.s*(gapPlan78.upper-1048574)) (gapPlan78.s*(gapPlan78high.gap-1)) 1 (gapPlan78.price 1) 25123720038431758 gapPlan78_wit1=true := by decide +kernel
def gapPlan78_wit2 : B6407IntFarkas.CapWitness := ⟨true,139,862689690,640,872,431939,1473348149,2274503074,0,0⟩
theorem gapPlan78_allow2 : Binary6407NativeCaps.allowance (gapPlan78.m-gapPlan78.tilt) gapPlan78.degree (gapPlan78.weight+gapPlan78.s*(gapPlan78.upper-1048574)) (gapPlan78.s*(gapPlan78high.gap-1)) 2 (gapPlan78.price 2) 50247440076863516 gapPlan78_wit2=true := by decide +kernel
def gapPlan79 : Plan := ⟨5439192,5448920,35000,2093,751,523,6242300471,21050992⟩
theorem gapPlan79_q1 : Ticket gapPlan79 1 1950121509462782600 ⟨2225521358108580,1147082493510,382360831170,0⟩ ⟨2226901234887840,0,0,0⟩ := by decide +kernel
theorem gapPlan79_q2 : Ticket gapPlan79 2 3900243018925565200 ⟨4451042610485652,2294164935054,764721645018,0⟩ ⟨4453802364078816,0,0,0⟩ := by decide +kernel
theorem gapPlan79_deg : gapPlan79.degree ≤ 13374 := by decide +kernel
def gapPlan79high : Plan := ⟨5439192,5448920,36500,1000,340,240,2982046879,3806544⟩
theorem gapPlan79high_q1 : Ticket gapPlan79high 1 165736532868984200 ⟨89537155475964,107422226766,35807408922,0⟩ ⟨89684748800520,0,0,0⟩ := by decide +kernel
theorem gapPlan79high_q2 : Ticket gapPlan79high 2 331473065737968400 ⟨179074287423636,214844426694,71614808898,0⟩ ⟨179369474090640,0,0,0⟩ := by decide +kernel
def gapPlan79_wit1 : B6407IntFarkas.CapWitness := ⟨true,153,954676020,640,800,432011,1624060784,1081309088,0,0⟩
theorem gapPlan79_allow1 : Binary6407NativeCaps.allowance (gapPlan79.m-gapPlan79.tilt) gapPlan79.degree (gapPlan79.weight+gapPlan79.s*(gapPlan79.upper-1048574)) (gapPlan79.s*(gapPlan79high.gap-1)) 1 (gapPlan79.price 1) 34262467131015800 gapPlan79_wit1=true := by decide +kernel
def gapPlan79_wit2 : B6407IntFarkas.CapWitness := ⟨true,153,954676020,640,800,432011,1624060784,2162618176,0,0⟩
theorem gapPlan79_allow2 : Binary6407NativeCaps.allowance (gapPlan79.m-gapPlan79.tilt) gapPlan79.degree (gapPlan79.weight+gapPlan79.s*(gapPlan79.upper-1048574)) (gapPlan79.s*(gapPlan79high.gap-1)) 2 (gapPlan79.price 2) 68524934262031600 gapPlan79_wit2=true := by decide +kernel
def gapPlan80 : Plan := ⟨5448921,5457514,35000,2352,790,561,7007832041,22985749⟩
theorem gapPlan80_q1 : Ticket gapPlan80 1 2339745860066905613 ⟨2976034263372816,1606109364054,535369788018,0⟩ ⟨2977815707151216,50882200614,16960733538,0⟩ := by decide +kernel
theorem gapPlan80_q2 : Ticket gapPlan80 2 4679491720133811226 ⟨5952068397258936,3212218661166,1070739553722,0⟩ ⟨5955631284815736,101764334286,33921444762,0⟩ := by decide +kernel
theorem gapPlan80_deg : gapPlan80.degree ≤ 13374 := by decide +kernel
def gapPlan80high : Plan := ⟨5448921,5457514,36500,1000,341,240,2979984319,3685687⟩
theorem gapPlan80high_q1 : Ticket gapPlan80high 1 160682852715115663 ⟨86811106778400,198235618200,66078539400,0⟩ ⟨86949431129280,76065565320,25355188440,0⟩ := by decide +kernel
theorem gapPlan80high_q2 : Ticket gapPlan80high 2 321365705430231326 ⟨173622189996612,396471184038,132157061346,0⟩ ⟨173898838698372,152131078278,50710359426,0⟩ := by decide +kernel
def gapPlan80_wit1 : B6407IntFarkas.CapWitness := ⟨true,162,1049074074,640,760,432051,1706823445,1136484196,0,0⟩
theorem gapPlan80_allow1 : Binary6407NativeCaps.allowance (gapPlan80.m-gapPlan80.tilt) gapPlan80.degree (gapPlan80.weight+gapPlan80.s*(gapPlan80.upper-1048574)) (gapPlan80.s*(gapPlan80high.gap-1)) 1 (gapPlan80.price 1) 39316147284884337 gapPlan80_wit1=true := by decide +kernel
def gapPlan80_wit2 : B6407IntFarkas.CapWitness := ⟨true,162,1049074074,640,760,432051,1706823445,2272968392,0,0⟩
theorem gapPlan80_allow2 : Binary6407NativeCaps.allowance (gapPlan80.m-gapPlan80.tilt) gapPlan80.degree (gapPlan80.weight+gapPlan80.s*(gapPlan80.upper-1048574)) (gapPlan80.s*(gapPlan80high.gap-1)) 2 (gapPlan80.price 2) 78632294569768674 gapPlan80_wit2=true := by decide +kernel
def gapPlan81 : Plan := ⟨5457515,5465104,35000,2054,700,495,6116534547,25300601⟩
theorem gapPlan81_q1 : Ticket gapPlan81 1 2259913715869480697 ⟨2514935364128448,1190027230200,396675743400,0⟩ ⟨2516136191131008,128041808760,42680602920,0⟩ := by decide +kernel
theorem gapPlan81_q2 : Ticket gapPlan81 2 4519827431738961394 ⟨5029870628846340,2380054415184,793351471728,0⟩ ⟨5032272282851460,256083572304,85361190768,0⟩ := by decide +kernel
theorem gapPlan81_deg : gapPlan81.degree ≤ 13374 := by decide +kernel
def gapPlan81high : Plan := ⟨5457515,5465104,36500,1000,341,240,2978162719,3705523⟩
theorem gapPlan81high_q1 : Ticket gapPlan81high 1 161582248585782652 ⟨87278446667568,199274270832,66424756944,0⟩ ⟨87416771018448,77104217952,25701405984,0⟩ := by decide +kernel
theorem gapPlan81high_q2 : Ticket gapPlan81high 2 323164497171565304 ⟨174556869774948,398548489302,132849496434,0⟩ ⟨174833518476708,154208383542,51402794514,0⟩ := by decide +kernel
def gapPlan81_wit1 : B6407IntFarkas.CapWitness := ⟨true,144,920807015,640,845,431966,1515783953,1098035967,0,0⟩
theorem gapPlan81_allow1 : Binary6407NativeCaps.allowance (gapPlan81.m-gapPlan81.tilt) gapPlan81.degree (gapPlan81.weight+gapPlan81.s*(gapPlan81.upper-1048574)) (gapPlan81.s*(gapPlan81high.gap-1)) 1 (gapPlan81.price 1) 38416751414217348 gapPlan81_wit1=true := by decide +kernel
def gapPlan81_wit2 : B6407IntFarkas.CapWitness := ⟨true,144,920807015,640,845,431966,1515783953,2196071934,0,0⟩
theorem gapPlan81_allow2 : Binary6407NativeCaps.allowance (gapPlan81.m-gapPlan81.tilt) gapPlan81.degree (gapPlan81.weight+gapPlan81.s*(gapPlan81.upper-1048574)) (gapPlan81.s*(gapPlan81high.gap-1)) 2 (gapPlan81.price 2) 76833502828434696 gapPlan81_wit2=true := by decide +kernel
def gapPlan82 : Plan := ⟨5465105,5471815,35000,1831,592,425,5448600256,27397108⟩
theorem gapPlan82_q1 : Ticket gapPlan82 1 2143427725154335113 ⟨2112654782284308,709879449870,236626483290,0⟩ ⟨2113468016543988,22415184990,7471728330,0⟩ := by decide +kernel
theorem gapPlan82_q2 : Ticket gapPlan82 2 4286855450308670226 ⟨4225309487451012,1419758874918,473252958306,0⟩ ⟨4226935955970372,44830345158,14943448386,0⟩ := by decide +kernel
theorem gapPlan82_deg : gapPlan82.degree ≤ 13374 := by decide +kernel
def gapPlan82high : Plan := ⟨5465105,5471815,36500,1000,340,240,2976552079,3780896⟩
theorem gapPlan82high_q1 : Ticket gapPlan82high 1 164700919726995650 ⟨88933701842748,106733885742,35577961914,0⟩ ⟨89081754061320,0,0,0⟩ := by decide +kernel
theorem gapPlan82high_q2 : Ticket gapPlan82high 2 329401839453991300 ⟨177867380157204,213467744646,71155914882,0⟩ ⟨178163484612240,0,0,0⟩ := by decide +kernel
def gapPlan82_wit1 : B6407IntFarkas.CapWitness := ⟨true,122,1613391463,320,942,431869,1286422428,1613422236,0,0⟩
theorem gapPlan82_allow1 : Binary6407NativeCaps.allowance (gapPlan82.m-gapPlan82.tilt) gapPlan82.degree (gapPlan82.weight+gapPlan82.s*(gapPlan82.upper-1048574)) (gapPlan82.s*(gapPlan82high.gap-1)) 1 (gapPlan82.price 1) 35298080273004350 gapPlan82_wit1=true := by decide +kernel
def gapPlan82_wit2 : B6407IntFarkas.CapWitness := ⟨true,122,1613391463,320,942,431869,1286422428,3226844472,0,0⟩
theorem gapPlan82_allow2 : Binary6407NativeCaps.allowance (gapPlan82.m-gapPlan82.tilt) gapPlan82.degree (gapPlan82.weight+gapPlan82.s*(gapPlan82.upper-1048574)) (gapPlan82.s*(gapPlan82high.gap-1)) 2 (gapPlan82.price 2) 70596160546008700 gapPlan82_wit2=true := by decide +kernel
def gapPlan83 : Plan := ⟨5471816,5477742,35000,1949,618,446,5796738167,22396110⟩
theorem gapPlan83_q1 : Ticket gapPlan83 1 1853975948146669501 ⟨1939745796979512,871254003420,290418001140,0⟩ ⟨1940710583949912,69701184540,23233728180,0⟩ := by decide +kernel
theorem gapPlan83_q2 : Ticket gapPlan83 2 3707951896293339002 ⟨3879491507340504,1742507969490,580835989830,0⟩ ⟨3881421081281304,139402331730,46467443910,0⟩ := by decide +kernel
theorem gapPlan83_deg : gapPlan83.degree ≤ 13374 := by decide +kernel
def gapPlan83high : Plan := ⟨5471816,5477742,36500,1000,340,240,2975129599,3899628⟩
theorem gapPlan83high_q1 : Ticket gapPlan83high 1 169894270388761496 ⟨91727263008492,109920415158,36640138386,0⟩ ⟨91873190874120,0,0,0⟩ := by decide +kernel
theorem gapPlan83high_q2 : Ticket gapPlan83high 2 339788540777522992 ⟨183454502488692,219840803478,73280267826,0⟩ ⟨183746358237840,0,0,0⟩ := by decide +kernel
def gapPlan83_wit1 : B6407IntFarkas.CapWitness := ⟨true,127,853383578,640,946,431865,1341733347,1243868869,0,0⟩
theorem gapPlan83_allow1 : Binary6407NativeCaps.allowance (gapPlan83.m-gapPlan83.tilt) gapPlan83.degree (gapPlan83.weight+gapPlan83.s*(gapPlan83.upper-1048574)) (gapPlan83.s*(gapPlan83high.gap-1)) 1 (gapPlan83.price 1) 30104729611238504 gapPlan83_wit1=true := by decide +kernel
def gapPlan83_wit2 : B6407IntFarkas.CapWitness := ⟨true,127,853383578,640,946,431865,1341733347,2487737738,0,0⟩
theorem gapPlan83_allow2 : Binary6407NativeCaps.allowance (gapPlan83.m-gapPlan83.tilt) gapPlan83.degree (gapPlan83.weight+gapPlan83.s*(gapPlan83.upper-1048574)) (gapPlan83.s*(gapPlan83high.gap-1)) 2 (gapPlan83.price 2) 60209459222477008 gapPlan83_wit2=true := by decide +kernel
def gapPlan84 : Plan := ⟨5477743,5482916,35000,1833,590,424,5449763059,18299483⟩
theorem gapPlan84_q1 : Ticket gapPlan84 1 1432092274918817772 ⟨1411301564990400,640031902578,213343967526,0⟩ ⟨1412143841575668,0,0,0⟩ := by decide +kernel
theorem gapPlan84_q2 : Ticket gapPlan84 2 2864184549837635544 ⟨2822603052850416,1280063771802,426687923934,0⟩ ⟨2824287606043188,0,0,0⟩ := by decide +kernel
theorem gapPlan84_deg : gapPlan84.degree ≤ 13374 := by decide +kernel
def gapPlan84high : Plan := ⟨5477743,5482916,36500,1000,340,240,2973887839,4051378⟩
theorem gapPlan84high_q1 : Ticket gapPlan84high 1 176482556759275751 ⟨95297681319492,113993081658,37997693886,0⟩ ⟨95440894074120,0,0,0⟩ := by decide +kernel
theorem gapPlan84high_q2 : Ticket gapPlan84high 2 352965113518551502 ⟨190595339110692,227986136478,75995378826,0⟩ ⟨190881764637840,0,0,0⟩ := by decide +kernel
def gapPlan84_wit1 : B6407IntFarkas.CapWitness := ⟨true,121,806590874,640,989,431822,1282308021,1305042748,0,0⟩
theorem gapPlan84_allow1 : Binary6407NativeCaps.allowance (gapPlan84.m-gapPlan84.tilt) gapPlan84.degree (gapPlan84.weight+gapPlan84.s*(gapPlan84.upper-1048574)) (gapPlan84.s*(gapPlan84high.gap-1)) 1 (gapPlan84.price 1) 23516443240724249 gapPlan84_wit1=true := by decide +kernel
def gapPlan84_wit2 : B6407IntFarkas.CapWitness := ⟨true,121,806590874,640,989,431822,1282308021,2610085496,0,0⟩
theorem gapPlan84_allow2 : Binary6407NativeCaps.allowance (gapPlan84.m-gapPlan84.tilt) gapPlan84.degree (gapPlan84.weight+gapPlan84.s*(gapPlan84.upper-1048574)) (gapPlan84.s*(gapPlan84high.gap-1)) 2 (gapPlan84.price 2) 47032886481448498 gapPlan84_wit2=true := by decide +kernel
def gapPlan85 : Plan := ⟨5482917,5487474,35000,1734,526,384,5152905719,15202683⟩
theorem gapPlan85_q1 : Ticket gapPlan85 1 1104460225638639284 ⟨1021894460851680,612628771266,204209590422,0⟩ ⟨1022548359513120,90079051266,30026350422,0⟩ := by decide +kernel
theorem gapPlan85_q2 : Ticket gapPlan85 2 2208920451277278568 ⟨2043788854477584,1225257503724,408419167908,0⟩ ⟨2045096651800464,180158063724,60052687908,0⟩ := by decide +kernel
theorem gapPlan85_deg : gapPlan85.degree ≤ 13374 := by decide +kernel
def gapPlan85high : Plan := ⟨5482917,5487474,36500,1000,340,240,2972793919,4189636⟩
theorem gapPlan85high_q1 : Ticket gapPlan85high 1 182527762862162252 ⟨98550655914828,117703649862,39234549954,0⟩ ⟨98691394957320,0,0,0⟩ := by decide +kernel
theorem gapPlan85high_q2 : Ticket gapPlan85high 2 365055525724324504 ⟨197101288301364,235407272886,78469090962,0⟩ ⟨197382766404240,0,0,0⟩ := by decide +kernel
def gapPlan85_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1497523815,320,1058,431753,1146356632,1497552378,0,0⟩
theorem gapPlan85_allow1 : Binary6407NativeCaps.allowance (gapPlan85.m-gapPlan85.tilt) gapPlan85.degree (gapPlan85.weight+gapPlan85.s*(gapPlan85.upper-1048574)) (gapPlan85.s*(gapPlan85high.gap-1)) 1 (gapPlan85.price 1) 17471237137837748 gapPlan85_wit1=true := by decide +kernel
def gapPlan85_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1497523815,320,1058,431753,1146356632,2995104756,0,0⟩
theorem gapPlan85_allow2 : Binary6407NativeCaps.allowance (gapPlan85.m-gapPlan85.tilt) gapPlan85.degree (gapPlan85.weight+gapPlan85.s*(gapPlan85.upper-1048574)) (gapPlan85.s*(gapPlan85high.gap-1)) 2 (gapPlan85.price 2) 34942474275675496 gapPlan85_wit2=true := by decide +kernel
def gapPlan86 : Plan := ⟨5487475,5491486,35000,1574,469,344,4675871751,13877847⟩
theorem gapPlan86_q1 : Ticket gapPlan86 1 910178972664165549 ⟨762612325435656,408862599300,136287533100,0⟩ ⟨763093789084296,29973359700,9991119900,0⟩ := by decide +kernel
theorem gapPlan86_q2 : Ticket gapPlan86 2 1820357945328331098 ⟨1525224595913268,817725170322,272575056774,0⟩ ⟨1526187523210548,59946691122,19982230374,0⟩ := by decide +kernel
theorem gapPlan86_deg : gapPlan86.degree ≤ 13374 := by decide +kernel
def gapPlan86high : Plan := ⟨5487475,5491486,35750,994,303,220,2953134487,4453256⟩
theorem gapPlan86high_q1 : Ticket gapPlan86high 1 186016035867506370 ⟨98531727800652,212016769758,70672256586,0⟩ ⟨98655175647852,113113824318,37704608106,0⟩ := by decide +kernel
theorem gapPlan86high_q2 : Ticket gapPlan86high 2 372032071735012740 ⟨197063433470544,424033492860,141344497620,0⟩ ⟨197310329164944,226227601980,75409200660,0⟩ := by decide +kernel
def gapPlan86_wit1 : B6407IntFarkas.CapWitness := ⟨true,94,1351876608,320,1208,431603,1004938472,1675949634,0,0⟩
theorem gapPlan86_allow1 : Binary6407NativeCaps.allowance (gapPlan86.m-gapPlan86.tilt) gapPlan86.degree (gapPlan86.weight+gapPlan86.s*(gapPlan86.upper-1048574)) (gapPlan86.s*(gapPlan86high.gap-1)) 1 (gapPlan86.price 1) 13982964132493630 gapPlan86_wit1=true := by decide +kernel
def gapPlan86_wit2 : B6407IntFarkas.CapWitness := ⟨true,94,1351876608,320,1208,431603,1004938472,3351899268,0,0⟩
theorem gapPlan86_allow2 : Binary6407NativeCaps.allowance (gapPlan86.m-gapPlan86.tilt) gapPlan86.degree (gapPlan86.weight+gapPlan86.s*(gapPlan86.upper-1048574)) (gapPlan86.s*(gapPlan86high.gap-1)) 2 (gapPlan86.price 2) 27965928264987260 gapPlan86_wit2=true := by decide +kernel
def gapPlan87 : Plan := ⟨5491487,5495062,35000,1668,496,364,4953795575,13256628⟩
theorem gapPlan87_q1 : Ticket gapPlan87 1 920962734294200626 ⟨817372756859748,471178177254,157059392418,0⟩ ⟨817944825573828,21895560054,7298520018,0⟩ := by decide +kernel
theorem gapPlan87_q2 : Ticket gapPlan87 2 1841925468588401252 ⟨1634745452054028,942356320434,314118773478,0⟩ ⟨1635889589482188,43791086034,14597028678,0⟩ := by decide +kernel
theorem gapPlan87_deg : gapPlan87.degree ≤ 13374 := by decide +kernel
def gapPlan87high : Plan := ⟨5491487,5495062,35750,915,257,191,2717319599,4960175⟩
theorem gapPlan87high_q1 : Ticket gapPlan87high 1 185893587397005332 ⟨89764678948476,82182855114,27394285038,0⟩ ⟨89854346186076,15139565514,5046521838,0⟩ := by decide +kernel
theorem gapPlan87high_q2 : Ticket gapPlan87high 2 371787174794010664 ⟨179529339796560,164365694244,54788564748,0⟩ ⟨179708674271760,30279115044,10093038348,0⟩ := by decide +kernel
def gapPlan87_wit1 : B6407IntFarkas.CapWitness := ⟨true,100,1431830528,320,1138,431673,1061046761,1576388270,0,0⟩
theorem gapPlan87_allow1 : Binary6407NativeCaps.allowance (gapPlan87.m-gapPlan87.tilt) gapPlan87.degree (gapPlan87.weight+gapPlan87.s*(gapPlan87.upper-1048574)) (gapPlan87.s*(gapPlan87high.gap-1)) 1 (gapPlan87.price 1) 14105412602994668 gapPlan87_wit1=true := by decide +kernel
def gapPlan87_wit2 : B6407IntFarkas.CapWitness := ⟨true,100,1431830528,320,1138,431673,1061046761,3152776540,0,0⟩
theorem gapPlan87_allow2 : Binary6407NativeCaps.allowance (gapPlan87.m-gapPlan87.tilt) gapPlan87.degree (gapPlan87.weight+gapPlan87.s*(gapPlan87.upper-1048574)) (gapPlan87.s*(gapPlan87high.gap-1)) 2 (gapPlan87.price 2) 28210825205989336 gapPlan87_wit2=true := by decide +kernel
def gapPlan88 : Plan := ⟨5495063,5498227,35000,1565,448,332,4646533839,12480122⟩
theorem gapPlan88_q1 : Ticket gapPlan88 1 804099886730295826 ⟨666354723044148,359204849784,119734949928,0⟩ ⟨666811833621108,11979143064,3993047688,0⟩ := by decide +kernel
theorem gapPlan88_q2 : Ticket gapPlan88 2 1608199773460591652 ⟨1332709392688332,718409671992,239469890664,0⟩ ⟨1333623613842252,23958258552,7986086184,0⟩ := by decide +kernel
theorem gapPlan88_deg : gapPlan88.degree ≤ 13374 := by decide +kernel
def gapPlan88high : Plan := ⟨5495063,5498227,35750,883,243,181,2621603830,5229732⟩
theorem gapPlan88high_q1 : Ticket gapPlan88high 1 187967821933200898 ⟨87382088653116,188589912210,62863304070,0⟩ ⟨87461236180956,130636227330,43545409110,0⟩ := by decide +kernel
theorem gapPlan88high_q2 : Ticket gapPlan88high 2 375935643866401796 ⟨174764160594732,377179788834,125726596278,0⟩ ⟨174922455650412,261272419074,87090806358,0⟩ := by decide +kernel
def gapPlan88_wit1 : B6407IntFarkas.CapWitness := ⟨true,91,1327969076,320,1246,431565,961249559,1730600165,0,0⟩
theorem gapPlan88_allow1 : Binary6407NativeCaps.allowance (gapPlan88.m-gapPlan88.tilt) gapPlan88.degree (gapPlan88.weight+gapPlan88.s*(gapPlan88.upper-1048574)) (gapPlan88.s*(gapPlan88high.gap-1)) 1 (gapPlan88.price 1) 12031178066799102 gapPlan88_wit1=true := by decide +kernel
def gapPlan88_wit2 : B6407IntFarkas.CapWitness := ⟨true,91,1327969076,320,1246,431565,961249559,3461200330,0,0⟩
theorem gapPlan88_allow2 : Binary6407NativeCaps.allowance (gapPlan88.m-gapPlan88.tilt) gapPlan88.degree (gapPlan88.weight+gapPlan88.s*(gapPlan88.upper-1048574)) (gapPlan88.s*(gapPlan88high.gap-1)) 2 (gapPlan88.price 2) 24062356133598204 gapPlan88_wit2=true := by decide +kernel
def gapPlan89 : Plan := ⟨5498228,5501105,35000,1653,454,340,4906515295,13883446⟩
theorem gapPlan89_q1 : Ticket gapPlan89 1 933249625780283888 ⟨812653022651856,399600649368,133200216456,0⟩ ⟨813172679630256,19112658408,6370886136,0⟩ := by decide +kernel
theorem gapPlan89_q2 : Ticket gapPlan89 2 1866499251560567776 ⟨1625305986762864,799201271142,266400423714,0⟩ ⟨1626345300719664,38225289222,12741763074,0⟩ := by decide +kernel
theorem gapPlan89_deg : gapPlan89.degree ≤ 13374 := by decide +kernel
def gapPlan89high : Plan := ⟨5498228,5501105,35750,887,260,191,2633207770,5065811⟩
theorem gapPlan89high_q1 : Ticket gapPlan89high 1 186444412054025747 ⟨87737818181568,111256396128,37085465376,0⟩ ⟨87822573804768,45491688288,15163896096,0⟩ := by decide +kernel
theorem gapPlan89high_q2 : Ticket gapPlan89high 2 372888824108051494 ⟨175475619040500,222512770854,74170923618,0⟩ ⟨175645130286900,90983355174,30327785058,0⟩ := by decide +kernel
def gapPlan89_wit1 : B6407IntFarkas.CapWitness := ⟨true,92,1385588327,320,1233,431578,973728066,1711991562,0,0⟩
theorem gapPlan89_allow1 : Binary6407NativeCaps.allowance (gapPlan89.m-gapPlan89.tilt) gapPlan89.degree (gapPlan89.weight+gapPlan89.s*(gapPlan89.upper-1048574)) (gapPlan89.s*(gapPlan89high.gap-1)) 1 (gapPlan89.price 1) 13554587945974253 gapPlan89_wit1=true := by decide +kernel
def gapPlan89_wit2 : B6407IntFarkas.CapWitness := ⟨true,92,1385588327,320,1233,431578,973728066,3423983124,0,0⟩
theorem gapPlan89_allow2 : Binary6407NativeCaps.allowance (gapPlan89.m-gapPlan89.tilt) gapPlan89.degree (gapPlan89.weight+gapPlan89.s*(gapPlan89.upper-1048574)) (gapPlan89.s*(gapPlan89high.gap-1)) 2 (gapPlan89.price 2) 27109175891948506 gapPlan89_wit2=true := by decide +kernel
def gapPlan90 : Plan := ⟨5501106,5503751,35000,1942,536,401,5763319604,14776022⟩
theorem gapPlan90_q1 : Ticket gapPlan90 1 1168717032805841907 ⟨1196295532532196,614775870396,204925290132,0⟩ ⟨1197147207412572,0,0,0⟩ := by decide +kernel
theorem gapPlan90_q2 : Ticket gapPlan90 2 2337434065611683814 ⟨2392590984091908,1229551701012,409850567004,0⟩ ⟨2394294333879180,0,0,0⟩ := by decide +kernel
theorem gapPlan90_deg : gapPlan90.degree ≤ 13374 := by decide +kernel
def gapPlan90high : Plan := ⟨5501106,5503751,36500,800,220,160,2374294559,5612405⟩
theorem gapPlan90high_q1 : Ticket gapPlan90high 1 182699460523154387 ⟨76946757033936,998859711204,332953237068,0⟩ ⟨77005547606256,956920898484,318973632828,0⟩ := by decide +kernel
theorem gapPlan90high_q2 : Ticket gapPlan90high 2 365398921046308774 ⟨153893500355820,1997719244730,665906414910,0⟩ ⟨154011081500460,1913841619290,637947206430,0⟩ := by decide +kernel
def gapPlan90_wit1 : B6407IntFarkas.CapWitness := ⟨true,110,1630221108,320,1039,431772,1167579716,1630252202,0,0⟩
theorem gapPlan90_allow1 : Binary6407NativeCaps.allowance (gapPlan90.m-gapPlan90.tilt) gapPlan90.degree (gapPlan90.weight+gapPlan90.s*(gapPlan90.upper-1048574)) (gapPlan90.s*(gapPlan90high.gap-1)) 1 (gapPlan90.price 1) 17299539476845613 gapPlan90_wit1=true := by decide +kernel
def gapPlan90_wit2 : B6407IntFarkas.CapWitness := ⟨true,110,1630221108,320,1039,431772,1167579716,3260504404,0,0⟩
theorem gapPlan90_allow2 : Binary6407NativeCaps.allowance (gapPlan90.m-gapPlan90.tilt) gapPlan90.degree (gapPlan90.weight+gapPlan90.s*(gapPlan90.upper-1048574)) (gapPlan90.s*(gapPlan90high.gap-1)) 2 (gapPlan90.price 2) 34599078953691226 gapPlan90_wit2=true := by decide +kernel
def gapPlan91 : Plan := ⟨5503752,5506080,35000,1884,520,389,5590285075,13378059⟩
theorem gapPlan91_q1 : Ticket gapPlan91 1 1026666451864401205 ⟨1019367584466696,540922407084,180307469028,0⟩ ⟨1020158752065600,0,0,0⟩ := by decide +kernel
theorem gapPlan91_q2 : Ticket gapPlan91 2 2053332903728802410 ⟨2038735092725796,1081844775576,360614925192,0⟩ ⟨2040317427949332,0,0,0⟩ := by decide +kernel
theorem gapPlan91_deg : gapPlan91.degree ≤ 13374 := by decide +kernel
def gapPlan91high : Plan := ⟨5503752,5506080,36500,800,220,160,2373921919,5676680⟩
theorem gapPlan91high_q1 : Ticket gapPlan91high 1 184788511755955984 ⟨77828099176236,1010279964654,336759988218,0⟩ ⟨77886889748556,968341151934,322780383978,0⟩ := by decide +kernel
theorem gapPlan91high_q2 : Ticket gapPlan91high 2 369577023511911968 ⟨155656184640420,2020559751630,673519917210,0⟩ ⟨155773765785060,1936682126190,645560708730,0⟩ := by decide +kernel
def gapPlan91_wit1 : B6407IntFarkas.CapWitness := ⟨true,106,1581619610,320,1077,431734,1133641804,1581649777,0,0⟩
theorem gapPlan91_allow1 : Binary6407NativeCaps.allowance (gapPlan91.m-gapPlan91.tilt) gapPlan91.degree (gapPlan91.weight+gapPlan91.s*(gapPlan91.upper-1048574)) (gapPlan91.s*(gapPlan91high.gap-1)) 1 (gapPlan91.price 1) 15210488244044016 gapPlan91_wit1=true := by decide +kernel
def gapPlan91_wit2 : B6407IntFarkas.CapWitness := ⟨true,106,1581619610,320,1077,431734,1133641804,3163299554,0,0⟩
theorem gapPlan91_allow2 : Binary6407NativeCaps.allowance (gapPlan91.m-gapPlan91.tilt) gapPlan91.degree (gapPlan91.weight+gapPlan91.s*(gapPlan91.upper-1048574)) (gapPlan91.s*(gapPlan91high.gap-1)) 2 (gapPlan91.price 2) 30420976488088032 gapPlan91_wit2=true := by decide +kernel
def gapPlan92 : Plan := ⟨5506081,5508224,35000,1850,504,378,5488502223,15581227⟩
theorem gapPlan92_q1 : Ticket gapPlan92 1 1169431979185379573 ⟨1138558861717272,917691708564,305897236188,0⟩ ⟨1139282414076312,392258539764,130752846588,0⟩ := by decide +kernel
theorem gapPlan92_q2 : Ticket gapPlan92 2 2338863958370759146 ⟨2277117650353500,1835383359690,611794453230,0⟩ ⟨2278564755071580,784517022090,261505674030,0⟩ := by decide +kernel
theorem gapPlan92_deg : gapPlan92.degree ≤ 13374 := by decide +kernel
def gapPlan92high : Plan := ⟨5506081,5508224,36500,800,220,160,2373578879,5616201⟩
theorem gapPlan92high_q1 : Ticket gapPlan92high 1 182822838825669457 ⟨76998807983328,999534176892,333178058964,0⟩ ⟨77057598555648,957595364172,319198454724,0⟩ := by decide +kernel
theorem gapPlan92high_q2 : Ticket gapPlan92high 2 365645677651338914 ⟨153997602254604,1999068176106,666356058702,0⟩ ⟨154115183399244,1915190550666,638396850222,0⟩ := by decide +kernel
def gapPlan92_wit1 : B6407IntFarkas.CapWitness := ⟨true,104,1547226317,320,1096,431715,1099649612,1547255828,0,0⟩
theorem gapPlan92_allow1 : Binary6407NativeCaps.allowance (gapPlan92.m-gapPlan92.tilt) gapPlan92.degree (gapPlan92.weight+gapPlan92.s*(gapPlan92.upper-1048574)) (gapPlan92.s*(gapPlan92high.gap-1)) 1 (gapPlan92.price 1) 17176161174330543 gapPlan92_wit1=true := by decide +kernel
def gapPlan92_wit2 : B6407IntFarkas.CapWitness := ⟨true,104,1547226317,320,1096,431715,1099649612,3094511656,0,0⟩
theorem gapPlan92_allow2 : Binary6407NativeCaps.allowance (gapPlan92.m-gapPlan92.tilt) gapPlan92.degree (gapPlan92.weight+gapPlan92.s*(gapPlan92.upper-1048574)) (gapPlan92.s*(gapPlan92high.gap-1)) 2 (gapPlan92.price 2) 34352322348661086 gapPlan92_wit2=true := by decide +kernel
def gapPlan93 : Plan := ⟨5508225,5510197,35000,1910,518,389,5665715634,17423262⟩
theorem gapPlan93_q1 : Ticket gapPlan93 1 1348316683672751668 ⟨1354559252398368,999879327108,333293109036,0⟩ ⟨1355352438911328,426143291508,142047763836,0⟩ := by decide +kernel
theorem gapPlan93_q2 : Ticket gapPlan93 2 2696633367345503336 ⟨2709118427044032,1999758598254,666586199418,0⟩ ⟨2710704800069952,852286527054,284095509018,0⟩ := by decide +kernel
theorem gapPlan93_deg : gapPlan93.degree ≤ 13374 := by decide +kernel
def gapPlan93high : Plan := ⟨5508225,5510197,36500,800,220,160,2373263199,5537860⟩
theorem gapPlan93high_q1 : Ticket gapPlan93high 1 180276606828801492 ⟨75924592117596,985614704694,328538234898,0⟩ ⟨75983382689916,943675891974,314558630658,0⟩ := by decide +kernel
theorem gapPlan93high_q2 : Ticket gapPlan93high 2 360553213657602984 ⟨151849170523140,1971229231710,657076410570,0⟩ ⟨151966751667780,1887351606270,629117202090,0⟩ := by decide +kernel
def gapPlan93_wit1 : B6407IntFarkas.CapWitness := ⟨true,106,1595355956,320,1077,431734,1129386743,1595386385,0,0⟩
theorem gapPlan93_allow1 : Binary6407NativeCaps.allowance (gapPlan93.m-gapPlan93.tilt) gapPlan93.degree (gapPlan93.weight+gapPlan93.s*(gapPlan93.upper-1048574)) (gapPlan93.s*(gapPlan93high.gap-1)) 1 (gapPlan93.price 1) 19722393171198508 gapPlan93_wit1=true := by decide +kernel
def gapPlan93_wit2 : B6407IntFarkas.CapWitness := ⟨true,106,1595355956,320,1077,431734,1129386743,3190772770,0,0⟩
theorem gapPlan93_allow2 : Binary6407NativeCaps.allowance (gapPlan93.m-gapPlan93.tilt) gapPlan93.degree (gapPlan93.weight+gapPlan93.s*(gapPlan93.upper-1048574)) (gapPlan93.s*(gapPlan93high.gap-1)) 2 (gapPlan93.price 2) 39444786342397016 gapPlan93_wit2=true := by decide +kernel
def gapPlan94 : Plan := ⟨5510198,5511919,35000,1731,465,350,5134092881,16230789⟩
theorem gapPlan94_q1 : Ticket gapPlan94 1 1135114211285421326 ⟨1032280048192140,701830511820,233943503940,0⟩ ⟨1032865419436140,281843989020,93947996340,0⟩ := by decide +kernel
theorem gapPlan94_q2 : Ticket gapPlan94 2 2270228422570842652 ⟨2064560032777488,1403660981520,467886993840,0⟩ ⟨2065730775265488,563687935920,187895978640,0⟩ := by decide +kernel
theorem gapPlan94_deg : gapPlan94.degree ≤ 13374 := by decide +kernel
def gapPlan94high : Plan := ⟨5510198,5511919,36500,850,230,165,2521212844,5328250⟩
theorem gapPlan94high_q1 : Ticket gapPlan94high 1 183456501322879946 ⟨81915756327696,1697530171644,565843390548,0⟩ ⟨81985307542416,1649575938924,549858646308,0⟩ := by decide +kernel
theorem gapPlan94high_q2 : Ticket gapPlan94high 2 366913002645759892 ⟨163831497279120,3395060025030,1131686675010,0⟩ ⟨163970599708560,3299151559590,1099717186530,0⟩ := by decide +kernel
def gapPlan94_wit1 : B6407IntFarkas.CapWitness := ⟨true,96,1441896858,320,1184,431627,1016879108,1641393971,0,0⟩
theorem gapPlan94_allow1 : Binary6407NativeCaps.allowance (gapPlan94.m-gapPlan94.tilt) gapPlan94.degree (gapPlan94.weight+gapPlan94.s*(gapPlan94.upper-1048574)) (gapPlan94.s*(gapPlan94high.gap-1)) 1 (gapPlan94.price 1) 16542498677120054 gapPlan94_wit1=true := by decide +kernel
def gapPlan94_wit2 : B6407IntFarkas.CapWitness := ⟨true,96,1441896858,320,1184,431627,1016879108,3282787942,0,0⟩
theorem gapPlan94_allow2 : Binary6407NativeCaps.allowance (gapPlan94.m-gapPlan94.tilt) gapPlan94.degree (gapPlan94.weight+gapPlan94.s*(gapPlan94.upper-1048574)) (gapPlan94.s*(gapPlan94high.gap-1)) 2 (gapPlan94.price 2) 33084997354240108 gapPlan94_wit2=true := by decide +kernel
def gapPlan95 : Plan := ⟨5511920,5513485,35000,1786,481,362,5296668205,16668529⟩
theorem gapPlan95_q1 : Ticket gapPlan95 1 1203722213622718052 ⟨1129768410177768,534666369852,178222123284,0⟩ ⟨1130412863160168,71043524892,23681174964,0⟩ := by decide +kernel
theorem gapPlan95_q2 : Ticket gapPlan95 2 2407444427245436104 ⟨2259536752569852,1069332708834,356444236278,0⟩ ⟨2260825658534652,142087018914,47362339638,0⟩ := by decide +kernel
theorem gapPlan95_deg : gapPlan95.degree ≤ 13374 := by decide +kernel
def gapPlan95high : Plan := ⟨5511920,5513485,36500,800,220,160,2372737119,5604528⟩
theorem gapPlan95high_q1 : Ticket gapPlan95high 1 182443419537121523 ⟨76838747200332,997460141598,332486713866,0⟩ ⟨76897537772652,955521328878,318507109626,0⟩ := by decide +kernel
theorem gapPlan95high_q2 : Ticket gapPlan95high 2 364886839074243046 ⟨153677480688612,1994920105518,664973368506,0⟩ ⟨153795061833252,1911042480078,637014160026,0⟩ := by decide +kernel
def gapPlan95_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,1488820634,320,1149,431662,1050842999,1592152152,0,0⟩
theorem gapPlan95_allow1 : Binary6407NativeCaps.allowance (gapPlan95.m-gapPlan95.tilt) gapPlan95.degree (gapPlan95.weight+gapPlan95.s*(gapPlan95.upper-1048574)) (gapPlan95.s*(gapPlan95high.gap-1)) 1 (gapPlan95.price 1) 17555580462878477 gapPlan95_wit1=true := by decide +kernel
def gapPlan95_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,1488820634,320,1149,431662,1050842999,3184304304,0,0⟩
theorem gapPlan95_allow2 : Binary6407NativeCaps.allowance (gapPlan95.m-gapPlan95.tilt) gapPlan95.degree (gapPlan95.weight+gapPlan95.s*(gapPlan95.upper-1048574)) (gapPlan95.s*(gapPlan95high.gap-1)) 2 (gapPlan95.price 2) 35111160925756954 gapPlan95_wit2=true := by decide +kernel
def gapPlan96 : Plan := ⟨5513486,5514926,35000,2172,567,430,6440647363,16405616⟩
theorem gapPlan96_q1 : Ticket gapPlan96 1 1428400794220877850 ⟨1623628610036868,817358893434,272452964478,0⟩ ⟨1624757013688068,28253302794,9417767598,0⟩ := by decide +kernel
theorem gapPlan96_q2 : Ticket gapPlan96 2 2856801588441755700 ⟨3247257121093056,1634717739132,544905913044,0⟩ ⟨3249513928395456,56506557852,18835519284,0⟩ := by decide +kernel
theorem gapPlan96_deg : gapPlan96.degree ≤ 13374 := by decide +kernel
def gapPlan96high : Plan := ⟨5513486,5514926,36500,800,220,160,2372506559,5520484⟩
theorem gapPlan96high_q1 : Ticket gapPlan96high 1 179711859870309273 ⟨75686331502044,982527371766,327509123922,0⟩ ⟨75745122074364,940588559046,313529519682,0⟩ := by decide +kernel
theorem gapPlan96high_q2 : Ticket gapPlan96high 2 359423719740618546 ⟨151372649292036,1965054565854,655018188618,0⟩ ⟨151490230436676,1881176940414,627058980138,0⟩ := by decide +kernel
def gapPlan96_wit1 : B6407IntFarkas.CapWitness := ⟨true,116,897292698,640,1028,431783,1233495996,1360813805,0,0⟩
theorem gapPlan96_allow1 : Binary6407NativeCaps.allowance (gapPlan96.m-gapPlan96.tilt) gapPlan96.degree (gapPlan96.weight+gapPlan96.s*(gapPlan96.upper-1048574)) (gapPlan96.s*(gapPlan96high.gap-1)) 1 (gapPlan96.price 1) 20287140129690727 gapPlan96_wit1=true := by decide +kernel
def gapPlan96_wit2 : B6407IntFarkas.CapWitness := ⟨true,116,897292698,640,1028,431783,1233495996,2721627610,0,0⟩
theorem gapPlan96_allow2 : Binary6407NativeCaps.allowance (gapPlan96.m-gapPlan96.tilt) gapPlan96.degree (gapPlan96.weight+gapPlan96.s*(gapPlan96.upper-1048574)) (gapPlan96.s*(gapPlan96high.gap-1)) 2 (gapPlan96.price 2) 40574280259381454 gapPlan96_wit2=true := by decide +kernel
def gapPlan97 : Plan := ⟨5514927,5516252,35000,1867,483,367,5535708483,19734518⟩
theorem gapPlan97_q1 : Ticket gapPlan97 1 1472657719711190347 ⟨1437740768362932,717265986210,239088662070,0⟩ ⟨1438451511616212,224078848290,74692949430,0⟩ := by decide +kernel
theorem gapPlan97_q2 : Ticket gapPlan97 2 2945315439422380694 ⟨2875481463865020,1434531937158,478177312386,0⟩ ⟨2876902950371580,448157661318,149385887106,0⟩ := by decide +kernel
theorem gapPlan97_deg : gapPlan97.degree ≤ 13374 := by decide +kernel
def gapPlan97high : Plan := ⟨5514927,5516252,36500,800,220,160,2372294399,5502785⟩
theorem gapPlan97high_q1 : Ticket gapPlan97high 1 179136601965186138 ⟨75443641893696,979382648844,326460882948,0⟩ ⟨75502432466016,937443836124,312481278708,0⟩ := by decide +kernel
theorem gapPlan97high_q2 : Ticket gapPlan97high 2 358273203930372276 ⟨150887270075340,1958765120010,652921706670,0⟩ ⟨151004851219980,1874887494570,624962498190,0⟩ := by decide +kernel
def gapPlan97_wit1 : B6407IntFarkas.CapWitness := ⟨true,99,1538680423,320,1149,431662,1055098771,1592152152,0,0⟩
theorem gapPlan97_allow1 : Binary6407NativeCaps.allowance (gapPlan97.m-gapPlan97.tilt) gapPlan97.degree (gapPlan97.weight+gapPlan97.s*(gapPlan97.upper-1048574)) (gapPlan97.s*(gapPlan97high.gap-1)) 1 (gapPlan97.price 1) 20862398034813862 gapPlan97_wit1=true := by decide +kernel
def gapPlan97_wit2 : B6407IntFarkas.CapWitness := ⟨true,99,1538680423,320,1149,431662,1055098771,3184304304,0,0⟩
theorem gapPlan97_allow2 : Binary6407NativeCaps.allowance (gapPlan97.m-gapPlan97.tilt) gapPlan97.degree (gapPlan97.weight+gapPlan97.s*(gapPlan97.upper-1048574)) (gapPlan97.s*(gapPlan97high.gap-1)) 2 (gapPlan97.price 2) 41724796069627724 gapPlan97_wit2=true := by decide +kernel
def gapPlan98 : Plan := ⟨5516253,5517423,35000,2004,524,397,5941487760,17243911⟩
theorem gapPlan98_q1 : Ticket gapPlan98 1 1385700485586466237 ⟨1453750180445592,1051806267720,350602089240,0⟩ ⟨1454637582659832,430560091800,143520030600,0⟩ := by decide +kernel
theorem gapPlan98_q2 : Ticket gapPlan98 2 2771400971172932474 ⟨2907500276576460,2103612476004,701204158668,0⟩ ⟨2909275081004940,861120124164,287040041388,0⟩ := by decide +kernel
theorem gapPlan98_deg : gapPlan98.degree ≤ 13374 := by decide +kernel
def gapPlan98high : Plan := ⟨5516253,5517423,36500,800,220,160,2372107039,5537287⟩
theorem gapPlan98high_q1 : Ticket gapPlan98high 1 180257971118817040 ⟨75916735111800,985512895200,328504298400,0⟩ ⟨75975525684120,943574082480,314524694160,0⟩ := by decide +kernel
theorem gapPlan98high_q2 : Ticket gapPlan98high 2 360515942237634080 ⟨151833456511548,1971025612722,657008537574,0⟩ ⟨151951037656188,1887147987282,629049329094,0⟩ := by decide +kernel
def gapPlan98_wit1 : B6407IntFarkas.CapWitness := ⟨true,108,1656592794,320,1058,431753,1142101758,1656624391,0,0⟩
theorem gapPlan98_allow1 : Binary6407NativeCaps.allowance (gapPlan98.m-gapPlan98.tilt) gapPlan98.degree (gapPlan98.weight+gapPlan98.s*(gapPlan98.upper-1048574)) (gapPlan98.s*(gapPlan98high.gap-1)) 1 (gapPlan98.price 1) 19741028881182960 gapPlan98_wit1=true := by decide +kernel
def gapPlan98_wit2 : B6407IntFarkas.CapWitness := ⟨true,108,1656592794,320,1058,431753,1142101758,3313248782,0,0⟩
theorem gapPlan98_allow2 : Binary6407NativeCaps.allowance (gapPlan98.m-gapPlan98.tilt) gapPlan98.degree (gapPlan98.weight+gapPlan98.s*(gapPlan98.upper-1048574)) (gapPlan98.s*(gapPlan98high.gap-1)) 2 (gapPlan98.price 2) 39482057762365920 gapPlan98_wit2=true := by decide +kernel
def gapPlan99 : Plan := ⟨5517424,5518506,35000,2221,567,432,6584302243,18069375⟩
theorem gapPlan99_q1 : Ticket gapPlan99 1 1598614940714088856 ⟨1853033946582336,1429415323182,476471774394,0⟩ ⟨1854217068902016,618986785662,206328928554,0⟩ := by decide +kernel
theorem gapPlan99_q2 : Ticket gapPlan99 2 3197229881428177712 ⟨3706067790601308,2858830569198,952943523066,0⟩ ⟨3708434035240668,1237973494158,412657831386,0⟩ := by decide +kernel
theorem gapPlan99_deg : gapPlan99.degree ≤ 13374 := by decide +kernel
def gapPlan99high : Plan := ⟨5517424,5518506,36500,850,230,165,2520125989,5159584⟩
theorem gapPlan99high_q1 : Ticket gapPlan99high 1 177659175423212438 ⟨79322302034544,1643850867816,547950289272,0⟩ ⟨79391853249264,1595896635096,531965545032,0⟩ := by decide +kernel
theorem gapPlan99high_q2 : Ticket gapPlan99high 2 355318350846424876 ⟨158644588692816,3287701417374,1095900472458,0⟩ ⟨158783691122256,3191792951934,1063930983978,0⟩ := by decide +kernel
def gapPlan99_wit1 : B6407IntFarkas.CapWitness := ⟨true,116,911867904,640,1028,431783,1233495996,1360813805,0,0⟩
theorem gapPlan99_allow1 : Binary6407NativeCaps.allowance (gapPlan99.m-gapPlan99.tilt) gapPlan99.degree (gapPlan99.weight+gapPlan99.s*(gapPlan99.upper-1048574)) (gapPlan99.s*(gapPlan99high.gap-1)) 1 (gapPlan99.price 1) 22339824576787562 gapPlan99_wit1=true := by decide +kernel
def gapPlan99_wit2 : B6407IntFarkas.CapWitness := ⟨true,116,911867904,640,1028,431783,1233495996,2721627610,0,0⟩
theorem gapPlan99_allow2 : Binary6407NativeCaps.allowance (gapPlan99.m-gapPlan99.tilt) gapPlan99.degree (gapPlan99.weight+gapPlan99.s*(gapPlan99.upper-1048574)) (gapPlan99.s*(gapPlan99high.gap-1)) 2 (gapPlan99.price 2) 44679649153575124 gapPlan99_wit2=true := by decide +kernel
def gapPlan100 : Plan := ⟨5518507,5519467,35000,2080,527,402,6165888289,18079883⟩
theorem gapPlan100_q1 : Ticket gapPlan100 1 1494743347261570672 ⟨1621181823044412,1593067166082,531022388694,0⟩ ⟨1622147010687612,936655897842,312218632614,0⟩ := by decide +kernel
theorem gapPlan100_q2 : Ticket gapPlan100 2 2989486694523141344 ⟨3242363556411072,3186134245620,1062044748540,0⟩ ⟨3244293931697472,1873311709140,624437236380,0⟩ := by decide +kernel
theorem gapPlan100_deg : gapPlan100.degree ≤ 13374 := by decide +kernel
def gapPlan100high : Plan := ⟨5518507,5519467,36500,850,230,165,2519967424,5204036⟩
theorem gapPlan100high_q1 : Ticket gapPlan100high 1 179187057015915911 ⟨80005808077488,1657998072432,552666024144,0⟩ ⟨80075359292208,1610043839712,536681279904,0⟩ := by decide +kernel
theorem gapPlan100high_q2 : Ticket gapPlan100high 2 358374114031831822 ⟨160011600778704,3315995826606,1105331942202,0⟩ ⟨160150703208144,3220087361166,1073362453722,0⟩ := by decide +kernel
def gapPlan100_wit1 : B6407IntFarkas.CapWitness := ⟨true,109,852203930,640,1088,431723,1148563731,1447411048,0,0⟩
theorem gapPlan100_allow1 : Binary6407NativeCaps.allowance (gapPlan100.m-gapPlan100.tilt) gapPlan100.degree (gapPlan100.weight+gapPlan100.s*(gapPlan100.upper-1048574)) (gapPlan100.s*(gapPlan100high.gap-1)) 1 (gapPlan100.price 1) 20811942984084089 gapPlan100_wit1=true := by decide +kernel
def gapPlan100_wit2 : B6407IntFarkas.CapWitness := ⟨true,109,852203930,640,1088,431723,1148563731,2894822096,0,0⟩
theorem gapPlan100_allow2 : Binary6407NativeCaps.allowance (gapPlan100.m-gapPlan100.tilt) gapPlan100.degree (gapPlan100.weight+gapPlan100.s*(gapPlan100.upper-1048574)) (gapPlan100.s*(gapPlan100high.gap-1)) 2 (gapPlan100.price 2) 41623885968168178 gapPlan100_wit2=true := by decide +kernel
def gapPlan101 : Plan := ⟨5519468,5520314,35000,1887,466,358,5593406407,19470042⟩
theorem gapPlan101_q1 : Ticket gapPlan101 1 1449721643862225884 ⟨1422184036585056,523968240204,174656080068,0⟩ ⟨1422888403340256,55041578604,18347192868,0⟩ := by decide +kernel
theorem gapPlan101_q2 : Ticket gapPlan101 2 2899443287724451768 ⟨2844368000118528,1047936454542,349312151514,0⟩ ⟨2845776733628928,110083131342,36694377114,0⟩ := by decide +kernel
theorem gapPlan101_deg : gapPlan101.degree ≤ 13374 := by decide +kernel
def gapPlan101high : Plan := ⟨5519468,5520314,36500,800,220,160,2371644479,5533033⟩
theorem gapPlan101high_q1 : Ticket gapPlan101high 1 180119702879710308 ⟨75858404042592,984757052988,328252350996,0⟩ ⟨75917194614912,942818240268,314272746756,0⟩ := by decide +kernel
theorem gapPlan101high_q2 : Ticket gapPlan101high 2 360239405759420616 ⟨151716794373132,1969513928298,656504642766,0⟩ ⟨151834375517772,1885636302858,628545434286,0⟩ := by decide +kernel
def gapPlan101_wit1 : B6407IntFarkas.CapWitness := ⟨true,96,1535429837,320,1184,431627,1019007166,1641393971,0,0⟩
theorem gapPlan101_allow1 : Binary6407NativeCaps.allowance (gapPlan101.m-gapPlan101.tilt) gapPlan101.degree (gapPlan101.weight+gapPlan101.s*(gapPlan101.upper-1048574)) (gapPlan101.s*(gapPlan101high.gap-1)) 1 (gapPlan101.price 1) 19879297120289692 gapPlan101_wit1=true := by decide +kernel
def gapPlan101_wit2 : B6407IntFarkas.CapWitness := ⟨true,96,1535429837,320,1184,431627,1019007166,3282787942,0,0⟩
theorem gapPlan101_allow2 : Binary6407NativeCaps.allowance (gapPlan101.m-gapPlan101.tilt) gapPlan101.degree (gapPlan101.weight+gapPlan101.s*(gapPlan101.upper-1048574)) (gapPlan101.s*(gapPlan101high.gap-1)) 2 (gapPlan101.price 2) 39758594240579384 gapPlan101_wit2=true := by decide +kernel
def gapPlan102 : Plan := ⟨5520315,5521094,35000,1938,498,379,5744367937,18199214⟩
theorem gapPlan102_q1 : Ticket gapPlan102 1 1407305674095911148 ⟨1424747803240296,736132603536,245377534512,0⟩ ⟨1425538130732136,191090076336,63696692112,0⟩ := by decide +kernel
theorem gapPlan102_q2 : Ticket gapPlan102 2 2814611348191822296 ⟨2849495528186232,1472265167922,490755055974,0⟩ ⟨2851076183169912,382180113522,127393371174,0⟩ := by decide +kernel
theorem gapPlan102_deg : gapPlan102.degree ≤ 13374 := by decide +kernel
def gapPlan102high : Plan := ⟨5520315,5521094,36500,800,220,160,2371519679,5533013⟩
theorem gapPlan102high_q1 : Ticket gapPlan102high 1 180175383738009944 ⟨75858129801552,984753499428,328251166476,0⟩ ⟨75916920373872,942814686708,314271562236,0⟩ := by decide +kernel
theorem gapPlan102high_q2 : Ticket gapPlan102high 2 360350767476019888 ⟨151716245891052,1969506821178,656502273726,0⟩ ⟨151833827035692,1885629195738,628543065246,0⟩ := by decide +kernel
def gapPlan102_wit1 : B6407IntFarkas.CapWitness := ⟨true,103,1594307380,320,1106,431705,1086908993,1594337789,0,0⟩
theorem gapPlan102_allow1 : Binary6407NativeCaps.allowance (gapPlan102.m-gapPlan102.tilt) gapPlan102.degree (gapPlan102.weight+gapPlan102.s*(gapPlan102.upper-1048574)) (gapPlan102.s*(gapPlan102high.gap-1)) 1 (gapPlan102.price 1) 19823616261990056 gapPlan102_wit1=true := by decide +kernel
def gapPlan102_wit2 : B6407IntFarkas.CapWitness := ⟨true,103,1594307380,320,1106,431705,1086908993,3188675578,0,0⟩
theorem gapPlan102_allow2 : Binary6407NativeCaps.allowance (gapPlan102.m-gapPlan102.tilt) gapPlan102.degree (gapPlan102.weight+gapPlan102.s*(gapPlan102.upper-1048574)) (gapPlan102.s*(gapPlan102high.gap-1)) 2 (gapPlan102.price 2) 39647232523980112 gapPlan102_wit2=true := by decide +kernel
def gapPlan103 : Plan := ⟨5521095,5521811,35000,1971,504,384,5841897275,18768859⟩
theorem gapPlan103_q1 : Ticket gapPlan103 1 1474045677668668058 ⟨1516802279579760,806402336940,268800778980,0⟩ ⟨1517630120793360,238037555340,79345851780,0⟩ := by decide +kernel
theorem gapPlan103_q2 : Ticket gapPlan103 2 2948091355337336116 ⟨3033604478336412,1612804632228,537601544076,0⟩ ⟨3035260160763612,476075069028,158691689676,0⟩ := by decide +kernel
theorem gapPlan103_deg : gapPlan103.degree ≤ 13374 := by decide +kernel
def gapPlan103high : Plan := ⟨5521095,5521811,36500,800,220,160,2371404959,5506579⟩
theorem gapPlan103high_q1 : Ticket gapPlan103high 1 179315943894547728 ⟨75495665418984,980056759176,326685586392,0⟩ ⟨75554455991304,938117946456,312705982152,0⟩ := by decide +kernel
theorem gapPlan103high_q2 : Ticket gapPlan103high 2 358631887789095456 ⟨150991317125916,1960113340674,653371113558,0⟩ ⟨151108898270556,1876235715234,625411905078,0⟩ := by decide +kernel
def gapPlan103_wit1 : B6407IntFarkas.CapWitness := ⟨true,104,1619263488,320,1096,431715,1099649612,1619294373,0,0⟩
theorem gapPlan103_allow1 : Binary6407NativeCaps.allowance (gapPlan103.m-gapPlan103.tilt) gapPlan103.degree (gapPlan103.weight+gapPlan103.s*(gapPlan103.upper-1048574)) (gapPlan103.s*(gapPlan103high.gap-1)) 1 (gapPlan103.price 1) 20683056105452272 gapPlan103_wit1=true := by decide +kernel
def gapPlan103_wit2 : B6407IntFarkas.CapWitness := ⟨true,104,1619263488,320,1096,431715,1099649612,3238588746,0,0⟩
theorem gapPlan103_allow2 : Binary6407NativeCaps.allowance (gapPlan103.m-gapPlan103.tilt) gapPlan103.degree (gapPlan103.weight+gapPlan103.s*(gapPlan103.upper-1048574)) (gapPlan103.s*(gapPlan103high.gap-1)) 2 (gapPlan103.price 2) 41366112210904544 gapPlan103_wit2=true := by decide +kernel
def gapPlan104 : Plan := ⟨5521812,5522471,35000,2125,533,408,6298036987,18965466⟩
theorem gapPlan104_q1 : Ticket gapPlan104 1 1597412118011686452 ⟨1767813652904124,833462841600,277820947200,0⟩ ⟨1768833785721084,145103473440,48367824480,0⟩ := by decide +kernel
theorem gapPlan104_q2 : Ticket gapPlan104 2 3194824236023372904 ⟨3535627212585864,1666925640828,555641880276,0⟩ ⟨3537667478219784,290206904508,96735634836,0⟩ := by decide +kernel
theorem gapPlan104_deg : gapPlan104.degree ≤ 13374 := by decide +kernel
def gapPlan104high : Plan := ⟨5521812,5522471,36500,800,220,160,2371299359,5463866⟩
theorem gapPlan104high_q1 : Ticket gapPlan104high 1 177927270407100492 ⟨74909982541908,972467598762,324155866254,0⟩ ⟨74968773114228,930528786042,310176262014,0⟩ := by decide +kernel
theorem gapPlan104high_q2 : Ticket gapPlan104high 2 355854540814200984 ⟨149819951371764,1944935019846,648311673282,0⟩ ⟨149937532516404,1861057394406,620352464802,0⟩ := by decide +kernel
def gapPlan104_wit1 : B6407IntFarkas.CapWitness := ⟨true,110,868247143,640,1079,431732,1161305076,1434371308,0,0⟩
theorem gapPlan104_allow1 : Binary6407NativeCaps.allowance (gapPlan104.m-gapPlan104.tilt) gapPlan104.degree (gapPlan104.weight+gapPlan104.s*(gapPlan104.upper-1048574)) (gapPlan104.s*(gapPlan104high.gap-1)) 1 (gapPlan104.price 1) 22071729592899508 gapPlan104_wit1=true := by decide +kernel
def gapPlan104_wit2 : B6407IntFarkas.CapWitness := ⟨true,110,868247143,640,1079,431732,1161305076,2868742616,0,0⟩
theorem gapPlan104_allow2 : Binary6407NativeCaps.allowance (gapPlan104.m-gapPlan104.tilt) gapPlan104.degree (gapPlan104.weight+gapPlan104.s*(gapPlan104.upper-1048574)) (gapPlan104.s*(gapPlan104high.gap-1)) 2 (gapPlan104.price 2) 44143459185799016 gapPlan104_wit2=true := by decide +kernel
def gapPlan105 : Plan := ⟨5522472,5523079,35000,1997,504,385,5918447088,20406965⟩
theorem gapPlan105_q1 : Ticket gapPlan105 1 1617711954268895744 ⟨1684078796424552,1222837914960,407612638320,0⟩ ⟨1684929970514472,645580427040,215193475680,0⟩ := by decide +kernel
theorem gapPlan105_q2 : Ticket gapPlan105 2 3235423908537791488 ⟨3368157510316548,2445675771222,815225257074,0⟩ ⟨3369859858496388,1291160795382,430386931794,0⟩ := by decide +kernel
theorem gapPlan105_deg : gapPlan105.degree ≤ 13374 := by decide +kernel
def gapPlan105high : Plan := ⟨5522472,5523079,36500,800,220,160,2371202079,5451161⟩
theorem gapPlan105high_q1 : Ticket gapPlan105high 1 177514211899992670 ⟨74735770921248,970210199772,323403399924,0⟩ ⟨74794561493568,928271387052,309423795684,0⟩ := by decide +kernel
theorem gapPlan105high_q2 : Ticket gapPlan105high 2 355028423799985340 ⟨149471528130444,1940420221866,646806740622,0⟩ ⟨149589109275084,1856542596426,618847532142,0⟩ := by decide +kernel
def gapPlan105_wit1 : B6407IntFarkas.CapWitness := ⟨true,104,1634677556,320,1096,431715,1099649612,1634708735,0,0⟩
theorem gapPlan105_allow1 : Binary6407NativeCaps.allowance (gapPlan105.m-gapPlan105.tilt) gapPlan105.degree (gapPlan105.weight+gapPlan105.s*(gapPlan105.upper-1048574)) (gapPlan105.s*(gapPlan105high.gap-1)) 1 (gapPlan105.price 1) 22484788100007330 gapPlan105_wit1=true := by decide +kernel
def gapPlan105_wit2 : B6407IntFarkas.CapWitness := ⟨true,104,1634677556,320,1096,431715,1099649612,3269417470,0,0⟩
theorem gapPlan105_allow2 : Binary6407NativeCaps.allowance (gapPlan105.m-gapPlan105.tilt) gapPlan105.degree (gapPlan105.weight+gapPlan105.s*(gapPlan105.upper-1048574)) (gapPlan105.s*(gapPlan105high.gap-1)) 2 (gapPlan105.price 2) 44969576200014660 gapPlan105_wit2=true := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
