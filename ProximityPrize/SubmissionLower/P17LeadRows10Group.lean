import ProximityPrize.SubmissionLower.P17LeadBoundGroup
import ProximityPrize.SubmissionLower.P17UpperRow20Group
import ProximityPrize.SubmissionLower.P17UpperRow15Group
import ProximityPrize.SubmissionLower.P17UpperRow1Group

section PartP16LeadRows10
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower10x27p0p0 : Card 27 10 200000 87896 365086 1959 101547587694368756072480 := by
  have hp : pageMix 27 10 200000 87896 365086 1959 3360 27478936 [⟨8753,29566070⟩,⟨15944,34087865⟩,⟨19369,34670715⟩,⟨23936,36827846⟩,⟨28503,39868011⟩,⟨34593,44689258⟩,⟨43727,53801521⟩,⟨66564,77821312⟩,⟨100819,114209096⟩,⟨146493,162903359⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x27p0p1 : Card 27 10 200000 87896 730173 1959 115172085773099667030048 := by
  have hp : pageMix 27 10 200000 87896 730173 1959 4773 39036382 [⟨9382,40429324⟩,⟨15529,43781675⟩,⟨23597,50450349⟩,⟨27896,51524423⟩,⟨33629,55098847⟩,⟨44378,64224092⟩,⟨58710,78085129⟩,⟨74833,94477285⟩,⟨96331,116838288⟩,⟨146493,169788553⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x27p0 : LeadCard 27 10 200000 87896 730173 1959 108359836733734211551264 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower10x27p0p0 (by decide)) Lower10x27p0p1 (by decide)) (by decide +kernel)
private theorem Lower10x27p0g10x0 : Bevel.Coverage 27 10 200000 87896 87896 87896 10 10 730173 1959 108359836733734211551264 3538917 3687780 0 10 :=
  Bevel.agree (xs:=[⟨189795,2042,3687779,76296516243623538134,0⟩]) (by decide +kernel)
theorem edgeLower10x27p0 : Bevel.Coverage 27 10 200000 87896 87896 87896 10 10 730173 1959 108359836733734211551264 3538917 3687780 0 10 := Lower10x27p0g10x0
theorem lane10_27 : LeadPlan 27 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x27p0 edgeLower10x27p0) (LeadLane.lift (west27p10 r)))
private theorem Lower10x26p0p0 : Card 26 10 200000 86936 200000 2029 90484702545643573346336 := by
  have hp : pageMix 26 10 200000 86936 200000 2029 2424 19820161 [⟨4092,20239002⟩,⟨6316,21330944⟩,⟨11507,24601690⟩,⟨14506,25211770⟩,⟨18506,27346115⟩,⟨22505,30250344⟩,⟨27839,34745502⟩,⟨33172,39633148⟩,⟨40283,46489438⟩,⟨41616,47803388⟩,⟨49617,56302154⟩,⟨90449,99850567⟩,⟨144893,158007897⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x26p0p1 : Card 26 10 200000 86936 375626 2029 96224254491711370166304 := by
  have hp : pageMix 26 10 200000 86936 375626 2029 3331 27241817 [⟨5622,27814916⟩,⟨8677,29310849⟩,⟨15807,33794539⟩,⟨18710,34219373⟩,⟨22581,35864427⟩,⟨26451,38246160⟩,⟨31613,42100998⟩,⟨37634,47182375⟩,⟨39784,49284602⟩,⟨52688,62789705⟩,⟨69623,80693510⟩,⟨92204,104689504⟩,⟨144893,160862283⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x26p0p2 : Card 26 10 200000 86936 563439 2029 102256926446796979306528 := by
  have hp : pageMix 26 10 200000 86936 563439 2029 4088 33445158 [⟨6899,34145818⟩,⟨10649,35977918⟩,⟨19397,41470108⟩,⟨22689,41914804⟩,⟨27080,43677310⟩,⟨32934,47254258⟩,⟨37325,51222941⟩,⟨50496,64429600⟩,⟨68058,82646257⟩,⟨82170,97478877⟩,⟨100987,117378120⟩,⟨119803,137350039⟩,⟨144893,164042990⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x26p0p3 : Card 26 10 200000 86936 751253 2029 108534873638228348370976 := by
  have hp : pageMix 26 10 200000 86936 751253 2029 4732 38698041 [⟨7987,39508939⟩,⟨12327,41626482⟩,⟨22454,48006196⟩,⟨26737,49107150⟩,⟨32448,52743896⟩,⟨37037,56457730⟩,⟨43157,61946174⟩,⟨49276,67775084⟩,⟨57436,75844279⟩,⟨73499,92233437⟩,⟨94917,114557175⟩,⟨116335,137115880⟩,⟨144893,167364097⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x26p0 : LeadCard 26 10 200000 86936 751253 2029 99282081423107313245735 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower10x26p0p0 (by decide)) Lower10x26p0p1 (by decide)) Lower10x26p0p2 (by decide)) Lower10x26p0p3 (by decide)) (by decide +kernel)
private theorem Lower10x26p0g10x0 : Bevel.Coverage 26 10 200000 86936 86936 86936 10 10 751253 2029 99282081423107313245735 3407846 3595640 0 10 :=
  Bevel.agree (xs:=[⟨189373,2073,3595639,73575763657219450983,0⟩]) (by decide +kernel)
theorem edgeLower10x26p0 : Bevel.Coverage 26 10 200000 86936 86936 86936 10 10 751253 2029 99282081423107313245735 3407846 3595640 0 10 := Lower10x26p0g10x0
theorem lane10_26 : LeadPlan 26 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x26p0 edgeLower10x26p0) (LeadLane.lift (west26p10 r)))
private theorem Lower10x25p0p0 : Card 25 10 200000 85288 200696 2044 83090923451274819010592 := by
  have hp : pageMix 25 10 200000 85288 200696 2044 2262 18503362 [⟨3819,18894112⟩,⟨5897,19914713⟩,⟨10744,22969740⟩,⟨12713,23257863⟩,⟨15340,24374741⟩,⟨17967,25991929⟩,⟨21470,28608048⟩,⟨26395,32799850⟩,⟨32963,38895429⟩,⟨41719,47479858⟩,⟨48287,54422260⟩,⟨88512,97345030⟩,⟨142146,154646588⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x25p0p1 : Card 25 10 200000 85288 401392 2044 88571025487300506157088 := by
  have hp : pageMix 25 10 200000 85288 401392 2044 3209 26247927 [⟨5417,26800346⟩,⟨8361,28242368⟩,⟨15231,32563528⟩,⟨18085,32989721⟩,⟨21891,34630083⟩,⟨25696,36996776⟩,⟨30771,40816967⟩,⟨35845,45097564⟩,⟨39651,48536911⟩,⟨51492,60966708⟩,⟨68142,78592435⟩,⟨90343,102201297⟩,⟨142146,157447219⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x25p0p2 : Card 25 10 200000 85288 602088 2044 93892003042988765741088 := by
  have hp : pageMix 25 10 200000 85288 602088 2044 3939 32222518 [⟨6648,32898318⟩,⟨10260,34663714⟩,⟨18689,39957048⟩,⟨21928,40404179⟩,⟨26247,42164106⟩,⟨32005,45721275⟩,⟨36325,49113147⟩,⟨49282,62210877⟩,⟨66559,80198905⟩,⟨80442,94821157⟩,⟨98953,114422636⟩,⟨117464,134087809⟩,⟨142146,160361977⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x25p0p3 : Card 25 10 200000 85288 802784 2044 99301275474763878236192 := by
  have hp : pageMix 25 10 200000 85288 802784 2044 4559 37280980 [⟨7691,38061128⟩,⟨11868,40099152⟩,⟨21615,46212111⟩,⟨27237,47348714⟩,⟨31454,49862223⟩,⟨35972,53672404⟩,⟨41996,59208946⟩,⟨48020,65037123⟩,⟨56052,73061445⟩,⟨71865,89292413⟩,⟨92949,111338286⟩,⟨114033,133586359⟩,⟨142146,163397314⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x25p0 : LeadCard 25 10 200000 85288 802784 2044 91213796745702335457609 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower10x25p0p0 (by decide)) Lower10x25p0p1 (by decide)) Lower10x25p0p2 (by decide)) Lower10x25p0p3 (by decide)) (by decide +kernel)
private theorem Lower10x25p0g10x0 : Bevel.Coverage 25 10 200000 85288 85288 85288 10 10 802784 2044 91213796745702335457609 3276775 3483500 0 10 :=
  Bevel.agree (xs:=[⟨188366,2088,3483499,69560771994988514961,0⟩]) (by decide +kernel)
theorem edgeLower10x25p0 : Bevel.Coverage 25 10 200000 85288 85288 85288 10 10 802784 2044 91213796745702335457609 3276775 3483500 0 10 := Lower10x25p0g10x0
theorem lane10_25 : LeadPlan 25 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x25p0 edgeLower10x25p0) (LeadLane.lift (west25p10 r)))
private theorem Lower10x23p0p0 : Card 23 10 200000 82912 200000 2063 73201134378890647568416 := by
  have hp : pageMix 23 10 200000 82912 200000 2063 2145 17546745 [⟨5592,18885515⟩,⟨10189,21783667⟩,⟨12107,22071999⟩,⟨14666,23180463⟩,⟨17225,24778051⟩,⟨20637,27353199⟩,⟨25434,31466940⟩,⟨31832,37435412⟩,⟨36401,41887277⟩,⟨42494,47970228⟩,⟨46759,52473380⟩,⟨85942,94296188⟩,⟨138186,150117842⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x23p0p1 : Card 23 10 200000 82912 270966 2063 74884994233528607572000 := by
  have hp : pageMix 23 10 200000 82912 270966 2063 2500 20447401 [⟨4221,20879174⟩,⟨6516,22005683⟩,⟨11871,25379190⟩,⟨14711,25913908⟩,⟨18499,27832634⟩,⟨22287,30484401⟩,⟨27338,34631239⟩,⟨32388,39173363⟩,⟨39122,45578520⟩,⟨42910,49335389⟩,⟨47961,54702921⟩,⟨86628,95923409⟩,⟨138186,150989333⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x23p0p2 : Card 23 10 200000 82912 406449 2063 77976309978145331609632 := by
  have hp : pageMix 23 10 200000 82912 406449 2063 3067 25088760 [⟨5177,25616715⟩,⟨7992,26996024⟩,⟨14560,31128521⟩,⟨17340,31551366⟩,⟨21047,33170289⟩,⟨24754,35498898⟩,⟨29697,39247292⟩,⟨36287,44904751⟩,⟨41230,49532884⟩,⟨49881,58648138⟩,⟨66100,75840210⟩,⟨87726,98853803⟩,⟨138186,152684642⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x23p0p3 : Card 23 10 200000 82912 541932 2063 80983514835575426252832 := by
  have hp : pageMix 23 10 200000 82912 541932 2063 3548 29014736 [⟨5987,29624338⟩,⟨9241,31216632⟩,⟨16833,35988486⟩,⟨19562,36340852⟩,⟨23201,37754906⟩,⟨26840,39846890⟩,⟨31692,43286859⟩,⟨37352,47881630⟩,⟨39373,49790059⟩,⟨51505,62396091⟩,⟨67426,79161259⟩,⟨88654,101669839⟩,⟨138186,154422514⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x23p0p4 : Card 23 10 200000 82912 677415 2063 83966870679881682780192 := by
  have hp : pageMix 23 10 200000 82912 677415 2063 3972 32483567 [⟨6702,33164841⟩,⟨10344,34944839⟩,⟨18841,40280691⟩,⟨21972,40694633⟩,⟨26147,42345432⟩,⟨30322,44777933⟩,⟨35890,48778791⟩,⟨48415,61398616⟩,⟨65117,78757445⟩,⟨78537,92877079⟩,⟨96432,111812950⟩,⟨114326,130813608⟩,⟨138186,156204421⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x23p0p5 : Card 23 10 200000 82912 812899 2063 86969723935404553404448 := by
  have hp : pageMix 23 10 200000 82912 812899 2063 4356 35627712 [⟨7350,36373763⟩,⟨11343,38323151⟩,⟨20659,44168417⟩,⟨24183,44646640⟩,⟨28882,46538570⟩,⟨32406,48558691⟩,⟨35050,50869161⟩,⟨43273,58710437⟩,⟨54238,69713990⟩,⟨69656,85633134⟩,⟨90215,107197801⟩,⟨110774,128931519⟩,⟨138186,158031915⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x23p0 : LeadCard 23 10 200000 82912 812899 2063 79530117038889395434030 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower10x23p0p0 (by decide)) Lower10x23p0p1 (by decide)) Lower10x23p0p2 (by decide)) Lower10x23p0p3 (by decide)) Lower10x23p0p4 (by decide)) Lower10x23p0p5 (by decide)) (by decide +kernel)
private theorem Lower10x23p0g10x0 : Bevel.Coverage 23 10 200000 82912 82912 82912 10 10 812899 2063 79530117038889395434030 3014633 3289220 0 10 :=
  Bevel.agree (xs:=[⟨185044,2090,3196720,62830848115685178413,0⟩,⟨185624,2063,3289219,63724878807413195016,0⟩]) (by decide +kernel)
theorem edgeLower10x23p0 : Bevel.Coverage 23 10 200000 82912 82912 82912 10 10 812899 2063 79530117038889395434030 3014633 3289220 0 10 := Lower10x23p0g10x0
theorem lane10_23 : LeadPlan 23 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x23p0 edgeLower10x23p0) (LeadLane.lift (west23p10 r)))
end Pine71.Swell
end PartP16LeadRows10

section PartP16LeadRows11
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower10x22p0p0 : Card 22 10 200000 82000 203224 2072 69448492355402501980192 := by
  have hp : pageMix 22 10 200000 82000 203224 2072 2107 17241127 [⟨5494,18556424⟩,⟨10012,21405020⟩,⟨11910,21692285⟩,⟨14442,22794479⟩,⟨16974,24381004⟩,⟨20350,26935936⟩,⟨25097,31014720⟩,⟨31427,36927563⟩,⟨39867,45237610⟩,⟨43484,48884382⟩,⟨46198,51774533⟩,⟨84970,93162095⟩,⟨136666,148399703⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x22p0p1 : Card 22 10 200000 82000 406449 2072 73799504821816767021088 := by
  have hp : pageMix 22 10 200000 82000 406449 2072 2990 24451953 [⟨5047,24967223⟩,⟨7790,26311757⟩,⟨14191,30340010⟩,⟨16945,30765750⟩,⟨20617,32387434⟩,⟨24289,34713382⟩,⟨29187,38450926⟩,⟨34083,42623748⟩,⟨40613,48593127⟩,⟨49183,57593848⟩,⟨65251,74638212⟩,⟨86675,97445755⟩,⟨136666,150785768⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x22p0p2 : Card 22 10 200000 82000 609674 2072 77950838443247990210592 := by
  have hp : pageMix 22 10 200000 82000 609674 2072 3670 30012606 [⟨6193,30643005⟩,⟨9559,32289676⟩,⟨17411,37223907⟩,⟨20093,37552292⟩,⟨23669,38890158⟩,⟨27245,40886411⟩,⟨32013,44190873⟩,⟨37575,48628912⟩,⟨51483,62922549⟩,⟨67128,79357876⟩,⟨87990,101449173⟩,⟨108851,123626235⟩,⟨136666,153258194⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x22p0p3 : Card 22 10 200000 82000 812899 2072 82058254103986680365088 := by
  have hp : pageMix 22 10 200000 82000 812899 2072 4244 34719129 [⟨7162,35446223⟩,⟨11054,37346926⟩,⟨20134,43045714⟩,⟨22754,43313457⟩,⟨26248,44460636⟩,⟨30907,46907726⟩,⟨34402,49288349⟩,⟨42556,57149034⟩,⟨53428,68123538⟩,⟨68716,83958713⟩,⟨89101,105377673⟩,⟨109486,126949151⟩,⟨136666,155821305⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x22p0 : LeadCard 22 10 200000 82000 812899 2072 75814272431113484894240 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower10x22p0p0 (by decide)) Lower10x22p0p1 (by decide)) Lower10x22p0p2 (by decide)) Lower10x22p0p3 (by decide)) (by decide +kernel)
private theorem Lower10x22p0g10x0 : Bevel.Coverage 22 10 200000 82000 82000 82000 10 10 812899 2072 75814272431113484894240 2883562 3197080 0 10 :=
  Bevel.agree (xs:=[⟨183363,2113,3019580,59769190698927400663,0⟩,⟨183690,2072,3108330,60594277035094686551,0⟩,⟨184776,2075,3197079,61434173458294312305,0⟩]) (by decide +kernel)
theorem edgeLower10x22p0 : Bevel.Coverage 22 10 200000 82000 82000 82000 10 10 812899 2072 75814272431113484894240 2883562 3197080 0 10 := Lower10x22p0g10x0
theorem lane10_22 : LeadPlan 22 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x22p0 edgeLower10x22p0) (LeadLane.lift (west22p10 r)))
private theorem Lower10x21p0p0 : Card 21 10 200000 82080 406449 2070 72468570251714564718624 := by
  have hp : pageMix 21 10 200000 82080 406449 2070 2924 23910870 [⟨7618,25730278⟩,⟨13878,29670729⟩,⟨16642,30108912⟩,⟨20328,31766002⟩,⟨24014,34131927⟩,⟨28929,37919470⟩,⟨40397,48162495⟩,⟨48998,57164170⟩,⟨86627,97181100⟩,⟨136800,150724125⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x21p0p1 : Card 21 10 200000 82080 812899 2070 80312665144595266404384 := by
  have hp : pageMix 21 10 200000 82080 812899 2070 4150 33945918 [⟨10808,36516381⟩,⟨19687,42090807⟩,⟨22759,42471908⟩,⟨26857,44018772⟩,⟨32319,47207829⟩,⟨36417,50495206⟩,⟨48708,62731261⟩,⟨65097,79664723⟩,⟨95826,112013927⟩,⟨136800,155524092⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x21p0 : LeadCard 21 10 200000 82080 812899 2070 76390617698154915561504 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower10x21p0p0 (by decide)) Lower10x21p0p1 (by decide)) (by decide +kernel)
private theorem Lower10x21p0g0x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 0 0 :=
  Bevel.agree (xs:=[⟨183133,2161,2932440,59007998440263047554,25855⟩,⟨184111,2125,3064939,60245031450517890836,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g1x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 1 1 :=
  Bevel.agree (xs:=[⟨183083,2158,2932440,59012786651688467874,25855⟩,⟨184111,2125,3064939,60251395988697921051,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g2x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 2 2 :=
  Bevel.agree (xs:=[⟨183050,2156,2932440,59018366246576984195,25855⟩,⟨184094,2124,3064939,60257527181509107031,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g3x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 3 3 :=
  Bevel.agree (xs:=[⟨182999,2153,2932440,59022360139802212266,25855⟩,⟨184076,2123,3064939,60262857072874490393,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g4x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 4 4 :=
  Bevel.agree (xs:=[⟨182711,2152,2909940,58797403302576479515,28728⟩,⟨183811,2121,3045565,60083250547223792109,25855⟩,⟨183221,2074,3064939,60251191433610072102,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g5x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 5 5 :=
  Bevel.agree (xs:=[⟨182916,2148,2932440,59018323531772872290,28728⟩,⟨183827,2120,3048377,60115758493884463280,25855⟩,⟨183204,2073,3064939,60257351156654841352,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g6x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 6 6 :=
  Bevel.agree (xs:=[⟨182849,2144,2932440,59017803168148636267,29959⟩,⟨183810,2119,3048377,60108304588833263109,28728⟩,⟨183186,2072,3064939,60262706449190791669,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g7x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 7 7 :=
  Bevel.agree (xs:=[⟨182699,2135,2932440,58993649274199228858,35294⟩,⟨183775,2117,3048377,60109218049316613558,29959⟩,⟨183169,2071,3064939,60268867242016087135,25855⟩]) (by decide +kernel)
private theorem Lower10x21p0g8x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 8 8 :=
  Bevel.agree (xs:=[⟨182348,2114,2932440,58963178383223118833,40548⟩,⟨183740,2115,3048377,60100425621672396630,33324⟩,⟨183151,2070,3064939,60258460549833778926,29959⟩]) (by decide +kernel)
private theorem Lower10x21p0g9x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 9 9 :=
  Bevel.agree (xs:=[⟨182197,2105,2932440,58974317517614043154,40548⟩,⟨183884,2112,3064939,60244954629770904651,37757⟩]) (by decide +kernel)
private theorem Lower10x21p0g10x0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 10 10 :=
  Bevel.agree (xs:=[⟨182147,2102,2932440,58989820456378891650,40548⟩,⟨183570,2094,3064939,60237820107773875439,40548⟩]) (by decide +kernel)
theorem edgeLower10x21p0 : Bevel.Coverage 21 10 200000 82080 82080 82080 10 10 812899 2070 76390617698154915561504 2752491 3064940 0 10 := (Bevel.Coverage.stack Lower10x21p0g0x0 (Bevel.Coverage.stack Lower10x21p0g1x0 (Bevel.Coverage.stack Lower10x21p0g2x0 (Bevel.Coverage.stack Lower10x21p0g3x0 (Bevel.Coverage.stack Lower10x21p0g4x0 (Bevel.Coverage.stack Lower10x21p0g5x0 (Bevel.Coverage.stack Lower10x21p0g6x0 (Bevel.Coverage.stack Lower10x21p0g7x0 (Bevel.Coverage.stack Lower10x21p0g8x0 (Bevel.Coverage.stack Lower10x21p0g9x0 Lower10x21p0g10x0))))))))))
theorem lane10_21 : LeadPlan 21 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x21p0 edgeLower10x21p0) (LeadLane.lift (west21p10 r)))
private theorem Lower10x20p0p0 : Card 20 10 200000 79448 203224 2061 60614789799286491054112 := by
  have hp : pageMix 20 10 200000 79448 203224 2061 1991 16286952 [⟨3362,16631429⟩,⟨5191,17530515⟩,⟨9459,20222338⟩,⟨11302,20508788⟩,⟨13760,21599239⟩,⟨16217,23160510⟩,⟨19495,25667318⟩,⟨24103,29656191⟩,⟨30249,35426209⟩,⟨38442,43519855⟩,⟨44588,49801403⟩,⟨82227,89987696⟩,⟨132413,143615383⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x20p0p1 : Card 20 10 200000 79448 406449 2061 64294669743178297376800 := by
  have hp : pageMix 20 10 200000 79448 406449 2061 2823 23094593 [⟨7358,24852324⟩,⟨13405,28659352⟩,⟨16081,29084576⟩,⟨19650,30691844⟩,⟨23218,32984894⟩,⟨27977,36655559⟩,⟨32735,40743307⟩,⟨39079,46577254⟩,⟨41458,48857841⟩,⟨47407,55150359⟩,⟨63020,71730473⟩,⟨83838,93906154⟩,⟨132413,145749464⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x20p0p2 : Card 20 10 200000 79448 609674 2061 67761522525122525659168 := by
  have hp : pageMix 20 10 200000 79448 609674 2061 3465 28342684 [⟨5848,28938272⟩,⟨9027,30494368⟩,⟨16445,35158153⟩,⟨19052,35486997⟩,⟨22530,36817053⟩,⟨26007,38791368⟩,⟨30644,42047639⟩,⟨38758,48749615⟩,⟨49578,60005630⟩,⟨64792,76029361⟩,⟨85078,97540762⟩,⟨105364,119124226⟩,⟨132413,147954833⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x20p0p3 : Card 20 10 200000 79448 812899 2061 71162604380044560171040 := by
  have hp : pageMix 20 10 200000 79448 812899 2061 4008 32783546 [⟨6764,33471189⟩,⟨10439,35267376⟩,⟨19015,40652988⟩,⟨21990,41022851⟩,⟨25957,42523552⟩,⟨29924,44757325⟩,⟨35214,48448473⟩,⟨40314,53413954⟩,⟨47115,60295037⟩,⟨62985,76731437⟩,⟨75736,90119308⟩,⟨92739,108086647⟩,⟨132413,150234780⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x20p0 : LeadCard 20 10 200000 79448 812899 2061 65958396611907968565280 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower10x20p0p0 (by decide)) Lower10x20p0p1 (by decide)) Lower10x20p0p2 (by decide)) Lower10x20p0p3 (by decide)) (by decide +kernel)
private theorem Lower10x20p0g10x0 : Bevel.Coverage 20 10 200000 79448 79448 79448 10 10 812899 2061 65958396611907968565280 2621420 2952800 0 10 :=
  Bevel.agree (xs:=[⟨180372,2105,2777800,53987690014242320543,0⟩,⟨181454,2108,2865300,54751828669648376222,0⟩,⟨181782,2066,2952799,55496486362547972326,0⟩]) (by decide +kernel)
theorem edgeLower10x20p0 : Bevel.Coverage 20 10 200000 79448 79448 79448 10 10 812899 2061 65958396611907968565280 2621420 2952800 0 10 := Lower10x20p0g10x0
theorem lane10_20 : LeadPlan 20 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x20p0 edgeLower10x20p0) (LeadLane.lift (west20p10 r)))
private theorem Lower10x19p0p0 : Card 19 10 200000 78712 406449 2046 61222769509397639987232 := by
  have hp : pageMix 19 10 200000 78712 406449 2046 2746 22463431 [⟨7157,24173691⟩,⟨13040,27878348⟩,⟨15696,28308543⟩,⟨19239,29926237⟩,⟨22782,32226578⟩,⟨27506,35897874⟩,⟨38528,45795046⟩,⟨46796,54275287⟩,⟨82963,92764224⟩,⟨131186,144238176⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x19p0p1 : Card 19 10 200000 78712 812899 2046 67619810782473797763104 := by
  have hp : pageMix 19 10 200000 78712 812899 2046 3897 31882961 [⟨10152,34299456⟩,⟨18494,39539772⟩,⟨24407,40969991⟩,⟨32292,45684265⟩,⟨37548,50044073⟩,⟨50691,63423188⟩,⟨65475,78841991⟩,⟨85188,99632738⟩,⟨104901,120539222⟩,⟨131186,148499127⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x19p0 : LeadCard 19 10 200000 78712 812899 2046 64421290145935718875168 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower10x19p0p0 (by decide)) Lower10x19p0p1 (by decide)) (by decide +kernel)
private theorem Lower10x19p0g10x0 : Bevel.Coverage 19 10 200000 78712 78712 78712 10 10 812899 2046 64421290145935718875168 2490349 2840660 0 10 :=
  Bevel.agree (xs:=[⟨179219,2132,2645660,51888046344112063905,0⟩,⟨179067,2087,2690661,52261550723721986384,0⟩,⟨179882,2090,2756286,52813955393175020012,0⟩,⟨180673,2093,2819566,53351815849240181272,0⟩,⟨180191,2048,2840659,53524673820884999012,0⟩]) (by decide +kernel)
theorem edgeLower10x19p0 : Bevel.Coverage 19 10 200000 78712 78712 78712 10 10 812899 2046 64421290145935718875168 2490349 2840660 0 10 := Lower10x19p0g10x0
theorem lane10_19 : LeadPlan 19 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x19p0 edgeLower10x19p0) (LeadLane.lift (west19p10 r)))
end Pine71.Swell
end PartP16LeadRows11

section PartP16LeadRows12
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower10x18p0p0 : Card 18 10 200000 77792 406449 2068 57809118624053460992032 := by
  have hp : pageMix 18 10 200000 77792 406449 2068 2666 21809148 [⟨6949,23470367⟩,⟨12661,27068217⟩,⟨15292,27502711⟩,⟨18800,29125935⟩,⟨22308,31425864⟩,⟨26986,35087580⟩,⟨37900,44931944⟩,⟨46087,53214181⟩,⟨81901,91346232⟩,⟨129653,142325792⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x18p0p1 : Card 18 10 200000 77792 812899 2068 63636390050605473726496 := by
  have hp : pageMix 18 10 200000 77792 812899 2068 3784 30949685 [⟨9857,33297670⟩,⟨17955,38386605⟩,⟨23816,39829245⟩,⟨27165,41594855⟩,⟨31632,44555168⟩,⟨36842,48571857⟩,⟨49868,61845753⟩,⟨64522,77172447⟩,⟨84061,97811552⟩,⟨129653,146281087⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x18p0 : LeadCard 18 10 200000 77792 812899 2068 60722754337329467359264 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower10x18p0p0 (by decide)) Lower10x18p0p1 (by decide)) (by decide +kernel)
private theorem Lower10x18p0g10x0 : Bevel.Coverage 18 10 200000 77792 77792 77792 10 10 812899 2068 60722754337329467359264 2359278 2668520 0 10 :=
  Bevel.agree (xs:=[⟨178010,2139,2536020,49807937353844119716,0⟩,⟨178826,2114,2635395,50613174447892717996,0⟩,⟨178534,2069,2668519,50880039001049173097,0⟩]) (by decide +kernel)
theorem edgeLower10x18p0 : Bevel.Coverage 18 10 200000 77792 77792 77792 10 10 812899 2068 60722754337329467359264 2359278 2668520 0 10 := Lower10x18p0g10x0
theorem lane10_18 : LeadPlan 18 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x18p0 edgeLower10x18p0) (LeadLane.lift (west18p10 r)))
private theorem Lower10x17p0p0 : Card 17 10 200000 76440 406449 2079 53675994287855426863136 := by
  have hp : pageMix 17 10 200000 76440 406449 2079 2580 21112935 [⟨6727,22721542⟩,⟨12258,26206221⟩,⟨14847,26640425⟩,⟨18300,28255892⟩,⟨21752,30537419⟩,⟨26356,34162544⟩,⟨37098,43887560⟩,⟨45155,51937340⟩,⟨80402,89480727⟩,⟨127400,139662004⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower10x17p0p1 : Card 17 10 200000 76440 812899 2079 58942938985722600751136 := by
  have hp : pageMix 17 10 200000 76440 812899 2079 3662 29957119 [⟨9541,32230881⟩,⟨17381,37159367⟩,⟨23154,38601314⟩,⟨26453,40359370⟩,⟨30852,43299316⟩,⟨38550,49490543⟩,⟨48815,60082129⟩,⟨63248,75212295⟩,⟨82494,95567268⟩,⟨127400,143334925⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower10x17p0 : LeadCard 17 10 200000 76440 812899 2079 56309466636789013807136 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower10x17p0p0 (by decide)) Lower10x17p0p1 (by decide)) (by decide +kernel)
private theorem Lower10x17p0g10x0 : Bevel.Coverage 17 10 200000 76440 76440 76440 10 10 812899 2079 56309466636789013807136 2228207 2486380 0 10 :=
  Bevel.agree (xs:=[⟨176397,2137,2403880,47096138080121436956,0⟩,⟨177230,2126,2486379,47738170934065838853,0⟩]) (by decide +kernel)
theorem edgeLower10x17p0 : Bevel.Coverage 17 10 200000 76440 76440 76440 10 10 812899 2079 56309466636789013807136 2228207 2486380 0 10 := Lower10x17p0g10x0
theorem lane10_17 : LeadPlan 17 10 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower10x17p0 edgeLower10x17p0) (LeadLane.lift (west17p10 r)))
private theorem Lower9x26p0p0 : Card 26 9 200000 91760 372623 2178 99207939145866336534560 := by
  have hp : pageMix 26 9 200000 91760 372623 2178 3535 28915477 [⟨9211,31113790⟩,⟨16781,35877054⟩,⟨19499,36227992⟩,⟨23123,37636491⟩,⟨31580,43146425⟩,⟨40036,50166057⟩,⟨51312,61718590⟩,⟨67167,78444045⟩,⟨88309,100882615⟩,⟨137640,153443526⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x26p0p1 : Card 26 9 200000 91760 745247 2178 112979561410565026873376 := by
  have hp : pageMix 26 9 200000 91760 745247 2178 5021 41060042 [⟨13073,44167070⟩,⟨23810,50904655⟩,⟨27792,51434279⟩,⟨33102,54667491⟩,⟨43057,62970406⟩,⟨56332,75678379⟩,⟨71266,90772287⟩,⟨91178,111411401⟩,⟨111090,132312127⟩,⟨137640,160371545⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower9x26p0 : LeadCard 26 9 200000 91760 745247 2178 106093750278215681703968 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower9x26p0p0 (by decide)) Lower9x26p0p1 (by decide)) (by decide +kernel)
private theorem Lower9x26p0g9x0 : Bevel.Coverage 26 9 200000 91760 91760 91760 9 9 745247 2178 106093750278215681703968 3407846 3515640 0 9 :=
  Bevel.agree (xs:=[⟨192478,2271,3515639,77725357624295725660,0⟩]) (by decide +kernel)
theorem edgeLower9x26p0 : Bevel.Coverage 26 9 200000 91760 91760 91760 9 9 745247 2178 106093750278215681703968 3407846 3515640 0 9 := Lower9x26p0g9x0
theorem lane9_26 : LeadPlan 26 9 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower9x26p0 edgeLower9x26p0) (LeadLane.lift (west26p9 r)))
private theorem Lower9x25p0p0 : Card 25 9 200000 89368 200000 2244 83369602913182259609632 := by
  have hp : pageMix 25 9 200000 89368 200000 2244 2494 20398556 [⟨4211,20829758⟩,⟨6501,21954829⟩,⟨11845,25323776⟩,⟨13677,25549704⟩,⟨16120,26468903⟩,⟨18563,27838500⟩,⟨21821,30103504⟩,⟨26401,33802963⟩,⟨32509,39268395⟩,⟨38617,45074647⟩,⟨46761,53120697⟩,⟨84171,93014057⟩,⟨134052,146294240⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x25p0p1 : Card 25 9 200000 89368 384059 2244 89354404213111258087456 := by
  have hp : pageMix 25 9 200000 89368 384059 2244 3466 28344529 [⟨5850,28941525⟩,⟨9030,30500045⟩,⟨16450,35169196⟩,⟨19094,35507870⟩,⟨22621,36871243⟩,⟨26147,38889986⟩,⟨30850,42213580⟩,⟨35551,45992950⟩,⟨41821,51476260⟩,⟨50050,59873693⟩,⟨65478,76167603⟩,⟨86050,98014541⟩,⟨134052,149173363⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x25p0p2 : Card 25 9 200000 89368 576088 2244 95339750561355457888288 := by
  have hp : pageMix 25 9 200000 89368 576088 2244 4253 34791329 [⟨7178,35521516⟩,⟨11079,37429440⟩,⟨20182,43149037⟩,⟨22742,43403946⟩,⟨26157,44503734⟩,⟨29571,46196985⟩,⟨34125,49072020⟩,⟨39436,53019180⟩,⟨52716,66470258⟩,⟨67655,82005806⟩,⟨87574,102978030⟩,⟨107493,124080724⟩,⟨134052,152312916⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x25p0p3 : Card 25 9 200000 89368 768118 2244 101383895921428833239072 := by
  have hp : pageMix 25 9 200000 89368 768118 2244 4922 40248194 [⟨8304,41091467⟩,⟨12815,43294299⟩,⟨17325,45953224⟩,⟨23339,49898618⟩,⟨27212,50409992⟩,⟨32376,52448334⟩,⟨35142,54391861⟩,⟨42059,60516266⟩,⟨54971,73027115⟩,⟨69495,87788397⟩,⟨88862,107920218⟩,⟨108229,128281913⟩,⟨134052,155599921⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower9x25p0 : LeadCard 25 9 200000 89368 768118 2244 92299803457067090159512 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower9x25p0p0 (by decide)) Lower9x25p0p1 (by decide)) Lower9x25p0p2 (by decide)) Lower9x25p0p3 (by decide)) (by decide +kernel)
private theorem Lower9x25p0g9x0 : Bevel.Coverage 25 9 200000 89368 89368 89368 9 9 768118 2244 92299803457067090159512 3276775 3423500 0 9 :=
  Bevel.agree (xs:=[⟨191707,2294,3423499,72421133347145346446,0⟩]) (by decide +kernel)
theorem edgeLower9x25p0 : Bevel.Coverage 25 9 200000 89368 89368 89368 9 9 768118 2244 92299803457067090159512 3276775 3423500 0 9 := Lower9x25p0g9x0
theorem lane9_25 : LeadPlan 25 9 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower9x25p0 edgeLower9x25p0) (LeadLane.lift (west25p9 r)))
private theorem Lower9x24p0p0 : Card 24 9 200000 89368 405296 2189 86844006487779081977888 := by
  have hp : pageMix 24 9 200000 89368 405296 2189 3304 27019798 [⟨8609,29076084⟩,⟨15683,33529137⟩,⟨18344,33889328⟩,⟨21894,35317105⟩,⟨25443,37411823⟩,⟨30176,40835602⟩,⟨41219,50303945⟩,⟨49502,58811215⟩,⟨85737,97246077⟩,⟨134052,148759812⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x24p0p1 : Card 24 9 200000 89368 810593 2189 97859726940518848921632 := by
  have hp : pageMix 24 9 200000 89368 810593 2189 4692 38358719 [⟨12215,41264576⟩,⟨22247,47563377⟩,⟨30069,49607957⟩,⟨35937,53448115⟩,⟨43760,60724785⟩,⟨54191,71035574⟩,⟨68859,86046069⟩,⟨88417,106455837⟩,⟨107974,127065769⟩,⟨134052,154694813⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower9x24p0 : LeadCard 24 9 200000 89368 810593 2189 92351866714148965449760 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower9x24p0p0 (by decide)) Lower9x24p0p1 (by decide)) (by decide +kernel)
private theorem Lower9x24p0g0x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 0 0 :=
  Bevel.agree (xs:=[⟨190860,2300,3351359,71377684573605952140,31279⟩]) (by decide +kernel)
private theorem Lower9x24p0g1x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 1 1 :=
  Bevel.agree (xs:=[⟨190841,2299,3351359,71391532840603753256,31279⟩]) (by decide +kernel)
private theorem Lower9x24p0g2x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 2 2 :=
  Bevel.agree (xs:=[⟨190803,2297,3351359,71404476797909412325,31279⟩]) (by decide +kernel)
private theorem Lower9x24p0g3x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 3 3 :=
  Bevel.agree (xs:=[⟨190784,2296,3351359,71418336757427607848,31279⟩]) (by decide +kernel)
private theorem Lower9x24p0g4x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 4 4 :=
  Bevel.agree (xs:=[⟨190418,2292,3328860,71153352025794471839,32619⟩,⟨190726,2293,3351359,71430008717016107797,31279⟩]) (by decide +kernel)
private theorem Lower9x24p0g5x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 5 5 :=
  Bevel.agree (xs:=[⟨190072,2289,3306360,70891686157155781675,34139⟩,⟨190707,2292,3351359,71443322922682846501,31279⟩]) (by decide +kernel)
private theorem Lower9x24p0g6x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 6 6 :=
  Bevel.agree (xs:=[⟨190016,2286,3306360,70894191398552375473,36283⟩,⟨190669,2290,3351359,71449089447458137644,32619⟩]) (by decide +kernel)
private theorem Lower9x24p0g7x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 7 7 :=
  Bevel.agree (xs:=[⟨190229,2282,3328860,71146608310204040461,41109⟩,⟨190612,2287,3351359,71455972527101882059,34139⟩]) (by decide +kernel)
private theorem Lower9x24p0g8x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 8 8 :=
  Bevel.agree (xs:=[⟨190421,2277,3351359,71414793171045528375,44148⟩]) (by decide +kernel)
private theorem Lower9x24p0g9x0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 9 9 :=
  Bevel.agree (xs:=[⟨190364,2274,3351359,71442810870856904438,44148⟩]) (by decide +kernel)
theorem edgeLower9x24p0 : Bevel.Coverage 24 9 200000 89368 89368 89368 9 9 810593 2189 92351866714148965449760 3145704 3351360 0 9 := (Bevel.Coverage.stack Lower9x24p0g0x0 (Bevel.Coverage.stack Lower9x24p0g1x0 (Bevel.Coverage.stack Lower9x24p0g2x0 (Bevel.Coverage.stack Lower9x24p0g3x0 (Bevel.Coverage.stack Lower9x24p0g4x0 (Bevel.Coverage.stack Lower9x24p0g5x0 (Bevel.Coverage.stack Lower9x24p0g6x0 (Bevel.Coverage.stack Lower9x24p0g7x0 (Bevel.Coverage.stack Lower9x24p0g8x0 Lower9x24p0g9x0)))))))))
theorem lane9_24 : LeadPlan 24 9 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower9x24p0 edgeLower9x24p0) (LeadLane.lift (west24p9 r)))
end Pine71.Swell
end PartP16LeadRows12

section PartP16LeadRows13
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower9x23p0p0 : Card 23 9 200000 87430 411749 2213 79416589768403361726496 := by
  have hp : pageMix 23 9 200000 87430 411749 2213 3233 26437537 [⟨8423,28449474⟩,⟨15345,32807150⟩,⟨17949,33159877⟩,⟨21421,34556165⟩,⟨24893,36605233⟩,⟨29524,39955033⟩,⟨40327,49217239⟩,⟨48430,57334095⟩,⟨83879,94954139⟩,⟨131145,145357728⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x23p0p1 : Card 23 9 200000 87430 823499 2213 89322605463705145573408 := by
  have hp : pageMix 23 9 200000 87430 823499 2213 4590 37530096 [⟨11951,40373560⟩,⟨21767,46537457⟩,⟨27506,47713216⟩,⟨35159,51816365⟩,⟨42812,58851675⟩,⟨53017,68999613⟩,⟨67366,83729878⟩,⟨86500,103730358⟩,⟨105633,123912750⟩,⟨131145,150958009⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower9x23p0 : LeadCard 23 9 200000 87430 823499 2213 84369597616054253649952 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower9x23p0p0 (by decide)) Lower9x23p0p1 (by decide)) (by decide +kernel)
private theorem Lower9x23p0g0x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 0 0 :=
  Bevel.agree (xs:=[⟨188954,2321,3174220,66232797086402572805,30600⟩,⟨188731,2263,3239219,66972064919446062784,27540⟩]) (by decide +kernel)
private theorem Lower9x23p0g1x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 1 1 :=
  Bevel.agree (xs:=[⟨188918,2319,3174220,66243984163914134384,30600⟩,⟨188713,2262,3239219,66981483303877896759,27540⟩]) (by decide +kernel)
private theorem Lower9x23p0g2x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 2 2 :=
  Bevel.agree (xs:=[⟨188882,2317,3174220,66255386900439738892,30600⟩,⟨188695,2261,3239219,66990902932007482563,27540⟩]) (by decide +kernel)
private theorem Lower9x23p0g3x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 3 3 :=
  Bevel.agree (xs:=[⟨188699,2315,3162970,66140061174257794849,30600⟩,⟨188676,2260,3239219,66999452999682965244,27540⟩]) (by decide +kernel)
private theorem Lower9x23p0g4x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 4 4 :=
  Bevel.agree (xs:=[⟨188354,2312,3140470,65900472878082302559,30600⟩,⟨189764,2319,3239219,67012341213496403876,30600⟩]) (by decide +kernel)
private theorem Lower9x23p0g5x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 5 5 :=
  Bevel.agree (xs:=[⟨187991,2308,3117970,65652778254876579714,31912⟩,⟨189511,2316,3224063,66843238937689584338,31912⟩,⟨188621,2257,3239219,67017561154677934078,27540⟩]) (by decide +kernel)
private theorem Lower9x23p0g6x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 6 6 :=
  Bevel.agree (xs:=[⟨187547,2303,3089845,65340317600347439946,35497⟩,⟨189011,2311,3192540,66492035834285309678,33398⟩,⟨188602,2256,3239219,67011922979366107569,30600⟩]) (by decide +kernel)
private theorem Lower9x23p0g7x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 7 7 :=
  Bevel.agree (xs:=[⟨188338,2303,3151720,66009982689448986648,40218⟩,⟨189616,2311,3239219,67021103847851440503,35497⟩]) (by decide +kernel)
private theorem Lower9x23p0g8x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 8 8 :=
  Bevel.agree (xs:=[⟨188810,2297,3196720,66514413162641614585,43190⟩,⟨188473,2249,3239219,67003875720933799348,37595⟩]) (by decide +kernel)
private theorem Lower9x23p0g9x0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 9 9 :=
  Bevel.agree (xs:=[⟨188592,2285,3196720,66536880257492481556,43190⟩,⟨188344,2242,3239219,66994334156512257206,43190⟩]) (by decide +kernel)
theorem edgeLower9x23p0 : Bevel.Coverage 23 9 200000 87430 87430 87430 9 9 823499 2213 84369597616054253649952 3014633 3239220 0 9 := (Bevel.Coverage.stack Lower9x23p0g0x0 (Bevel.Coverage.stack Lower9x23p0g1x0 (Bevel.Coverage.stack Lower9x23p0g2x0 (Bevel.Coverage.stack Lower9x23p0g3x0 (Bevel.Coverage.stack Lower9x23p0g4x0 (Bevel.Coverage.stack Lower9x23p0g5x0 (Bevel.Coverage.stack Lower9x23p0g6x0 (Bevel.Coverage.stack Lower9x23p0g7x0 (Bevel.Coverage.stack Lower9x23p0g8x0 Lower9x23p0g9x0)))))))))
theorem lane9_23 : LeadPlan 23 9 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower9x23p0 edgeLower9x23p0) (LeadLane.lift (west23p9 r)))
end Pine71.Swell
end PartP16LeadRows13

section PartP16LeadRows14
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower9x15p0p0 : Card 15 9 200000 77179 472542 2315 45620707356976516956192 := by
  have hp : pageMix 15 9 200000 77179 472542 2315 2693 22026637 [⟨7020,23706914⟩,⟨12790,27344017⟩,⟨18193,28980217⟩,⟨25399,33928877⟩,⟨32604,40109431⟩,⟨42212,49169269⟩,⟨48216,55106551⟩,⟨52720,59896926⟩,⟨79740,88696489⟩,⟨115768,127161627⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x15p0p1 : Card 15 9 200000 77179 945085 2315 50700722020552349319200 := by
  have hp : pageMix 15 9 200000 77179 945085 2315 3821 31244099 [⟨6449,31902085⟩,⟨9953,33618765⟩,⟨18131,38763326⟩,⟨23254,39880251⟩,⟨30086,43698019⟩,⟨39195,50700860⟩,⟨46027,56989580⟩,⟨58836,70386777⟩,⟨75916,88423725⟩,⟨115768,130781169⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower9x15p0 : LeadCard 15 9 200000 77179 945085 2315 48160714688764433137696 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower9x15p0p0 (by decide)) Lower9x15p0p1 (by decide)) (by decide +kernel)
private theorem Lower9x15p0g0x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2357729 0 0 :=
  Bevel.agree (xs:=[⟨176383,2419,2117100,42820147488622305130,21610⟩,⟨176300,2363,2162101,43172509744864886199,21610⟩,⟨176996,2365,2212727,43576368537489297855,21610⟩,⟨177619,2367,2257728,43938201246019658062,21610⟩,⟨178056,2369,2288666,44188194634851783136,21610⟩,⟨177751,2315,2319604,44430347050002231691,21610⟩,⟨178246,2315,2357728,44733289508510662622,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g0x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2357729 2472100 0 0 :=
  Bevel.agree (xs:=[⟨178784,2317,2397043,45047806055086731185,21610⟩,⟨179239,2319,2429881,45311974827845534285,21610⟩,⟨179645,2321,2458906,45546465438060658822,21610⟩,⟨179732,2315,2472099,45652740614839947389,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g1x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2346372 1 1 :=
  Bevel.agree (xs:=[⟨176371,2418,2117100,42822987009439079311,21610⟩,⟨176201,2361,2156476,43130585617321129738,21610⟩,⟨176909,2364,2207102,43534333381989826709,21610⟩,⟨177532,2366,2252103,43896027600945146371,21610⟩,⟨177969,2368,2283041,44146010737477338132,21610⟩,⟨177641,2315,2311167,44366109507337505957,21610⟩,⟨178099,2315,2346371,44646175907475234162,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g1x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2346372 2472100 1 1 :=
  Bevel.agree (xs:=[⟨178572,2316,2381733,44928349951736950152,21610⟩,⟨179076,2318,2418445,45222502559817202866,21610⟩,⟨179483,2319,2448626,45466083447291629984,21610⟩,⟨179816,2321,2472099,45655617042821529159,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g2x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2316794 2 2 :=
  Bevel.agree (xs:=[⟨176182,2415,2105850,42734505697851799583,21610⟩,⟨175965,2360,2139601,42999320112705774828,21610⟩,⟨176586,2362,2184602,43357507200235863243,21610⟩,⟨177208,2364,2229603,43717941991965738868,21610⟩,⟨177681,2366,2263354,43989353560217801623,21610⟩,⟨178030,2367,2288667,44193921946858581617,21610⟩,⟨177714,2315,2316793,44413629273963577832,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g2x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2316794 2472100 2 2 :=
  Bevel.agree (xs:=[⟨178156,2315,2350766,44684125056868833981,21610⟩,⟨178599,2315,2384891,44956145160470395301,21610⟩,⟨179051,2317,2417595,45218354879936673227,21610⟩,⟨179420,2318,2444848,45438472539491875130,21610⟩,⟨179758,2320,2468693,45631118235749310636,21610⟩,⟨179732,2315,2472099,45658493975302387023,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g3x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2278824 3 3 :=
  Bevel.agree (xs:=[⟨176042,2416,2094600,42637804889726393162,24311⟩,⟨175537,2357,2110069,42767812799608223888,21610⟩,⟨175971,2359,2141007,43013046957471083405,21610⟩,⟨176517,2361,2180383,43326302130831735983,21610⟩,⟨177064,2363,2219759,43641312254738709541,21610⟩,⟨177525,2364,2253510,43913098728460888002,21610⟩,⟨177887,2366,2278823,44117553775729228248,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g3x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2278824 2468940 3 3 :=
  Bevel.agree (xs:=[⟨177513,2315,2301324,44293789806202848628,21610⟩,⟨177860,2315,2328007,44505858241803762729,21610⟩,⟨178269,2315,2359528,44756466829632955477,21610⟩,⟨178681,2315,2391188,45009621388122518638,21610⟩,⟨179089,2316,2421530,45253303680398145072,21610⟩,⟨179445,2318,2446815,45456820053343266351,21610⟩,⟨179747,2319,2468939,45635852909303203672,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g3x14 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2468940 2472100 3 3 :=
  Bevel.agree (xs:=[⟨179732,2315,2472099,45661370992153011225,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g4x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2263357 4 4 :=
  Bevel.agree (xs:=[⟨176006,2413,2094600,42641416969473628418,24311⟩,⟨175482,2357,2105851,42729695916573820288,24311⟩,⟨175791,2358,2128352,42907131138635489221,24311⟩,⟨176263,2360,2162103,43175484335085009781,24311⟩,⟨176797,2361,2201479,43497955521512333083,21610⟩,⟨177269,2363,2235230,43768313405878948113,21610⟩,⟨177655,2364,2263356,43994940837335450252,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g4x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2263357 2439360 4 4 :=
  Bevel.agree (xs:=[⟨177929,2365,2283044,44153915128676329168,21610⟩,⟨177532,2315,2302732,44308290234485048086,21610⟩,⟨177841,2315,2326549,44497200165289986269,21610⟩,⟨178196,2315,2353840,44714727056453379887,21610⟩,⟨178580,2315,2383405,44950617909332974175,21610⟩,⟨178976,2315,2413894,45194689112323238255,21610⟩,⟨179320,2316,2439359,45399361932357203752,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g4x14 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2439360 2472100 4 4 :=
  Bevel.agree (xs:=[⟨179641,2318,2461868,45581467687167188798,21610⟩,⟨179732,2315,2472099,45664248513576878939,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g5x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2246481 5 5 :=
  Bevel.agree (xs:=[⟨175969,2410,2094600,42635689127929989705,27013⟩,⟨175432,2356,2103038,42710666341932986435,24311⟩,⟨175668,2357,2119914,42844485554322829947,24311⟩,⟨176052,2358,2148040,43067191079716962642,24311⟩,⟨176523,2360,2181791,43335571876116123516,24311⟩,⟨176983,2361,2215542,43605574134723934796,24311⟩,⟨177419,2363,2246480,43854293132944444171,24311⟩]) (by decide +kernel)
private theorem Lower9x15p0g5x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2246481 2402616 5 5 :=
  Bevel.agree (xs:=[⟨177730,2364,2268981,44043461219983482840,21610⟩,⟨177935,2364,2284450,44168351972213851885,21610⟩,⟨177513,2315,2301326,44299585703677640884,21610⟩,⟨177791,2315,2322673,44469561662238144214,21610⟩,⟨178124,2315,2348356,44673592636281438052,21610⟩,⟨178476,2315,2375425,44889770288098991280,21610⟩,⟨178829,2315,2402615,45107082606055429647,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g5x14 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2402616 2472100 5 5 :=
  Bevel.agree (xs:=[⟨179168,2315,2428672,45316475155937652311,21610⟩,⟨179464,2316,2450386,45491634668217231648,21610⟩,⟨179661,2315,2466671,45622910865394590080,21610⟩,⟨179732,2315,2472099,45667126119269418517,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g6x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2260543 6 6 :=
  Bevel.agree (xs:=[⟨175897,2404,2094600,42631808909473527649,29482⟩,⟨175495,2355,2108663,42751159563872913616,27013⟩,⟨175854,2357,2133976,42951419783519775007,27013⟩,⟨176312,2358,2167727,43218815303403947297,27013⟩,⟨176784,2360,2201478,43488199087431472103,27013⟩,⟨177244,2361,2235229,43767270477928273628,24311⟩,⟨177592,2362,2260542,43970886443665879883,24311⟩]) (by decide +kernel)
private theorem Lower9x15p0g6x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2260543 2399852 6 6 :=
  Bevel.agree (xs:=[⟨177829,2363,2277418,44107303888308914011,24311⟩,⟨177386,2315,2291481,44217690103997551518,24311⟩,⟨177605,2315,2308357,44351435533233436030,24311⟩,⟨177871,2315,2328825,44521509264606301094,21610⟩,⟨178161,2315,2351212,44699326168077757321,21610⟩,⟨178480,2315,2375767,44895331594500405647,21610⟩,⟨178793,2315,2399851,45088063979130633634,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g6x14 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2399852 2472100 6 6 :=
  Bevel.agree (xs:=[⟨179116,2315,2424687,45287382707189977560,21610⟩,⟨179385,2315,2445430,45454036525092574796,21610⟩,⟨179616,2316,2462098,45589035384183071262,21610⟩,⟨179732,2315,2472099,45670004229609159667,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g7x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2278825 7 7 :=
  Bevel.agree (xs:=[⟨175653,2409,2072100,42421336218984285208,38126⟩,⟨176243,2395,2128351,42901888805196601824,31335⟩,⟨176387,2358,2173352,43260799909149661202,29482⟩,⟨176920,2359,2212728,43578826871728244622,28170⟩,⟨177343,2360,2243666,43831101966063023348,27013⟩,⟨177654,2361,2266167,44012296226227968287,27013⟩,⟨177834,2362,2278824,44114003947906030228,27013⟩]) (by decide +kernel)
private theorem Lower9x15p0g7x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2278825 2413822 7 7 :=
  Bevel.agree (xs:=[⟨177386,2315,2291481,44221375147190046468,24311⟩,⟨177605,2315,2308357,44355185828928785090,24311⟩,⟨177837,2315,2326266,44497159684604156691,24311⟩,⟨178104,2315,2346774,44660831790300555047,24311⟩,⟨178384,2315,2368314,44832793481369192202,24311⟩,⟨178678,2315,2391017,45020347702843052170,21610⟩,⟨178975,2315,2413821,45203526242643877018,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g7x14 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2413822 2472100 7 7 :=
  Bevel.agree (xs:=[⟨179235,2315,2433854,45364186363990602278,21610⟩,⟨179452,2315,2450586,45498516705156068997,21610⟩,⟨179644,2315,2465376,45618046539783818021,21610⟩,⟨179732,2315,2472099,45672882424233173657,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g8x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2327593 8 8 :=
  Bevel.agree (xs:=[⟨176038,2366,2139600,42967656782452446832,38126⟩,⟨176821,2357,2207101,43513464781166490820,35502⟩,⟨177442,2359,2252102,43890023260430671420,31335⟩,⟨177752,2360,2274603,44076933150831031424,29482⟩,⟨177367,2315,2290072,44202967885914569492,28170⟩,⟨177587,2315,2306948,44337307773525710902,28170⟩,⟨177855,2315,2327592,44504733544902115960,27013⟩]) (by decide +kernel)
private theorem Lower9x15p0g8x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2327593 2455114 8 8 :=
  Bevel.agree (xs:=[⟨178119,2315,2347913,44666572212480085980,27013⟩,⟨178396,2315,2369257,44836702168014922925,27013⟩,⟨178667,2315,2390147,45010999428399913161,24311⟩,⟨178900,2315,2408075,45154691401306157448,24311⟩,⟨179134,2315,2426082,45304982339527867710,21610⟩,⟨179339,2315,2441901,45431812072675693945,21610⟩,⟨179511,2315,2455113,45538360257205814134,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g8x14 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2455114 2472100 8 8 :=
  Bevel.agree (xs:=[⟨179663,2315,2466791,45632747354533369694,21610⟩,⟨179732,2315,2472099,45675761123578359527,21610⟩]) (by decide +kernel)
private theorem Lower9x15p0g9x0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2399761 9 9 :=
  Bevel.agree (xs:=[⟨175891,2354,2139600,42976084853299385545,38126⟩,⟨177674,2354,2274601,44051354436786761837,38126⟩,⟨177532,2315,2302727,44293262417054930230,33187⟩,⟨177910,2315,2331838,44530644127092393621,31335⟩,⟨178251,2315,2358137,44745563763076583918,29482⟩,⟨178529,2315,2379505,44920321923999484029,28170⟩,⟨178792,2315,2399760,45082361250837606931,28170⟩]) (by decide +kernel)
private theorem Lower9x15p0g9x7 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 2399761 2472100 9 9 :=
  Bevel.agree (xs:=[⟨179027,2315,2417845,45230668839469745897,27013⟩,⟨179225,2315,2433104,45353093968241627765,27013⟩,⟨179383,2315,2445290,45457563620822610445,24311⟩,⟨179503,2315,2454506,45544696335574695317,9261⟩,⟨179603,2315,2462203,45604689873288775001,15822⟩,⟨179691,2315,2469007,45659547724794328537,15822⟩,⟨179732,2315,2472099,45678808640989968545,21610⟩]) (by decide +kernel)
theorem edgeLower9x15p0 : Bevel.Coverage 15 9 200000 77179 77179 77179 9 9 945085 2315 48160714688764433137696 1966065 2472100 0 9 := (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g0x0 Lower9x15p0g0x7) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g1x0 Lower9x15p0g1x7) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g2x0 Lower9x15p0g2x7) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g3x0 (Bevel.Coverage.join Lower9x15p0g3x7 Lower9x15p0g3x14)) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g4x0 (Bevel.Coverage.join Lower9x15p0g4x7 Lower9x15p0g4x14)) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g5x0 (Bevel.Coverage.join Lower9x15p0g5x7 Lower9x15p0g5x14)) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g6x0 (Bevel.Coverage.join Lower9x15p0g6x7 Lower9x15p0g6x14)) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g7x0 (Bevel.Coverage.join Lower9x15p0g7x7 Lower9x15p0g7x14)) (Bevel.Coverage.stack (Bevel.Coverage.join Lower9x15p0g8x0 (Bevel.Coverage.join Lower9x15p0g8x7 Lower9x15p0g8x14)) (Bevel.Coverage.join Lower9x15p0g9x0 Lower9x15p0g9x7))))))))))
theorem lane9_15 : LeadPlan 15 9 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower9x15p0 edgeLower9x15p0) (LeadLane.lift (west15p9 r)))
end Pine71.Swell
end PartP16LeadRows14

section PartP16LeadRows15
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower9x13p0p0 : Card 13 9 200000 74130 478496 2339 38515451868364094308384 := by
  have hp : pageMix 13 9 200000 74130 478496 2339 2489 20352157 [⟨6488,21906764⟩,⟨11820,25269774⟩,⟨14054,25606842⟩,⟨17034,26901763⟩,⟨23988,31770736⟩,⟨30941,37805888⟩,⟨40212,46613619⟩,⟨50352,56797967⟩,⟨76427,84608801⟩,⟨111195,121739468⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower9x13p0p1 : Card 13 9 200000 74130 956993 2339 42590120193530643087392 := by
  have hp : pageMix 13 9 200000 74130 956993 2339 3529 28858757 [⟨9195,31055416⟩,⟨16751,35812570⟩,⟨21707,36937488⟩,⟨28315,40728897⟩,⟨34923,45774190⟩,⟨43735,53464539⟩,⟨46488,56101795⟩,⟨63009,73523420⟩,⟨83660,95444908⟩,⟨111195,124769096⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower9x13p0 : LeadCard 13 9 200000 74130 956993 2339 40552786030947368697888 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower9x13p0p0 (by decide)) Lower9x13p0p1 (by decide)) (by decide +kernel)
private theorem Lower9x13p0g9x0 : Bevel.Coverage 13 9 200000 74130 74130 74130 9 9 956993 2339 40552786030947368697888 1703923 2007820 0 9 :=
  Bevel.agree (xs:=[⟨172823,2393,1875320,37902252302120630455,0⟩,⟨173623,2385,1941570,38378043747287167632,0⟩,⟨173653,2339,1982976,38670047574500087959,0⟩,⟨173979,2339,2007819,38848196279497303565,0⟩]) (by decide +kernel)
theorem edgeLower9x13p0 : Bevel.Coverage 13 9 200000 74130 74130 74130 9 9 956993 2339 40552786030947368697888 1703923 2007820 0 9 := Lower9x13p0g9x0
theorem lane9_13 : LeadPlan 13 9 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower9x13p0 edgeLower9x13p0) (LeadLane.lift (west13p9 r)))
private theorem Lower8x24p0p0 : Card 24 8 200000 93600 444586 2401 84217700605229862486048 := by
  have hp : pageMix 24 8 200000 93600 444586 2401 3201 26177544 [⟨8343,28173777⟩,⟨15199,32494333⟩,⟨17663,32813132⟩,⟨20950,34093280⟩,⟨28619,39096069⟩,⟨36287,45465667⟩,⟨46513,54909674⟩,⟨49708,58107348⟩,⟨68880,78457901⟩,⟨124800,138081446⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x24p0p1 : Card 24 8 200000 93600 889173 2401 94285463849595280818208 := by
  have hp : pageMix 24 8 200000 93600 889173 2401 4542 37138037 [⟨7665,37919460⟩,⟨11830,39958956⟩,⟨21549,46070669⟩,⟨26967,47135976⟩,⟨34191,50903660⟩,⟨41415,56067340⟩,⟨51049,65583204⟩,⟨64594,79561795⟩,⟨82656,98492006⟩,⟨124800,143124524⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower8x24p0 : LeadCard 24 8 200000 93600 889173 2401 89251582227412571652128 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower8x24p0p0 (by decide)) Lower8x24p0p1 (by decide)) (by decide +kernel)
private theorem Lower8x24p0g8x0 : Bevel.Coverage 24 8 200000 93600 93600 93600 8 8 889173 2401 89251582227412571652128 3145704 3211360 0 8 :=
  Bevel.agree (xs:=[⟨193332,2501,3211359,73742557980160386375,0⟩]) (by decide +kernel)
theorem edgeLower8x24p0 : Bevel.Coverage 24 8 200000 93600 93600 93600 8 8 889173 2401 89251582227412571652128 3145704 3211360 0 8 := Lower8x24p0g8x0
theorem lane8_24 : LeadPlan 24 8 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower8x24p0 edgeLower8x24p0) (LeadLane.lift (west24p8 r)))
private theorem Lower8x23p0p0 : Card 23 8 200000 91760 475922 2438 76780373299407246852128 := by
  have hp : pageMix 23 8 200000 91760 475922 2438 3044 24902283 [⟨7936,26801467⟩,⟨14459,30912922⟩,⟨20120,32529861⟩,⟨27669,37535448⟩,⟨35217,43870381⟩,⟨45283,53229314⟩,⟨50001,57831719⟩,⟨56292,64510766⟩,⟨84600,94655495⟩,⟨122346,134938513⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x23p0p1 : Card 23 8 200000 91760 951844 2438 85461695672625364205600 := by
  have hp : pageMix 23 8 200000 91760 951844 2438 4320 35324322 [⟨7291,36068034⟩,⟨11253,38008892⟩,⟨20498,43824214⟩,⟨25842,44909917⟩,⟨32969,48709612⟩,⟨42470,55791698⟩,⟨49597,62670877⟩,⟨62959,76549465⟩,⟨80775,95289050⟩,⟨122346,139389422⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower8x23p0 : LeadCard 23 8 200000 91760 951844 2438 81121029925755772974658 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower8x23p0p0 (by decide)) Lower8x23p0p1 (by decide)) (by decide +kernel)
private theorem Lower8x23p0g8x0 : Bevel.Coverage 23 8 200000 91760 91760 91760 8 8 951844 2438 81121029925755772974658 3014633 3119220 0 8 :=
  Bevel.agree (xs:=[⟨192477,2544,3119219,69254850555836099469,0⟩]) (by decide +kernel)
theorem edgeLower8x23p0 : Bevel.Coverage 23 8 200000 91760 91760 91760 8 8 951844 2438 81121029925755772974658 3014633 3119220 0 8 := Lower8x23p0g8x0
theorem lane8_23 : LeadPlan 23 8 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower8x23p0 edgeLower8x23p0) (LeadLane.lift (west23p8 r)))
private theorem Lower8x22p0p0 : Card 22 8 200000 90960 483569 2488 72941997687987765248032 := by
  have hp : pageMix 22 8 200000 90960 483569 2488 2990 24459091 [⟨7795,26324833⟩,⟨14202,30363554⟩,⟨19821,31981773⟩,⟨27313,36974174⟩,⟨34805,43281590⟩,⟨44795,52588493⟩,⟨51038,58680602⟩,⟨55721,63650685⟩,⟨83817,93580063⟩,⟨121280,133567103⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x22p0p1 : Card 22 8 200000 90960 967139 2488 81034536100555074306080 := by
  have hp : pageMix 22 8 200000 90960 967139 2488 4242 34693661 [⟨7160,35423900⟩,⟨11052,37330696⟩,⟨20133,43043596⟩,⟨25440,44132451⟩,⟨32518,47931207⟩,⟨41954,54995871⟩,⟨49032,61467622⟩,⟨62301,75287797⟩,⟨79995,93927641⟩,⟨121280,137756096⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower8x22p0 : LeadCard 22 8 200000 90960 967139 2488 76988266894271419777056 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower8x22p0p0 (by decide)) Lower8x22p0p1 (by decide)) (by decide +kernel)
private theorem Lower8x22p0g0x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 0 0 :=
  Bevel.agree (xs:=[⟨192384,2614,3047079,66739736955161129090,31836⟩]) (by decide +kernel)
private theorem Lower8x22p0g1x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 1 1 :=
  Bevel.agree (xs:=[⟨192349,2612,3047079,66754389393100302517,31836⟩]) (by decide +kernel)
private theorem Lower8x22p0g2x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 2 2 :=
  Bevel.agree (xs:=[⟨192314,2610,3047079,66769038460289332660,31836⟩]) (by decide +kernel)
private theorem Lower8x22p0g3x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 3 3 :=
  Bevel.agree (xs:=[⟨192280,2608,3047079,66773643081989404458,33200⟩]) (by decide +kernel)
private theorem Lower8x22p0g4x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 4 4 :=
  Bevel.agree (xs:=[⟨192228,2605,3047079,66778587456807057038,34747⟩]) (by decide +kernel)
private theorem Lower8x22p0g5x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 5 5 :=
  Bevel.agree (xs:=[⟨192176,2602,3047079,66782513773747178544,36930⟩]) (by decide +kernel)
private theorem Lower8x22p0g6x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 6 6 :=
  Bevel.agree (xs:=[⟨192037,2594,3047079,66770613684796549687,41842⟩]) (by decide +kernel)
private theorem Lower8x22p0g7x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 7 7 :=
  Bevel.agree (xs:=[⟨191811,2581,3047079,66776035174712347732,44934⟩]) (by decide +kernel)
private theorem Lower8x22p0g8x0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 8 8 :=
  Bevel.agree (xs:=[⟨191551,2566,3047079,66803886610169670100,44934⟩]) (by decide +kernel)
theorem edgeLower8x22p0 : Bevel.Coverage 22 8 200000 90960 90960 90960 8 8 967139 2488 76988266894271419777056 2883562 3047080 0 8 := (Bevel.Coverage.stack Lower8x22p0g0x0 (Bevel.Coverage.stack Lower8x22p0g1x0 (Bevel.Coverage.stack Lower8x22p0g2x0 (Bevel.Coverage.stack Lower8x22p0g3x0 (Bevel.Coverage.stack Lower8x22p0g4x0 (Bevel.Coverage.stack Lower8x22p0g5x0 (Bevel.Coverage.stack Lower8x22p0g6x0 (Bevel.Coverage.stack Lower8x22p0g7x0 Lower8x22p0g8x0))))))))
theorem lane8_22 : LeadPlan 22 8 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower8x22p0 edgeLower8x22p0) (LeadLane.lift (west22p8 r)))
end Pine71.Swell
end PartP16LeadRows15

section PartP16LeadRows16
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem Lower8x21p0p0 : Card 21 8 200000 88862 200000 2595 61327457768010932027424 := by
  have hp : pageMix 21 8 200000 88862 200000 2595 1852 15147931 [⟨4830,16307527⟩,⟨8801,18815280⟩,⟨10445,19060753⟩,⟨12638,20006949⟩,⟨17754,23572261⟩,⟨21865,27090871⟩,⟨27347,32197574⟩,⟨32828,37557523⟩,⟨40138,44920004⟩,⟨46990,51949720⟩,⟨56126,61438922⟩,⟨62522,68272094⟩,⟨118482,128076689⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x21p0p1 : Card 21 8 200000 88862 327512 2595 63509401604937324953632 := by
  have hp : pageMix 21 8 200000 88862 327512 2595 2373 19408939 [⟨4007,19819849⟩,⟨6187,20892124⟩,⟨11273,24101222⟩,⟨13683,24510838⟩,⟨16898,26028364⟩,⟨20113,28167048⟩,⟨24400,31558386⟩,⟨31901,38272327⟩,⟨36188,42355354⟩,⟨41904,47960188⟩,⟨54406,60592378⟩,⟨63783,70570713⟩,⟨118482,129000332⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x21p0p2 : Card 21 8 200000 88862 491268 2595 66125171818070747906080 := by
  have hp : pageMix 21 8 200000 88862 491268 2595 2909 23801899 [⟨4913,24304761⟩,⟨7585,25617412⟩,⟨13821,29548643⟩,⟨16174,29868805⟩,⟨19313,31135706⟩,⟨22451,32992648⟩,⟨26636,36025705⟩,⟨33959,42198883⟩,⟨38144,46016118⟩,⟨43724,51303828⟩,⟨54403,61848583⟩,⟨81865,91116425⟩,⟨118482,130208437⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x21p0p3 : Card 21 8 200000 88862 655024 2595 68609678500878446755872 := by
  have hp : pageMix 21 8 200000 88862 655024 2595 3365 27514146 [⟨5680,28095101⟩,⟨8768,29610830⟩,⟨15973,34149704⟩,⟨18278,34414014⟩,⟨21352,35511104⟩,⟨24426,37164927⟩,⟨28525,39924626⟩,⟨35697,45661709⟩,⟨45261,54276471⟩,⟨52732,61429035⟩,⟨55721,64596057⟩,⟨82618,93194210⟩,⟨118482,131441849⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x21p0p4 : Card 21 8 200000 88862 818780 2595 70999612436468543258656 := by
  have hp : pageMix 21 8 200000 88862 818780 2595 3765 30791393 [⟨6355,31440303⟩,⟨9810,33134556⟩,⟨17872,38209945⟩,⟨20134,38435001⟩,⟨23151,39406555⟩,⟨26168,40902723⟩,⟨30191,43441980⟩,⟨37230,48813011⟩,⟨46617,57001695⟩,⟨51016,61076336⟩,⟨56883,67231419⟩,⟨83282,95214056⟩,⟨118482,132701296⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower8x21p0p5 : Card 21 8 200000 88862 982537 2595 73323968026086450659360 := by
  have hp : pageMix 21 8 200000 88862 982537 2595 4128 33759670 [⟨6968,34470684⟩,⟨10755,36326415⟩,⟨19592,41886535⟩,⟨21815,42081819⟩,⟨24781,42955711⟩,⟨27746,44324365⟩,⟨31700,46679780⟩,⟨38619,51735674⟩,⟨47846,59546243⟩,⟨50729,62268832⟩,⟨68027,80426654⟩,⟨89650,103323676⟩,⟨118482,133987540⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower8x21p0 : LeadCard 21 8 200000 88862 982537 2595 67235393861135903738539 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil Lower8x21p0p0 (by decide)) Lower8x21p0p1 (by decide)) Lower8x21p0p2 (by decide)) Lower8x21p0p3 (by decide)) Lower8x21p0p4 (by decide)) Lower8x21p0p5 (by decide)) (by decide +kernel)
private theorem Lower8x21p0g0x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 0 0 :=
  Bevel.agree (xs:=[⟨190921,2647,2909940,61991814731386415072,31102⟩,⟨191296,2595,2994939,62960773952864121296,31102⟩]) (by decide +kernel)
private theorem Lower8x21p0g1x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 1 1 :=
  Bevel.agree (xs:=[⟨190887,2645,2909940,62003922303871155006,31102⟩,⟨191296,2595,2994939,62975239069162062566,31102⟩]) (by decide +kernel)
private theorem Lower8x21p0g2x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 2 2 :=
  Bevel.agree (xs:=[⟨190671,2642,2898690,61883131678218434903,31102⟩,⟨191296,2595,2994939,62989704641169784856,31102⟩]) (by decide +kernel)
private theorem Lower8x21p0g3x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 3 3 :=
  Bevel.agree (xs:=[⟨190272,2638,2876190,61619457814271912392,32435⟩,⟨191296,2595,2994939,63004171922017764231,31102⟩]) (by decide +kernel)
private theorem Lower8x21p0g4x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 4 4 :=
  Bevel.agree (xs:=[⟨190040,2634,2864940,61499946709957549525,32435⟩,⟨190941,2595,2970565,62732007485152534883,31102⟩,⟨191296,2595,2994939,63036511825769909145,27992⟩]) (by decide +kernel)
private theorem Lower8x21p0g5x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 5 5 :=
  Bevel.agree (xs:=[⟨189543,2629,2836815,61173798356765847714,33945⟩,⟨190001,2595,2905995,61974785557428047497,33945⟩,⟨191296,2595,2994939,63033109104270296656,31102⟩]) (by decide +kernel)
private theorem Lower8x21p0g6x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 6 6 :=
  Bevel.agree (xs:=[⟨189234,2615,2831190,61085739628732578454,40877⟩,⟨189806,2595,2892596,61824713104795812244,36078⟩,⟨190923,2595,2969354,62740416329503362128,32435⟩,⟨191296,2595,2994939,63059029771325933865,27992⟩]) (by decide +kernel)
private theorem Lower8x21p0g7x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 7 7 :=
  Bevel.agree (xs:=[⟨190058,2595,2909940,62007990044404847223,43898⟩,⟨190832,2595,2963065,62669290773241237256,36078⟩,⟨191296,2595,2994939,63070290440051114407,27992⟩]) (by decide +kernel)
private theorem Lower8x21p0g8x0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 8 8 :=
  Bevel.agree (xs:=[⟨190386,2595,2932440,62300319288176729522,43898⟩,⟨190954,2595,2971502,62770999405218781095,40877⟩,⟨191296,2595,2994939,63090945496595301865,10663⟩]) (by decide +kernel)
theorem edgeLower8x21p0 : Bevel.Coverage 21 8 200000 88862 88862 88862 8 8 982537 2595 67235393861135903738539 2752491 2994940 0 8 := (Bevel.Coverage.stack Lower8x21p0g0x0 (Bevel.Coverage.stack Lower8x21p0g1x0 (Bevel.Coverage.stack Lower8x21p0g2x0 (Bevel.Coverage.stack Lower8x21p0g3x0 (Bevel.Coverage.stack Lower8x21p0g4x0 (Bevel.Coverage.stack Lower8x21p0g5x0 (Bevel.Coverage.stack Lower8x21p0g6x0 (Bevel.Coverage.stack Lower8x21p0g7x0 Lower8x21p0g8x0))))))))
theorem lane8_21 : LeadPlan 21 8 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower8x21p0 edgeLower8x21p0) (LeadLane.lift (west21p8 r)))
private theorem Lower6x19p0p0 : Card 19 6 285000 141656 997500 4570 238201937285529949175840 := by
  have hp : pageMix 19 6 285000 141656 997500 4570 3394 27753523 [⟨8850,29879544⟩,⟨16126,34476804⟩,⟨22713,36424780⟩,⟨31496,42370269⟩,⟨40279,49835918⟩,⟨51991,60813564⟩,⟨68459,77149474⟩,⟨90418,99655574⟩,⟨97737,107254091⟩,⟨141656,154160032⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem Lower6x19p0p1 : Card 19 6 285000 141656 1995000 4570 260343661174203537686560 := by
  have hp : pageMix 19 6 285000 141656 1995000 4570 4807 39309707 [⟨12532,42315266⟩,⟨22834,48817813⟩,⟨26842,49380749⟩,⟨32187,51587355⟩,⟨44658,60036811⟩,⟨57129,70644113⟩,⟨73757,86236844⟩,⟨93156,105422284⟩,⟨100084,112659037⟩,⟨141656,157000533⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLower6x19p0 : LeadCard 19 6 285000 141656 1995000 4570 249272793680565292285665 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add LeadTab.nil Lower6x19p0p0 (by decide)) Lower6x19p0p1 (by decide)) (by decide +kernel)
private theorem Lower6x19p0g0x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 0 0 :=
  Bevel.agree (xs:=[⟨280708,4813,2590659,268477152650632532011,54113⟩]) (by decide +kernel)
private theorem Lower6x19p0g1x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 1 1 :=
  Bevel.agree (xs:=[⟨280604,4806,2590659,268604717770481016293,54113⟩]) (by decide +kernel)
private theorem Lower6x19p0g2x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 2 2 :=
  Bevel.agree (xs:=[⟨280501,4799,2590659,268734606569410428404,54113⟩]) (by decide +kernel)
private theorem Lower6x19p0g3x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 3 3 :=
  Bevel.agree (xs:=[⟨280397,4792,2590659,268862653657983239793,54113⟩]) (by decide +kernel)
private theorem Lower6x19p0g4x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 4 4 :=
  Bevel.agree (xs:=[⟨280264,4783,2590659,268931618513130088884,57512⟩]) (by decide +kernel)
private theorem Lower6x19p0g5x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 5 5 :=
  Bevel.agree (xs:=[⟨279524,4751,2580660,268251090182130517885,69978⟩,⟨280146,4775,2590659,269080743934446265193,57512⟩]) (by decide +kernel)
private theorem Lower6x19p0g6x0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 6 6 :=
  Bevel.agree (xs:=[⟨279640,4740,2590659,269138111821860845124,69978⟩]) (by decide +kernel)
theorem edgeLower6x19p0 : Bevel.Coverage 19 6 285000 141656 141656 141656 6 6 1995000 4570 249272793680565292285665 2490349 2590660 0 6 := (Bevel.Coverage.stack Lower6x19p0g0x0 (Bevel.Coverage.stack Lower6x19p0g1x0 (Bevel.Coverage.stack Lower6x19p0g2x0 (Bevel.Coverage.stack Lower6x19p0g3x0 (Bevel.Coverage.stack Lower6x19p0g4x0 (Bevel.Coverage.stack Lower6x19p0g5x0 Lower6x19p0g6x0))))))
theorem lane6_19 : LeadPlan 19 6 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLower6x19p0 edgeLower6x19p0) (LeadLane.lift (west19p6 r)))
end Pine71.Swell
end PartP16LeadRows16
