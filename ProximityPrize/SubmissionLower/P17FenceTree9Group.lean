import ProximityPrize.SubmissionLower.P17FenceBirch9Group
import ProximityPrize.SubmissionLower.P17LeadBoundGroup
import ProximityPrize.SubmissionLower.P17FenceBirch4Group
import ProximityPrize.SubmissionLower.P17FenceBeach29x0Group
import ProximityPrize.SubmissionLower.P16FenceCliff30
import ProximityPrize.SubmissionLower.P16FenceCliff31
import ProximityPrize.SubmissionLower.P16FenceCliff32
import ProximityPrize.SubmissionLower.P17FenceHill10Group
import ProximityPrize.SubmissionLower.P17FenceHill3Group
import ProximityPrize.SubmissionLower.P16FenceHill7
import ProximityPrize.SubmissionLower.P17FenceIce1Group
import ProximityPrize.SubmissionLower.P17FenceTree7Group
import ProximityPrize.SubmissionLower.P16FenceTree11

section PartP16FenceTree9
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 560000000
set_option maxRecDepth 96000

namespace Pine71.Swell
open Bevel
private theorem LowerTree26index14p0p0 : Card 26 14 427000 169092 427000 3237 2479451549428224576454688 := by
  have hp : pageMix 26 14 427000 169092 427000 3237 6423 52522007 [⟨10837,53622685⟩,⟨16723,56497173⟩,⟨30457,65116355⟩,⟨40010,67388251⟩,⟨45469,70193974⟩,⟨52748,74922003⟩,⟨61240,82651521⟩,⟨82470,104122114⟩,⟨120683,143998527⟩,⟨171635,197904986⟩,⟨212578,241431578⟩,⟨267169,299589328⟩,⟨394548,435514536⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem LowerTree26index14p0p1 : Card 26 14 427000 169092 507892 3237 2529477122556632751931424 := by
  have hp : pageMix 26 14 427000 169092 507892 3237 7014 57352836 [⟨11832,58552622⟩,⟨18258,61687276⟩,⟨33250,71088038⟩,⟨39569,72041845⟩,⟨47996,75701038⟩,⟨52510,79152739⟩,⟨63796,89491895⟩,⟨84864,110308351⟩,⟨122784,149478063⟩,⟨173345,202735239⟩,⟨213974,245825680⟩,⟨268146,303451855⟩,⟨394548,438230529⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem LowerTree26index14p0p2 : Card 26 14 427000 169092 761838 3237 2703887041501603951542304 := by
  have hp : pageMix 26 14 427000 169092 761838 3237 8619 70479994 [⟨15527,72358327⟩,⟨24739,77484563⟩,⟨46234,98848081⟩,⟨51456,99702799⟩,⟨58419,102989264⟩,⟨74667,115003076⟩,⟨87723,126608217⟩,⟨105132,143251475⟩,⟨145752,184266491⟩,⟨191448,231802958⟩,⟨252378,296005105⟩,⟨313308,360600498⟩,⟨394548,447003794⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem LowerTree26index14p0p3 : Card 26 14 427000 169092 1015785 3237 2904234443210707137724448 := by
  have hp : pageMix 26 14 427000 169092 1015785 3237 9972 85694494 [⟨16268,88252502⟩,⟨24663,94902910⟩,⟨40403,109881802⟩,⟨61391,131252943⟩,⟨73046,134390952⟩,⟨88587,144354518⟩,⟨101075,154478220⟩,⟨117726,169415182⟩,⟨156578,207216832⟩,⟨200286,251792125⟩,⟨258565,312514128⟩,⟨316843,373880239⟩,⟨394548,456169287⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLowerTree26index14p0 : LeadCard 26 14 427000 169092 1015785 3237 2645740025208506734215709 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil LowerTree26index14p0p0 (by decide)) LowerTree26index14p0p1 (by decide)) LowerTree26index14p0p2 (by decide)) LowerTree26index14p0p3 (by decide)) (by decide +kernel)
private theorem LowerTree26index14p0g0x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 0 0 :=
  Bevel.agree (xs:=[⟨381425,3308,3593140,1503530849655758212018,49037⟩,⟨383474,3267,3750641,1531462137432198186929,49037⟩,⟨384878,3237,3863142,1551474170460735140223,49037⟩,⟨386451,3237,3949751,1567039641492316454337,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g1x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 1 1 :=
  Bevel.agree (xs:=[⟨381384,3306,3593140,1503601774921969009591,49037⟩,⟨383020,3265,3728141,1527503065257715814532,49037⟩,⟨384470,3237,3840642,1547533153294529025164,49037⟩,⟨386036,3237,3926879,1563012989954560889422,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g2x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 2 2 :=
  Bevel.agree (xs:=[⟨381323,3303,3593140,1503672696558384600265,49037⟩,⟨383020,3265,3728141,1527585897885451544634,49037⟩,⟨384266,3237,3829392,1545605420336483515186,49037⟩,⟨385790,3237,3913333,1560663070386706843531,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g3x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 3 3 :=
  Bevel.agree (xs:=[⟨381282,3301,3593140,1503743619478811837619,49037⟩,⟨382999,3264,3728141,1527662772912920436212,49037⟩,⟨384266,3237,3829392,1545688556007389866774,49037⟩,⟨385621,3237,3904007,1559076161606754697613,49037⟩,⟨386637,3237,3959967,1569152163559846736134,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g4x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 4 4 :=
  Bevel.agree (xs:=[⟨381241,3299,3593140,1503814538768644615935,49037⟩,⟨382977,3263,3728141,1527729873237469803329,49037⟩,⟨384061,3237,3818142,1543750784140543273223,49037⟩,⟨385518,3237,3898382,1558142693676471689615,49037⟩,⟨386520,3237,3953546,1568078861465146556510,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g5x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 5 5 :=
  Bevel.agree (xs:=[⟨381180,3296,3593140,1503885459341990369294,49037⟩,⟨382956,3262,3728141,1527807793222083979165,49037⟩,⟨384061,3237,3818142,1543833421707812175288,49037⟩,⟨385336,3237,3888352,1556427067829734613246,49037⟩,⟨386258,3237,3939128,1565565780470139627125,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g6x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 6 6 :=
  Bevel.agree (xs:=[⟨381139,3294,3593140,1503956376283942268542,49037⟩,⟨382729,3261,3716891,1525869362361084585382,49037⟩,⟨383857,3237,3806892,1541905322541987094959,49037⟩,⟨385026,3237,3871291,1553445397199261101439,49037⟩,⟨386001,3237,3924956,1563103168936976804643,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g7x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 7 7 :=
  Bevel.agree (xs:=[⟨381139,3294,3593140,1503492396295241164248,59182⟩,⟨382297,3260,3694391,1521361302927776575592,59182⟩,⟨383780,3262,3773142,1536059961085771235562,49037⟩,⟨384470,3237,3840643,1548035000070117523463,49037⟩,⟨385409,3237,3892385,1557321570065443658417,49037⟩,⟨386095,3237,3930113,1564123491944073455227,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g8x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 8 8 :=
  Bevel.agree (xs:=[⟨381057,3290,3593140,1503568662090300374534,59602⟩,⟨382481,3259,3705641,1523479837743543239938,59182⟩,⟨383244,3237,3773142,1535493508304304620120,59182⟩,⟨384470,3237,3840643,1548118653587358641435,49037⟩,⟨385389,3237,3891269,1557209397570162318774,49037⟩,⟨386002,3237,3925020,1563287917432134161173,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g9x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 9 9 :=
  Bevel.agree (xs:=[⟨380955,3285,3593140,1503341067422861715238,65270⟩,⟨382666,3258,3716891,1525588181071955145534,59602⟩,⟨383448,3237,3784392,1537619830568559776068,59182⟩,⟨384470,3237,3840643,1547690802758768914022,59182⟩,⟨385253,3237,3883761,1555947995803055971883,49037⟩,⟨385791,3237,3913404,1561281211574553779713,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g10x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 10 10 :=
  Bevel.agree (xs:=[⟨380710,3273,3593140,1502970543820063831693,72710⟩,⟨382850,3257,3728141,1527392574460767362196,65270⟩,⟨383653,3237,3795642,1539759021871471983490,59182⟩,⟨384595,3237,3847557,1549050580952506000435,59182⟩,⟨385179,3237,3879680,1554825185191790117320,59182⟩,⟨385645,3237,3905333,1559919560264233193590,49037⟩,⟨385933,3237,3921206,1562777633901611120290,49037⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g11x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 11 11 :=
  Bevel.agree (xs:=[⟨380200,3248,3593140,1502342003243195111340,82855⟩,⟨382808,3255,3728141,1527075541358723384822,72710⟩,⟨383857,3237,3806892,1541560827463310900228,65270⟩,⟨384792,3237,3858384,1551102149812881446468,59602⟩,⟨385328,3237,3887884,1556429113835703277808,59182⟩,⟨385615,3237,3903724,1559273508941376262402,59182⟩,⟨385765,3237,3911946,1560761154168775250956,59182⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g12x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3908745 12 12 :=
  Bevel.agree (xs:=[⟨380159,3246,3593140,1502583721143742014768,82855⟩,⟨382985,3244,3750641,1530752183845841233019,80150⟩,⟨384226,3237,3827230,1545198779596235571136,67975⟩,⟨385009,3237,3870311,1553086279387323899796,65270⟩,⟨385417,3237,3892814,1557419976693927751660,59602⟩,⟨385604,3237,3903091,1559274297346736234994,59602⟩,⟨385707,3237,3908744,1560296123655596478524,59602⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g12x7 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3908745 3910228 12 12 :=
  Bevel.agree (xs:=[⟨385759,3237,3911659,1560832380070126775785,59182⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g13x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3908751 13 13 :=
  Bevel.agree (xs:=[⟨380098,3243,3593140,1502826596948278197353,82855⟩,⟨382835,3237,3750641,1530765781375737991998,82855⟩,⟨384699,3237,3853239,1549562368878793825512,76091⟩,⟨385327,3237,3887866,1556391282374913196244,65270⟩,⟨385572,3237,3901333,1558819725049640826382,65270⟩,⟨385664,3237,3906383,1559732128244768372684,65270⟩,⟨385707,3237,3908750,1560158670834681527499,65270⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g13x7 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3908751 3910228 13 13 :=
  Bevel.agree (xs:=[⟨385724,3237,3909696,1560327320340685799564,65270⟩,⟨385730,3237,3910054,1560386845912728985778,65270⟩,⟨385732,3237,3910166,1560406688027141926022,65270⟩,⟨385733,3237,3910221,1560416609131936521105,65270⟩,⟨385733,3237,3910227,1560416609131936521105,65270⟩]) (by decide +kernel)
private theorem LowerTree26index14p0g14x0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 14 14 :=
  Bevel.agree (xs:=[⟨380169,3241,3593140,1504154066977620681386,82855⟩,⟨382835,3237,3750641,1531014466550370839923,82855⟩,⟨385009,3237,3870331,1552420032027280328125,82855⟩,⟨385643,3237,3905241,1559310446143543546221,72710⟩,⟨385733,3237,3910227,1560447872741770539074,67975⟩]) (by decide +kernel)
theorem edgeLowerTree26index14p0 : Bevel.Coverage 26 14 427000 169092 169092 169092 14 14 1015785 3237 2645740025208506734215709 3407846 3910228 0 14 := (Bevel.Coverage.stack LowerTree26index14p0g0x0 (Bevel.Coverage.stack LowerTree26index14p0g1x0 (Bevel.Coverage.stack LowerTree26index14p0g2x0 (Bevel.Coverage.stack LowerTree26index14p0g3x0 (Bevel.Coverage.stack LowerTree26index14p0g4x0 (Bevel.Coverage.stack LowerTree26index14p0g5x0 (Bevel.Coverage.stack LowerTree26index14p0g6x0 (Bevel.Coverage.stack LowerTree26index14p0g7x0 (Bevel.Coverage.stack LowerTree26index14p0g8x0 (Bevel.Coverage.stack LowerTree26index14p0g9x0 (Bevel.Coverage.stack LowerTree26index14p0g10x0 (Bevel.Coverage.stack LowerTree26index14p0g11x0 (Bevel.Coverage.stack (Bevel.Coverage.join LowerTree26index14p0g12x0 LowerTree26index14p0g12x7) (Bevel.Coverage.stack (Bevel.Coverage.join LowerTree26index14p0g13x0 LowerTree26index14p0g13x7) LowerTree26index14p0g14x0))))))))))))))
private theorem LowerTree26index14p1p0 : Card 26 14 427000 172507 428680 3146 2640103071329112635211808 := by
  have hp : pageMix 26 14 427000 172507 428680 3146 6476 52957803 [⟨10927,54067706⟩,⟨16862,56966288⟩,⟨30710,65657371⟩,⟨40465,68002117⟩,⟨47898,72013311⟩,⟨53473,76227042⟩,⟨66481,88827726⟩,⟨83825,106390028⟩,⟨122848,147052123⟩,⟨174879,202068721⟩,⟨216689,246504150⟩,⟨272437,305884125⟩,⟨402516,444678249⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem LowerTree26index14p1p1 : Card 26 14 427000 172507 507892 3146 2693480485030584182112288 := by
  have hp : pageMix 26 14 427000 172507 507892 3146 7059 57713281 [⟨11907,58920968⟩,⟨18373,62075450⟩,⟨33460,71536414⟩,⟨40837,72819230⟩,⟨46371,75614003⟩,⟨63586,90478925⟩,⟨77419,103873605⟩,⟨95865,122494056⟩,⟨138904,167234146⟩,⟨187322,218334013⟩,⟨251880,286891681⟩,⟨316438,355646011⟩,⟨402516,447453994⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem LowerTree26index14p1p2 : Card 26 14 427000 172507 761838 3146 2885308788421220454367264 := by
  have hp : pageMix 26 14 427000 172507 761838 3146 8675 70921422 [⟨19933,75237037⟩,⟨31995,86522898⟩,⟨48078,102789939⟩,⟨60477,106958178⟩,⟨77011,119091432⟩,⟨90296,130843227⟩,⟨108011,147723308⟩,⟨125726,165323471⟩,⟨149346,189381650⟩,⟨195846,237706646⟩,⟨257847,303001125⟩,⟨319848,368710177⟩,⟨402516,456613890⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem LowerTree26index14p1p3 : Card 26 14 427000 172507 1015785 3146 3105428457102062580138016 := by
  have hp : pageMix 26 14 427000 172507 1015785 3146 10029 88519855 [⟨16619,91263694⟩,⟨25407,98315714⟩,⟨41884,114089604⟩,⟨63855,136521387⟩,⟨75702,139669890⟩,⟨91500,149697576⟩,⟨104194,159917219⟩,⟨121120,175025184⟩,⟨160615,213335475⟩,⟨205045,258570035⟩,⟨264286,320233100⟩,⟨323527,382575132⟩,⟨402516,466191089⟩]=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
theorem cardLowerTree26index14p1 : LeadCard 26 14 427000 172507 1015785 3146 2821898379068810461407984 := by
  exact LeadTab.done (LeadTab.add (LeadTab.add (LeadTab.add (LeadTab.add LeadTab.nil LowerTree26index14p1p0 (by decide)) LowerTree26index14p1p1 (by decide)) LowerTree26index14p1p2 (by decide)) LowerTree26index14p1p3 (by decide)) (by decide +kernel)
private theorem LowerTree26index14p1g14x0 : Bevel.Coverage 26 14 427000 172507 172507 172507 14 14 1015785 3146 2821898379068810461407984 3910228 4235620 0 14 :=
  Bevel.agree (xs:=[⟨386026,3213,3955988,1632867019355582063100,0⟩,⟨387197,3216,4017162,1644354028578095944863,0⟩,⟨388375,3219,4078609,1655959498147242277390,0⟩,⟨388597,3172,4152217,1669646458743656416172,0⟩,⟨390085,3176,4230426,1684371191797469956191,0⟩,⟨390172,3176,4235314,1685294036999582364102,0⟩,⟨389457,3146,4235619,1685347081455933529204,0⟩]) (by decide +kernel)
private theorem LowerTree26index14p1g14x7 : Bevel.Coverage 26 14 427000 172507 172507 172507 14 14 1015785 3146 2821898379068810461407984 4235620 4235640 0 14 :=
  Bevel.agree (xs:=[⟨389457,3146,4235638,1685347081455933529204,0⟩,⟨389457,3146,4235639,1685347081455933529204,0⟩]) (by decide +kernel)
theorem edgeLowerTree26index14p1 : Bevel.Coverage 26 14 427000 172507 172507 172507 14 14 1015785 3146 2821898379068810461407984 3910228 4235640 0 14 := (Bevel.Coverage.join LowerTree26index14p1g14x0 LowerTree26index14p1g14x7)
theorem coast14at26 : LeadPlan 26 14 := fun r _ _ => (LeadLane.join (LeadLane.plain cardLowerTree26index14p0 edgeLowerTree26index14p0) (LeadLane.join (LeadLane.plain cardLowerTree26index14p1 edgeLowerTree26index14p1) (LeadLane.lift (birch26p14 r))))
end Pine71.Swell
end PartP16FenceTree9

section PartP16FenceEdge4
set_option linter.all false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem edge14 : Boundary Wall 14 5 43 :=
  Boundary.push (P:=Wall) (i:=5) (u:=14) (Strip.join strip66at21041 (Strip.join strip117at65000 (Strip.summit frost14at5) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=6) (u:=14) (Strip.join strip67at21332 (Strip.join strip118at65000 (Strip.summit frost14at6) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=7) (u:=14) (Strip.join strip68at21623 (Strip.join strip120at65000 (Strip.summit frost14at7) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=8) (u:=14) (Strip.join strip69at21914 (Strip.join strip122at65000 (Strip.summit frost14at8) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=9) (u:=14) (Strip.join strip70at22205 (Strip.join strip123at65000 (Strip.summit frost14at9) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=10) (u:=14) (Strip.join strip71at22496 (Strip.join strip125at65000 (Strip.summit frost14at10) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=11) (u:=14) (Strip.join strip72at22787 (Strip.join strip127at65000 (Strip.summit frost14at11) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=12) (u:=14) (Strip.join strip73at23078 (Strip.join strip129at65000 (Strip.summit frost14at12) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=13) (u:=14) (Strip.join strip74at23369 (Strip.join strip131at65000 (Strip.summit frost14at13) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=14) (u:=14) (Strip.join strip75at23660 (Strip.join strip133at65000 (Strip.summit frost14at14) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=15) (u:=14) (Strip.join strip76at23951 (Strip.join strip135at65000 (Strip.summit frost14at15) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=16) (u:=14) (Strip.join strip77at24242 (Strip.join strip137at65000 (Strip.peak (b:=16) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at16)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=17) (u:=14) (Strip.join strip78at24533 (Strip.join strip139at65000 (Strip.peak (b:=17) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at17)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=18) (u:=14) (Strip.join strip79at24824 (Strip.join strip141at65000 (Strip.peak (b:=18) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at18)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=19) (u:=14) (Strip.join strip80at25115 (Strip.join strip143at65000 (Strip.peak (b:=19) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at19)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=20) (u:=14) (Strip.join strip81at25406 (Strip.join strip145at65000 (Strip.peak (b:=20) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at20)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=21) (u:=14) (Strip.join strip82at25697 (Strip.join strip116at65000 (Strip.peak (b:=21) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at21)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=22) (u:=14) (Strip.join strip83at25988 (Strip.join strip148at65000 (Strip.peak (b:=22) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at22)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=23) (u:=14) (Strip.join strip84at26279 (Strip.join strip150at65000 (Strip.peak (b:=23) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at23)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=24) (u:=14) (Strip.join strip85at26570 (Strip.join strip152at65000 (Strip.peak (b:=24) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at24)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=25) (u:=14) (Strip.join strip86at26861 (Strip.join strip153at65000 (Strip.peak (b:=25) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at25)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=26) (u:=14) (Strip.join strip87at27152 (Strip.join strip155at65000 (Strip.peak (b:=26) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at26)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=27) (u:=14) (Strip.join strip88at27443 (Strip.join strip157at65000 (Strip.join strip158at226000 (Strip.peak (b:=27) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at27)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=28) (u:=14) (Strip.join strip89at27734 (Strip.join strip110at65000 (Strip.join strip111at226000 (Strip.peak (b:=28) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inl Swell.coast14at28)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=29) (u:=14) (Strip.join strip90at28025 (Strip.join strip162at65000 (Strip.join strip163at226000 (Strip.peak (b:=29) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inr Swell.coast14at29)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=30) (u:=14) (Strip.join strip91at28316 (Strip.join strip167at65000 (Strip.join strip168at226000 (Strip.peak (b:=30) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inr Swell.coast14at30)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=31) (u:=14) (Strip.join strip92at28607 (Strip.join strip173at65000 (Strip.peak (b:=31) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inr Swell.coast14at31)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=32) (u:=14) (Strip.join strip93at28898 (Strip.join strip112at65000 (Strip.peak (b:=32) (u:=14) (by exact ⟨by unfold core narrow;decide +kernel,by decide,by decide,by decide +kernel⟩) (Or.inr Swell.coast14at32)) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=33) (u:=14) (Strip.join strip94at29189 (Strip.join strip181at65000 (Strip.summit frost14at33) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=34) (u:=14) (Strip.join strip95at29190 (Strip.join strip186at65000 (Strip.summit frost14at34) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=35) (u:=14) (Strip.join strip96at29190 (Strip.join strip189at65000 (Strip.summit frost14at35) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=36) (u:=14) (Strip.join strip97at29190 (Strip.join strip192at65000 (Strip.summit frost14at36) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=37) (u:=14) (Strip.join strip98at29190 (Strip.join strip194at65000 (Strip.summit frost14at37) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=38) (u:=14) (Strip.join strip99at29190 (Strip.join strip196at65000 (Strip.summit frost14at38) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=39) (u:=14) (Strip.join strip100at29190 (Strip.join strip197at65000 (Strip.summit frost14at39) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=40) (u:=14) (Strip.join strip101at29190 (Strip.join strip198at65000 (Strip.summit frost14at40) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=41) (u:=14) (Strip.join strip102at29190 (Strip.join strip199at65000 (Strip.summit frost14at41) (by decide +kernel)) (by decide +kernel)) <|
  Boundary.push (P:=Wall) (i:=42) (u:=14) (Strip.join strip103at29190 (Strip.summit frost14at42) (by decide +kernel)) <|
  Boundary.stop
end Pine71.Credits
end PartP16FenceEdge4
