import ProximityPrize.SubmissionLower.TimberPrice
import ProximityPrize.SubmissionLower.Brook7x19p2q7f3
import ProximityPrize.SubmissionLower.RillSide8x12p1
import ProximityPrize.SubmissionLower.RillLane
import ProximityPrize.SubmissionLower.LinearMotion107
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.Slateord7_14
import ProximityPrize.SubmissionLower.RillMeter

set_option linter.all false
set_option Elab.async false

section UnitShore7x19p1q7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Shore7x19p1q7k0 : List Node := [⟨1988,12457587⟩,⟨2599,12660178⟩,⟨3209,12930637⟩,⟨4023,13350570⟩,⟨4633,13694462⟩,⟨5447,14181721⟩,⟨6261,14695022⟩,⟨7347,15413409⟩,⟨7861,15437685⟩,⟨8547,15567749⟩,⟨9232,15785953⟩,⟨9624,15943251⟩,⟨10147,16184064⟩,⟨10832,16545046⟩,⟨11747,17093219⟩,⟨12662,17701772⟩,⟨13882,18586291⟩,⟨15167,19587723⟩,⟨15902,20186085⟩,⟨16882,21007635⟩,⟨17617,21639091⟩,⟨18597,22498433⟩,⟨19577,23374891⟩,⟨20884,24566217⟩,⟨22598,26160404⟩,⟨23578,27085365⟩,⟨24885,28331729⟩,⟨27171,30540791⟩,⟨28477,31816577⟩,⟨30220,33532048⟩,⟨32149,35444970⟩,⟨34721,38014785⟩,⟨37293,40602401⟩,⟨40723,44075053⟩,⟨44152,47566272⟩,⟨46111,49567914⟩,⟨48725,52245525⟩,⟨53012,56650668⟩,⟨53502,57155113⟩,⟨54727,58439254⟩,⟨68731,73125071⟩,⟨87404,92709468⟩]
theorem card_Shore7x19p1q7k0 : Timber.StreamCard 19 7 1 7 165000 74918 21726 1000840 2420 23122313166919567478419 := by
  have hp : Timber.pageMix 19 7 165000 74918 1000840 2420 1531 12394485 ns_Shore7x19p1q7k0=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p1q7k0_0 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 0 0 :=
  shoreAgree (xs:=[⟨156850,2461,2530279,26002003664456147916,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_1 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 1 1 :=
  shoreAgree (xs:=[⟨156807,2458,2530279,26011569006368549097,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_2 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 2 2 :=
  shoreAgree (xs:=[⟨156749,2454,2530279,26020727188866537227,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_3 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 3 3 :=
  shoreAgree (xs:=[⟨156706,2451,2530279,26030290441179789310,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_4 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 4 4 :=
  shoreAgree (xs:=[⟨156648,2447,2530279,26039459841879536725,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_5 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 5 5 :=
  shoreAgree (xs:=[⟨156789,2445,2530279,26118485324948678005,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_6 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 6 6 :=
  shoreAgree (xs:=[⟨157067,2444,2530279,26248271988389193525,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_7 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2530280 7 7 :=
  shoreAgree (xs:=[⟨157345,2443,2530279,26378663866717608073,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_8 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2530280 2780280 0 7 :=
  shoreAgree (xs:=[⟨158345,2460,2639654,26702284717255201269,0⟩,⟨159413,2420,2762701,27403106484894223514,0⟩,⟨159652,2420,2780279,27504228660895446901,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p1q7k0 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 23122313166919567478419 2490349 2780280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k0_0 pass_Shore7x19p1q7k0_1) (CoverF.stack pass_Shore7x19p1q7k0_2 pass_Shore7x19p1q7k0_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k0_4 pass_Shore7x19p1q7k0_5) (CoverF.stack pass_Shore7x19p1q7k0_6 pass_Shore7x19p1q7k0_7))) pass_Shore7x19p1q7k0_8)
private def ns_Shore7x19p1q7k1 : List Node := [⟨2026,12698710⟩,⟨2649,12905244⟩,⟨3271,13181039⟩,⟨4101,13609278⟩,⟨4723,13959982⟩,⟨5553,14456885⟩,⟨6383,14980344⟩,⟨7490,15712709⟩,⟨8050,15741438⟩,⟨8797,15892208⟩,⟨9544,16143091⟩,⟨10540,16596487⟩,⟨11287,17005960⟩,⟨12283,17623733⟩,⟨13279,18306522⟩,⟨14607,19294855⟩,⟨16007,20410565⟩,⟨16807,21074901⟩,⟨17874,21985673⟩,⟨18674,22684390⟩,⟨19741,23634263⟩,⟨20808,24601736⟩,⟨22232,25915887⟩,⟨24099,27671388⟩,⟨25166,28688336⟩,⟨26589,30057495⟩,⟨29079,32482643⟩,⟨30502,33882398⟩,⟨32400,35762205⟩,⟨33800,37156849⟩,⟨35667,39025802⟩,⟨37534,40903721⟩,⟨40025,43421061⟩,⟨41892,45315308⟩,⟨44382,47850101⟩,⟨46872,50393137⟩,⟨50193,53795569⟩,⟨52527,56193625⟩,⟨52916,56601500⟩,⟨56548,60409860⟩,⟨72889,77546399⟩,⟨94678,100399033⟩]
theorem card_Shore7x19p1q7k1 : Timber.StreamCard 19 7 1 7 165000 81153 23534 976452 2377 29718589725916831911658 := by
  have hp : Timber.pageMix 19 7 165000 81153 976452 2377 1560 12634503 ns_Shore7x19p1q7k1=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p1q7k1_0 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 0 0 :=
  shoreAgree (xs:=[⟨161029,2498,2790279,32532240507601394797,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_1 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 1 1 :=
  shoreAgree (xs:=[⟨160997,2496,2790279,32540777008409216714,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_2 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 2 2 :=
  shoreAgree (xs:=[⟨160965,2494,2790279,32549314684326809648,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_3 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 3 3 :=
  shoreAgree (xs:=[⟨160949,2493,2790279,32557852835930982300,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_4 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 4 4 :=
  shoreAgree (xs:=[⟨160917,2491,2790279,32566392162801186584,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_5 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 5 5 :=
  shoreAgree (xs:=[⟨160885,2489,2790279,32574931965268339684,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_6 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 6 6 :=
  shoreAgree (xs:=[⟨160854,2487,2790279,32583976154340677625,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_7 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2790280 7 7 :=
  shoreAgree (xs:=[⟨160838,2486,2790279,32592518307771551740,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_8 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2790280 2840280 0 7 :=
  shoreAgree (xs:=[⟨161713,2497,2840279,32954560396728803625,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p1q7k1 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29718589725916831911658 2780280 2840280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k1_0 pass_Shore7x19p1q7k1_1) (CoverF.stack pass_Shore7x19p1q7k1_2 pass_Shore7x19p1q7k1_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k1_4 pass_Shore7x19p1q7k1_5) (CoverF.stack pass_Shore7x19p1q7k1_6 pass_Shore7x19p1q7k1_7))) pass_Shore7x19p1q7k1_8)
end Aster71.Bevel
end UnitShore7x19p1q7

section UnitShore7x19p2q6
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Shore7x19p2q6k0 : List Node := [⟨3287,20590086⟩,⟨4295,20923575⟩,⟨5303,21369503⟩,⟨6647,22061456⟩,⟨7655,22628668⟩,⟨8999,23431813⟩,⟨10343,24278001⟩,⟨12137,25463070⟩,⟨12605,25470927⟩,⟨13229,25535132⟩,⟨13853,25652930⟩,⟨14685,25881584⟩,⟨15309,26099485⟩,⟨16141,26443129⟩,⟨16973,26839281⟩,⟨18083,27436985⟩,⟨18707,27802937⟩,⟨19539,28319973⟩,⟨20371,28866508⟩,⟨21481,29635614⟩,⟨22312,30237555⟩,⟨23422,31071930⟩,⟨24532,31936646⟩,⟨26012,33130011⟩,⟨27467,34341536⟩,⟨29409,36007829⟩,⟨31350,37719850⟩,⟨32460,38716576⟩,⟨33940,40062844⟩,⟨35881,41854593⟩,⟨38470,44283383⟩,⟨41059,46748809⟩,⟨42538,48171055⟩,⟨44512,50082834⟩,⟨47154,52662599⟩,⟨50678,56134996⟩,⟨51001,56463297⟩,⟨52943,58493459⟩,⟨58768,64585900⟩,⟨66535,72714752⟩,⟨75596,82203061⟩,⟨87679,94861540⟩]
theorem card_Shore7x19p2q6k0 : StreamCard 19 7 2 6 165000 75154 17440 783489 2383 24018793346642331291938 := by
  have hp : pageMix 19 7 165000 75154 783489 2383 2531 20485871 ns_Shore7x19p2q6k0=true := by decide +kernel
  refine streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p2q6k0_0 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 0 0 :=
  shoreAgree (xs:=[⟨157069,2429,2580279,26051113274191033451,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_1 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 1 1 :=
  shoreAgree (xs:=[⟨157010,2425,2580279,26059953878563003729,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_2 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 2 2 :=
  shoreAgree (xs:=[⟨156966,2422,2580279,26068983607178444407,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_3 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 3 3 :=
  shoreAgree (xs:=[⟨156922,2419,2580279,26078042340027653970,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_4 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 4 4 :=
  shoreAgree (xs:=[⟨156877,2416,2580279,26086742768534083173,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_5 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 5 5 :=
  shoreAgree (xs:=[⟨156833,2413,2580279,26095849874595501541,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_6 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 6 6 :=
  shoreAgree (xs:=[⟨156864,2410,2580279,26135649775929601261,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_7 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2580280 7 7 :=
  shoreAgree (xs:=[⟨156978,2408,2580279,26203852110338280518,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_8 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2580280 2780280 0 7 :=
  shoreAgree (xs:=[⟨158015,2424,2655279,26546474901618860957,0⟩,⟨158856,2383,2764654,27155581843201251299,0⟩,⟨159065,2383,2780279,27243545952132025720,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p2q6k0 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 24018793346642331291938 2490349 2780280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k0_0 pass_Shore7x19p2q6k0_1) (CoverF.stack pass_Shore7x19p2q6k0_2 pass_Shore7x19p2q6k0_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k0_4 pass_Shore7x19p2q6k0_5) (CoverF.stack pass_Shore7x19p2q6k0_6 pass_Shore7x19p2q6k0_7))) pass_Shore7x19p2q6k0_8)
private def ns_Shore7x19p2q6k1 : List Node := [⟨3385,21209802⟩,⟨3830,21337450⟩,⟨4424,21553499⟩,⟨5462,22012734⟩,⟨6848,22726421⟩,⟨7886,23310619⟩,⟨9271,24138398⟩,⟨10656,25010538⟩,⟨12503,26230778⟩,⟨13012,26240362⟩,⟨13691,26314560⟩,⟨14369,26449294⟩,⟨15275,26709951⟩,⟨15953,26956796⟩,⟨16859,27345629⟩,⟨17764,27791935⟩,⟨18971,28462865⟩,⟨19649,28872278⟩,⟨20555,29450914⟩,⟨21460,30060731⟩,⟨22667,30916894⟩,⟨23572,31586818⟩,⟨24779,32512566⟩,⟨25986,33470437⟩,⟨27596,34790758⟩,⟨29180,36130058⟩,⟨31292,37967304⟩,⟨33404,39853063⟩,⟨34610,40948178⟩,⟨36220,42428031⟩,⟨38332,44396276⟩,⟨41148,47060564⟩,⟨43964,49762386⟩,⟨45573,51320292⟩,⟨47720,53412903⟩,⟨49772,55425917⟩,⟨50594,56272793⟩,⟨54428,60279025⟩,⟨61820,68009004⟩,⟨71678,78326047⟩,⟨81535,88648199⟩,⟨94678,102417499⟩]
theorem card_Shore7x19p2q6k1 : StreamCard 19 7 2 6 165000 81153 20404 781672 2354 30661808974880648052768 := by
  have hp : pageMix 19 7 165000 81153 781672 2354 2607 21102672 ns_Shore7x19p2q6k1=true := by decide +kernel
  refine streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p2q6k1_0 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 0 0 :=
  shoreAgree (xs:=[⟨160647,2474,2790279,32309330706013690728,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_1 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 1 1 :=
  shoreAgree (xs:=[⟨160615,2472,2790279,32318314239134054052,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_2 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 2 2 :=
  shoreAgree (xs:=[⟨160583,2470,2790279,32327325746176430952,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_3 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 3 3 :=
  shoreAgree (xs:=[⟨160551,2468,2790279,32336337726021824208,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_4 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 4 4 :=
  shoreAgree (xs:=[⟨160519,2466,2790279,32345350925670053256,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_5 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 5 5 :=
  shoreAgree (xs:=[⟨160488,2464,2790279,32354865621364775221,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_6 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 6 6 :=
  shoreAgree (xs:=[⟨160456,2462,2790279,32363880513677732069,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_7 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2790280 7 7 :=
  shoreAgree (xs:=[⟨160440,2461,2790279,32372930460888650814,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_8 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2790280 2840280 0 7 :=
  shoreAgree (xs:=[⟨161308,2472,2840279,32730733302109594628,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p2q6k1 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30661808974880648052768 2780280 2840280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k1_0 pass_Shore7x19p2q6k1_1) (CoverF.stack pass_Shore7x19p2q6k1_2 pass_Shore7x19p2q6k1_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k1_4 pass_Shore7x19p2q6k1_5) (CoverF.stack pass_Shore7x19p2q6k1_6 pass_Shore7x19p2q6k1_7))) pass_Shore7x19p2q6k1_8)
end Aster71.Bevel
end UnitShore7x19p2q6

section UnitShoreWest
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Aster71.Swell
open Bevel
theorem lane7_19 : ShorePlan 19 7 := by
  intro r f q hr hb hq hu hf hp he
  refine ShoreLane.join ?_ (ShoreLane.lift (BrookLane.lift (RillLane.plain card_Rill7x19p0k0 edge_Rill7x19p0k0)))
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact (ShoreLane.join (ShoreLane.line card_Shore7x19p1q7k0 edge_Shore7x19p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x19p1q7k1 edge_Shore7x19p1q7k1 (by omega) (by decide +kernel) (by omega)))
  · by_cases hsmall : q≤6
    · exact (ShoreLane.join (ShoreLane.short card_Shore7x19p2q6k0 edge_Shore7x19p2q6k0 (by omega)) (ShoreLane.short card_Shore7x19p2q6k1 edge_Shore7x19p2q6k1 (by omega)))
    have hbig : q=7 := by omega
    have heq : f=3 := by omega
    subst q f
    exact (ShoreLane.lift (BrookLane.join (BrookLane.join (BrookLane.both card_Brook7x19p2q7f3k0 edge_Brook7x19p2q7f3k0) (BrookLane.both card_Brook7x19p2q7f3k1 edge_Brook7x19p2q7f3k1)) (BrookLane.join (BrookLane.both card_Brook7x19p2q7f3k2 edge_Brook7x19p2q7f3k2) (BrookLane.join (BrookLane.both card_Brook7x19p2q7f3k3 edge_Brook7x19p2q7f3k3) (BrookLane.both card_Brook7x19p2q7f3k4 edge_Brook7x19p2q7f3k4)))))
end Aster71.Swell
end UnitShoreWest

section UnitFirOffer
-- TimberOffer

set_option autoImplicit false

section TimberOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := if b=9 then 212000000000000000 else 198000000000000000
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1049*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1049) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1049*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1049*k<y
  cap : y≤1049*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1049*timberBoth b u a w l*47253) (k+1) (y-1049*k) y (y/1049)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1049*timberBoth b u a w l*hazard u) (k+1) (y-1049*k) e (y/1049)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1049) (y'/1049)=blend θ y y'/1049 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1049*x) (y'-1049*x') = blend θ y y'-1049*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Aster71.Swell.Timber.Fir
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (1049*k<y ∧ y≤1049*l) &&
    cutTest (fuel b u) m n (1049*m*47253) (k+1) (y-1049*k) y y &&
    cutTest (fuel b u) m n (1049*m*hazard u) (k+1) (y-1049*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1049*m*47253) (k+1:ℚ) (y-1049*k) y (y/1049))
    (hd : Cut c m n (1049*m*t) (k+1:ℚ) (y-1049*k) e (y/1049)) :
    Slash c m n k (1049/max 47253 ((t:ℚ)*y/e)) (y/1049) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1049-k=(y-1049*k)/1049 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1049*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1049*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1049=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1049/κ,y/1049,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell.Timber.Fir
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ) :
    Deck.shared l k μ τ (timberPrice b u a w) (timberPrice b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*timberPrice b u a w ≤ 1000000*(timberBoth b u a w l:ℚ) := by
    unfold timberBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*timberPrice b u (b-1) (u-2) ≤ 1000000*x*(timberDrift b u l:ℚ) := by
    unfold timberDrift timberBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(timberBoth b u a w l:ℚ)+1000000*x*(timberDrift b u l:ℚ))/(x*τ) =
      1000000*((timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ+(timberBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell.Timber.Fir
end
end

noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Timber.Fir
end
end TimberOffer

section TimberTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1049*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1049/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1049/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1049*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1049*i) (2*i*e) j=true) :
    Turn c m n t i (j-1049*i) e (j/1049) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1049:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1049*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1049*k<y
  cap : y≤1049*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1049*timberBoth b u a w l*47253) (k+1) (y-1049*k) (2098*k) (y/1049)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1049*k) e (y/1049)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1049) (y'/1049)=blend θ y y'/1049 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1049*x) (y'-1049*x') = blend θ y y'-1049*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2098*x) (2098*x')=2098*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2098*x by positivity) (show 0<2098*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1049*k<y ∧ y≤1049*l) &&
    cutTest (fuel b u) m n (1049*m*47253) (k+1) (y-1049*k) (2098*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1049*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2098) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1049*k<y) (he : 0<e)
    (hc : Cut c m n (1049*m*47253) (k+1:ℚ) (y-1049*k) (2098*k) (y/1049))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1049*k) e (y/1049)) :
    SlashF c m n k (1049/max 47253 ((t:ℚ)*y/e)) (y/1049) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1049-k=(y-1049*k)/1049 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1049=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1049/κ,y/1049,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ) :
    Deck.sharpened l k μ τ (timberPrice b u a w) (timberPrice b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*timberPrice b u a w ≤ 1000000*(timberBoth b u a w l:ℚ) := by
    unfold timberBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*timberPrice b u (b-1) (u-2) ≤ 1000000*x*(timberDrift b u l:ℚ) := by
    unfold timberDrift timberBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(timberBoth b u a w l:ℚ)+1000000*x*(timberDrift b u l:ℚ))/(x*τ) =
      1000000*((timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ+(timberBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Aster71.Swell.Timber.Fir
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Timber.Fir
end
end TimberTurn

section TimberCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Aster71.Swell.Timber.Fir
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end Aster71.Swell.Timber.Fir
end
end TimberCard

noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset Contact Biv DoubleCut Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive hu ht hc'⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Aster71.Swell.Timber.Fir
end

noncomputable section
namespace Aster71.Swell.Timber.Fir
open Finset Contact Biv Clipped Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}

structure StreamCard (b u r v a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤min u v → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc'⟩⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)

end Aster71.Swell.Timber.Fir
end
end UnitFirOffer

section UnitFirSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Timber.Fir
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (timberX b u₁) (timberY u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((timberRate b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  have hv : 0 < timberY u₁ := by unfold timberY;omega
  have hs' : timberY u₁ < timberX b u₁ := by unfold timberX timberY;omega
  obtain ⟨B,hB⟩ := tile hv hs'
  have h₃ : pderiv 3 (pderiv 3 H)=0 := (split_linear htop).1.silent (by decide)
  have hm := hh.model hB.toRoom
  have hJ := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hJ
  have hcount : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card :=
      by exact_mod_cast (clear_price h g hn hx).1
    omega
  have hv' : 3 ≤ timberY u₁ := by unfold timberY;omega
  have hs : b-1 ≤ timberX b u₁ := le_max_right ..
  have hmax : timberX b u₁ ≤ 19 := by unfold timberX; omega
  have hcut := hJ.timber_surface g.properties g.rates hcount h.prime hr hh.vanishes he hB.speed
    hm.law hx'.1 hs hx'.2.2.1 hv' (by unfold timberY;omega) h₃ hs'.le hmax
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hcur : RateCap (B.chart E) (Ideal.span {H}) (clearSet H J I₀) J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    have hreg := fun z hz => Coast.simple_regular (hJ.aligned z hz) (hh.vanishes z hz) (he z hz) h₃
    have hsmall : (Coast.simple H g.d).Small B.S (timberX b u₁) := by
      rw [hB.speed.first]
      exact Coast.simple_small (WeightCap.of_total hm.law.ordinary) (after_one 3) hs hB.speed.ordinary
    have hind : (Coast.simple H g.d).Small B.T (timberY u₁) := by
      rw [hB.speed.second]
      exact Coast.simple_small hm.law.index (after_index 3) (by change u₁-3+1≤u₁-2;omega) (Nat.zero_le _)
    have hc := (Coast.simple H g.d).onCurve hreg hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
      hJ.inside hJ.inj hB.speed.pos hsmall hind hB.speed.horizontal hB.speed.vertical
    refine hc.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,Coast.simple,eval_X] using hJ.values
  have hy : (g.rate.c:ℚ)+1≤117790 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hcur' := hcur.mono (div_le_div_of_nonneg_right (by linarith : (g.rate.c:ℚ)≤117790) (by positivity))
  have h₂ : 0<∑ _z∈clearSet H J I₀,(1:ℕ) := by simpa using card_pos.mpr hh.nonempty
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((89000:ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) :=
    ⟨h.prime,hB.toStandard,fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz,
      h₂,hcut,hcur',by positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((timberRate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [timberRate,Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1049) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell.Timber.Fir
end
end
end UnitFirSelect

section UnitCedarLane
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}



open Bevel.Tilt Bevel.Tilt.Four
def CedarLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ p l d c v t, ∃ x : Bevel.Window,
    r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v ∧ Cedar.Page b u f v a w z₀ p l d c ∧
    x.quad Hemlock.empty b u t a w z₀ p (2*z₀) f l d c=true ∧
    x.lower≤L ∧ L≤x.upper ∧ g≤t ∧ (t=g ∨ t=u ∧ x.trim=0)) ∨
  (  (∃ a w z₀ l d c, ((PoleShape r f q ∧ Wind b u r q a w z₀ l d c) ∨
     (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.Fir.fuel b u) ∧ r≤1 ∧ Timber.Fir.StreamCard b u r q a w z₀ l d c) ∧
     FundsBF b u a w z₀ w r u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h)

def CedarPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f → 3*r≤q →
    CedarLane b u r f q (131071*b) ((b+u)*178324+1)

theorem CedarLane.wind (hc : Wind b u r q a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u)
    (hh' : PoleShape r f q) : CedarLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inr (.inl ⟨a,w,z₀,l,d,c,.inl ⟨hh',hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩)

theorem CedarLane.line (hc : Timber.Fir.StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v)
    (ht : b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.Fir.fuel b u) (hr' : r≤1) :
    CedarLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : Timber.Fir.StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inr (.inl ⟨a,w,z₀,l,d,c,.inr ⟨ht,hr',hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩)

theorem CedarLane.card (hc : Cedar.Page b u f v a w z₀ p l d c)
    (hx : Hemlock.Block b u a w z₀ p f l d c i j) (h : r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v) :
    CedarLane b u r f q i j := by
  intro h₀ L g hh hd hl hr hg
  obtain ⟨t,x,hm⟩ := hx L g hl hr hg
  exact .inl ⟨a,w,z₀,p,l,d,c,v,t,x,h.1,h.2.1,h.2.2.1,h.2.2.2,hc,hm⟩
theorem CedarLane.join (p : CedarLane b u r f q i j) (h : CedarLane b u r f q j i') :
    CedarLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltCedar (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₅ : Raw.index H≠5)
    (hextra : Cedar.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hp : CedarPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hsix := widthSix _ hh.full.prime.ne_zero
  rw [base_top] at hsix
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 hsix D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,p,l,d₀,c,v,t,x,hz,hu₇,h₆,hv,page,hwin,hlo,hhi,hg,he⟩|hchoose
  · have hpair : Bevel.topPair H = DoubleCut.topPair H := rfl
    have ht₄ := hemlockTag hz hu₇
    obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.quad_sound hwin τ.short hlo hhi hd'
    have hpay := Bevel.Window.licensed hguard hhi (h:=D.natDegree) (μ:=μ) (fun _ => Nat.zero_le _)
    let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
    have hA : A.allows (toE H) := by
      unfold FourthMotion.FrameBounds.allows
      dsimp only [A]
      rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
    have ho := FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀ t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card ≤ _ at ho
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄] at ho
    obtain ⟨r,hc,hval⟩ := page.supply _ h₆ hv ho
    have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
        (Banner.width (toE H)) t*r t ≤ c := by
      simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
        SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact hc
    have hs' : topSlope H≤H.totalDegree+t := by omega
    have hs₁ : topSlope H = H.totalDegree+t ∨
        a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+t) := by
      rcases he with he|⟨he,hz'⟩
      · exact .inl (by omega)
      have := plan.meter.size
      have := plan.meter.width
      exact .inr (by omega)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive
      hz hpair ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
      (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
    have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
      funext i
      simp [payAt,Sprig.supplement]
    rw [hoff] at hy
    exact Cedar.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (FourthMotion.ordinary hroof) page.toBasics (hval n hn) τ.short hstep
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoose with ⟨a,w,z₀,l,d₀,c,⟨hshape,p⟩|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have hh₀ := leadingPole (toE H) hh.full.prime.ne_zero (by
      rw [DoubleCut.base_pair,DoubleCut.base_top];exact hshape)
    exact rejectWillow hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh₀ h₅ hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.Fir.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end Hemlock
end UnitCedarLane

section UnitPearOffer
-- PearOffer

set_option autoImplicit false

section PearOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := 220800000000000000
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1049*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1049) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1049*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1049*k<y
  cap : y≤1049*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1049*both b u a w l*47253) (k+1) (y-1049*k) y (y/1049)
  bend : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1049*both b u a w l*hazard u) (k+1) (y-1049*k) e (y/1049)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1049) (y'/1049)=blend θ y y'/1049 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1049*x) (y'-1049*x') = blend θ y y'-1049*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Aster71.Swell.Pear
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1049*k<y ∧ y≤1049*l) &&
    cutTest (fuel b u) m n (1049*m*47253) (k+1) (y-1049*k) y y &&
    cutTest (fuel b u) m n (1049*m*hazard u) (k+1) (y-1049*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1049*m*47253) (k+1:ℚ) (y-1049*k) y (y/1049))
    (hd : Cut c m n (1049*m*t) (k+1:ℚ) (y-1049*k) e (y/1049)) :
    Slash c m n k (1049/max 47253 ((t:ℚ)*y/e)) (y/1049) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1049-k=(y-1049*k)/1049 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1049*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1049*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1049=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1049/κ,y/1049,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell.Pear
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell.Pear
end
end

noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Pear
end
end PearOffer

section PearTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1049*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1049/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1049/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1049*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1049*i) (2*i*e) j=true) :
    Turn c m n t i (j-1049*i) e (j/1049) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1049:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1049*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1049*k<y
  cap : y≤1049*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1049*both b u a w l*47253) (k+1) (y-1049*k) (2098*k) (y/1049)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-1049*k) e (y/1049)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1049) (y'/1049)=blend θ y y'/1049 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1049*x) (y'-1049*x') = blend θ y y'-1049*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2098*x) (2098*x')=2098*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2098*x by positivity) (show 0<2098*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 1049*k<y ∧ y≤1049*l) &&
    cutTest (fuel b u) m n (1049*m*47253) (k+1) (y-1049*k) (2098*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1049*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2098) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1049*k<y) (he : 0<e)
    (hc : Cut c m n (1049*m*47253) (k+1:ℚ) (y-1049*k) (2098*k) (y/1049))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1049*k) e (y/1049)) :
    SlashF c m n k (1049/max 47253 ((t:ℚ)*y/e)) (y/1049) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1049-k=(y-1049*k)/1049 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47253≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1049=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47253 ((hazard u:ℚ)*y/e)
  have hk : 47253≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1049/κ,y/1049,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*x*(drift b u l:ℚ))/(x*τ) =
      1000000*((both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (both b u a w l:ℚ)/(x*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Aster71.Swell.Pear
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Aster71.Swell.Pear
end
end PearTurn

section PearCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Aster71.Swell.Pear
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Pear
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end Aster71.Swell.Pear
end
end PearCard

noncomputable section
namespace Aster71.Swell.Pear
open Finset Contact Biv DoubleCut Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive hu ht hc'⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Aster71.Swell.Pear
end

noncomputable section
namespace Aster71.Swell.Pear
open Finset Contact Biv Clipped Koala73.Geometry.Halyard71
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}

structure StreamCard (b u r v a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤min u v → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc'⟩⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)

end Aster71.Swell.Pear
end
end UnitPearOffer

section UnitPearSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Pear
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117790/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1049) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell.Pear
end
end
end UnitPearSelect

section UnitPearLane
section BrookProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


def PearLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1049 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ l d c, (Pear.StreamCard b u r q a w z₀ l d c ∨
     (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) ∧ r≤1 ∧ Timber.StreamCard b u r q a w z₀ l d c) ∧
     FundsBF b u a w z₀ w r u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Pear.Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h

def PearPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f →
    PearLane b u r f q (131071*b) ((b+u)*178324+1)

theorem PearLane.short (hc : Pear.StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v) :
    PearLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : Pear.StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inl ⟨a,w,z₀,l,d,c,.inl hk,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem PearLane.line (hc : Timber.StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v)
    (ht : b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) (hr' : r≤1) :
    PearLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  have hk : Timber.StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inl ⟨a,w,z₀,l,d,c,.inr ⟨ht,hr',hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩

theorem PearLane.both (hc : Pear.Brook b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u) :
    PearLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inr ⟨a,w,z₀,p,r,f,l,d,c,.inr ⟨⟨rfl,rfl,hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩⟩

theorem PearLane.lift (t : RillLane b u r i j) : PearLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  obtain ⟨a,w,z₀,t,l,d,c,hc,hx⟩ := t h L g hh hd hl hr hg
  refine .inr ⟨a,w,z₀,w,t,u,l,d,c,.inl ⟨?_,hx⟩⟩
  rcases hc with ⟨rfl,rfl,hc⟩|⟨rfl,hc⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl,hc⟩
  exact .inr ⟨rfl,rfl,rfl,hc.toBasics,fun i hi hj => hc.supply i hi (le_min_iff.mp hj).1⟩

theorem PearLane.join (p : PearLane b u r f q i j) (h : PearLane b u r f q j i') :
    PearLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltPear (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hextra : Pear.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hp : PearPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132120 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le hL) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,l,d₀,c,p|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact Pear.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact Pear.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end BrookProof
end UnitPearLane

section UnitShore7x18p1q7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Shore7x18p1q7k0 : List Node := [⟨1941,12162897⟩,⟨2537,12360496⟩,⟨3133,12624735⟩,⟨3928,13034888⟩,⟨4523,13370334⟩,⟨5318,13846227⟩,⟨6113,14347563⟩,⟨7173,15048772⟩,⟨7673,15072423⟩,⟨8341,15198646⟩,⟨9009,15410952⟩,⟨9390,15563539⟩,⟨9900,15797945⟩,⟨10568,16149460⟩,⟨11459,16682598⟩,⟨12350,17274531⟩,⟨13538,18135005⟩,⟨14790,19109901⟩,⟨15505,19691543⟩,⟨16460,20491578⟩,⟨17175,21105459⟩,⟨18130,21942383⟩,⟨19084,22795129⟩,⟨20358,23955817⟩,⟨22028,25508437⟩,⟨22982,26408524⟩,⟨24255,27622048⟩,⟨26482,29773449⟩,⟨27755,31016673⟩,⟨29453,32687461⟩,⟨31331,34549412⟩,⟨33837,37052814⟩,⟨36342,39572612⟩,⟨39683,42954681⟩,⟨42188,45503283⟩,⟨45529,48916053⟩,⟨48869,52340421⟩,⟨53324,56923474⟩,⟨54623,58265774⟩,⟨57871,61671852⟩,⟨69563,73933758⟩,⟨85153,90284993⟩]
theorem card_Shore7x18p1q7k0 : Timber.StreamCard 18 7 1 7 165000 72989 21167 1014415 2458 20761998384001284473318 := by
  have hp : Timber.pageMix 18 7 165000 72989 1014415 2458 1495 12101273 ns_Shore7x18p1q7k0=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x18p1q7k0_0 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 0 0 :=
  shoreAgree (xs:=[⟨156368,2505,2450659,24220043101279957617,28719⟩,⟨156584,2458,2514096,24554452874363856457,28719⟩,⟨156709,2458,2523159,24602465603793247947,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_1 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 1 1 :=
  shoreAgree (xs:=[⟨156467,2503,2459721,24276045140768946610,28719⟩,⟨156709,2458,2523159,24610322623879821906,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_2 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 2 2 :=
  shoreAgree (xs:=[⟨156411,2499,2459721,24283330228739319682,28719⟩,⟨156709,2458,2523159,24618179724978553623,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_3 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 3 3 :=
  shoreAgree (xs:=[⟨156510,2497,2468784,24339450831966940359,28719⟩,⟨156709,2458,2523159,24626037893636269007,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_4 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 4 4 :=
  shoreAgree (xs:=[⟨156467,2494,2468784,24346617970020264969,28719⟩,⟨156709,2458,2523159,24633896143111261015,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_5 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 5 5 :=
  shoreAgree (xs:=[⟨156693,2492,2486909,24451826259877108636,28719⟩,⟨156709,2458,2523159,24641755460259577015,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_6 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 6 6 :=
  shoreAgree (xs:=[⟨156932,2491,2505034,24557146624372261596,28719⟩,⟨156709,2458,2523159,24649614858236427095,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_7 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2523160 7 7 :=
  shoreAgree (xs:=[⟨156889,2488,2505034,24564508386648656834,28719⟩,⟨156709,2458,2523159,24657475324000956635,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_8 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2523160 2648160 0 7 :=
  shoreAgree (xs:=[⟨157194,2458,2558315,24856501253790811802,0⟩,⟨157814,2458,2603237,25098328190438301472,0⟩,⟨158433,2458,2648159,25340874410651327339,0⟩]) (by decide +kernel)

theorem edge_Shore7x18p1q7k0 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20761998384001284473318 2359278 2648160 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k0_0 pass_Shore7x18p1q7k0_1) (CoverF.stack pass_Shore7x18p1q7k0_2 pass_Shore7x18p1q7k0_3)) (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k0_4 pass_Shore7x18p1q7k0_5) (CoverF.stack pass_Shore7x18p1q7k0_6 pass_Shore7x18p1q7k0_7))) pass_Shore7x18p1q7k0_8)
private def ns_Shore7x18p1q7k1 : List Node := [⟨1979,12404559⟩,⟨2587,12606083⟩,⟨3195,12875648⟩,⟨4006,13294095⟩,⟨4613,13636345⟩,⟨5424,14121874⟩,⟨6234,14632714⟩,⟨7316,15348534⟩,⟨7863,15376925⟩,⟨8593,15524195⟩,⟨9322,15768960⟩,⟨9739,15944400⟩,⟨10296,16212289⟩,⟨11025,16611881⟩,⟨11999,17216006⟩,⟨12972,17883061⟩,⟨14270,18849123⟩,⟨15638,19939404⟩,⟨16420,20588836⟩,⟨17463,21479186⟩,⟨18244,22161351⟩,⟨19287,23089909⟩,⟨20330,24035674⟩,⟨21721,25319435⟩,⟨23545,27034573⟩,⟨24588,28028683⟩,⟨25979,29367101⟩,⟨28412,31736812⟩,⟨29802,33104145⟩,⟨31657,34941410⟩,⟨34393,37672792⟩,⟨35957,39243696⟩,⟨38043,41347882⟩,⟨41692,45049024⟩,⟨43777,47173345⟩,⟨46559,50016617⟩,⟨49296,52822198⟩,⟨52946,56574240⟩,⟨53630,57278529⟩,⟨57737,61583671⟩,⟨72640,77212871⟩,⟨92512,98055299⟩]
theorem card_Shore7x18p1q7k1 : Timber.StreamCard 18 7 1 7 165000 79296 22996 989697 2428 26871617121712687982356 := by
  have hp : Timber.pageMix 18 7 165000 79296 989697 2428 1524 12341848 ns_Shore7x18p1q7k1=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x18p1q7k1_0 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 0 0 :=
  shoreAgree (xs:=[⟨158571,2458,2658159,30112675237965958976,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_1 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 1 1 :=
  shoreAgree (xs:=[⟨158556,2457,2658159,30120760569542549251,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_2 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 2 2 :=
  shoreAgree (xs:=[⟨158525,2455,2658159,30128379627195089966,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_3 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 3 3 :=
  shoreAgree (xs:=[⟨158495,2453,2658159,30136466507631531599,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_4 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 4 4 :=
  shoreAgree (xs:=[⟨158465,2451,2658159,30144553814004669477,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_5 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 5 5 :=
  shoreAgree (xs:=[⟨158434,2449,2658159,30152174153102901036,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_6 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 6 6 :=
  shoreAgree (xs:=[⟨158404,2447,2658159,30160302220567698671,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_7 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2658160 7 7 :=
  shoreAgree (xs:=[⟨158389,2446,2658159,30168352289678243820,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_8 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2658160 2708160 0 7 :=
  shoreAgree (xs:=[⟨159245,2457,2708159,30502012531267666494,0⟩]) (by decide +kernel)

theorem edge_Shore7x18p1q7k1 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26871617121712687982356 2648160 2708160 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k1_0 pass_Shore7x18p1q7k1_1) (CoverF.stack pass_Shore7x18p1q7k1_2 pass_Shore7x18p1q7k1_3)) (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k1_4 pass_Shore7x18p1q7k1_5) (CoverF.stack pass_Shore7x18p1q7k1_6 pass_Shore7x18p1q7k1_7))) pass_Shore7x18p1q7k1_8)
end Aster71.Bevel
end UnitShore7x18p1q7
