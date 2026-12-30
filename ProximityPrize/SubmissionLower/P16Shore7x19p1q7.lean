import ProximityPrize.SubmissionLower.P16Brook8x19p1q7f0
import ProximityPrize.SubmissionLower.P16Ced7x9p3
set_option Elab.async false
set_option linter.all false

section
section UnitShore7x19p1q7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Shore7x19p1q7k0 : List Node := [⟨1988,12327760⟩,⟨2599,12526448⟩,⟨3209,12791659⟩,⟨4023,13203380⟩,⟨4633,13540496⟩,⟨5447,14018088⟩,⟨6261,14521135⟩,⟨7347,15225079⟩,⟨7412,15268720⟩,⟨7861,15285349⟩,⟨8547,15402848⟩,⟨9232,15608401⟩,⟨9624,15758424⟩,⟨10147,15989497⟩,⟨10832,16337676⟩,⟨11747,16868687⟩,⟨12662,17460025⟩,⟨13882,18321535⟩,⟨15167,19298685⟩,⟨15902,19883143⟩,⟨16882,20686141⟩,⟨17617,21303676⟩,⟨18597,22144448⟩,⟨19577,23002328⟩,⟨20884,24168870⟩,⟨22598,25730542⟩,⟨23578,26636908⟩,⟨24885,27858468⟩,⟨27171,30024139⟩,⟨28477,31275132⟩,⟨30220,32957510⟩,⟨32149,34833804⟩,⟨34721,37354778⟩,⟨37293,39893548⟩,⟨40723,43301055⟩,⟨44152,46727144⟩,⟨46111,48691576⟩,⟨48725,51319533⟩,⟨53012,55643240⟩,⟨53502,56138378⟩,⟨54727,57380773⟩,⟨68731,71800594⟩,⟨87404,91030269⟩]
theorem card_Shore7x19p1q7k0 : Timber.StreamCard 19 7 1 7 165000 74918 21726 1000840 2420 22728727341834129735805 := by
  have hp : Timber.pageMix 19 7 165000 74918 1000840 2420 1531 12265861 ns_Shore7x19p1q7k0=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p1q7k0_0 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 0 0 :=
  shoreAgree (xs:=[⟨156858,2461,2530279,26005266676420715125,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_1 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 1 1 :=
  shoreAgree (xs:=[⟨156815,2458,2530279,26014818049114182901,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_2 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 2 2 :=
  shoreAgree (xs:=[⟨156757,2454,2530279,26024002832689374835,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_3 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 3 3 :=
  shoreAgree (xs:=[⟨156713,2451,2530279,26033141419282259937,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_4 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 4 4 :=
  shoreAgree (xs:=[⟨156656,2447,2530279,26042750400088427805,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_5 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 5 5 :=
  shoreAgree (xs:=[⟨156789,2445,2530279,26118485324948678005,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_6 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 6 6 :=
  shoreAgree (xs:=[⟨157067,2444,2530279,26248271988389193525,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_7 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2530280 7 7 :=
  shoreAgree (xs:=[⟨157345,2443,2530279,26378663866717608073,30338⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k0_8 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2530280 2780280 0 7 :=
  shoreAgree (xs:=[⟨158353,2460,2639654,26705599197091353705,0⟩,⟨159421,2420,2762701,27406488521551985581,0⟩,⟨159660,2420,2780279,27507616503040401118,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p1q7k0 : CoverF 19 7 165000 74918 21726 74918 1 7 1000840 2420 22728727341834129735805 2490349 2780280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k0_0 pass_Shore7x19p1q7k0_1) (CoverF.stack pass_Shore7x19p1q7k0_2 pass_Shore7x19p1q7k0_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k0_4 pass_Shore7x19p1q7k0_5) (CoverF.stack pass_Shore7x19p1q7k0_6 pass_Shore7x19p1q7k0_7))) pass_Shore7x19p1q7k0_8)
private def ns_Shore7x19p1q7k1 : List Node := [⟨2026,12566387⟩,⟨2649,12768941⟩,⟨3271,13039385⟩,⟨4101,13459248⟩,⟨4723,13803041⟩,⟨5553,14290086⟩,⟨6383,14803087⟩,⟨7490,15520727⟩,⟨7556,15565360⟩,⟨8050,15585498⟩,⟨8797,15722572⟩,⟨9544,15959642⟩,⟨10540,16394493⟩,⟨11287,16789988⟩,⟨12283,17389058⟩,⟨13279,18053092⟩,⟨14607,19016360⟩,⟨16007,20105598⟩,⟨16807,20754794⟩,⟨17874,21645358⟩,⟨18674,22328917⟩,⟨19741,23258565⟩,⟨20808,24205806⟩,⟨22232,25492947⟩,⟨24099,27213025⟩,⟨25166,28209724⟩,⟨26589,29551873⟩,⟨29079,31929753⟩,⟨30502,33302491⟩,⟨32400,35146260⟩,⟨33800,36514319⟩,⟨35667,38347818⟩,⟨37534,40190279⟩,⟨40025,42660310⟩,⟨41892,44519097⟩,⟨44382,47006595⟩,⟨46872,49502334⟩,⟨50193,52841683⟩,⟨52527,55194753⟩,⟨52916,55587370⟩,⟨56548,59315687⟩,⟨72889,76141841⟩,⟨94678,98580556⟩]
theorem card_Shore7x19p1q7k1 : Timber.StreamCard 19 7 1 7 165000 81153 23534 976452 2377 29208561042082810377023 := by
  have hp : Timber.pageMix 19 7 165000 81153 976452 2377 1560 12503403 ns_Shore7x19p1q7k1=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p1q7k1_0 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 0 0 :=
  shoreAgree (xs:=[⟨161037,2498,2790279,32536252302231974097,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_1 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 1 1 :=
  shoreAgree (xs:=[⟨161005,2496,2790279,32544791600717274428,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_2 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 2 2 :=
  shoreAgree (xs:=[⟨160973,2494,2790279,32553332074640153788,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_3 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 3 3 :=
  shoreAgree (xs:=[⟨160957,2493,2790279,32561873024577446484,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_4 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 4 4 :=
  shoreAgree (xs:=[⟨160925,2491,2790279,32570415150108630036,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_5 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 5 5 :=
  shoreAgree (xs:=[⟨160893,2489,2790279,32578957751564647236,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_6 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 6 6 :=
  shoreAgree (xs:=[⟨160862,2487,2790279,32588004767620176067,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_7 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2790280 7 7 :=
  shoreAgree (xs:=[⟨160846,2486,2790279,32596549720695760772,25609⟩]) (by decide +kernel)

private theorem pass_Shore7x19p1q7k1_8 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2790280 2840280 0 7 :=
  shoreAgree (xs:=[⟨161721,2497,2840279,32958611111826861707,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p1q7k1 : CoverF 19 7 165000 81153 23534 81153 1 7 976452 2377 29208561042082810377023 2780280 2840280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k1_0 pass_Shore7x19p1q7k1_1) (CoverF.stack pass_Shore7x19p1q7k1_2 pass_Shore7x19p1q7k1_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p1q7k1_4 pass_Shore7x19p1q7k1_5) (CoverF.stack pass_Shore7x19p1q7k1_6 pass_Shore7x19p1q7k1_7))) pass_Shore7x19p1q7k1_8)
end Pine71.Bevel
end UnitShore7x19p1q7

section UnitShore7x19p2q6
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Shore7x19p2q6k0 : List Node := [⟨3287,20375143⟩,⟨4295,20702222⟩,⟨5303,21139511⟩,⟨6647,21817945⟩,⟨7655,22373989⟩,⟨8999,23161211⟩,⟨10343,23990504⟩,⟨12137,25151754⟩,⟨12245,25224700⟩,⟨12605,25225800⟩,⟨13229,25278680⟩,⟨13853,25385085⟩,⟨14685,25598457⟩,⟨15309,25804839⟩,⟨16141,26133064⟩,⟨16973,26513736⟩,⟨18083,27090713⟩,⟨18707,27444982⟩,⟨19539,27946413⟩,⟨20371,28477315⟩,⟨21481,29225531⟩,⟨22312,29811811⟩,⟨23422,30625244⟩,⟨24532,31468995⟩,⟨26012,32634381⟩,⟨27467,33818375⟩,⟨29409,35447897⟩,⟨31350,37123140⟩,⟨32460,38098826⟩,⟨33940,39417033⟩,⟨35881,41171971⟩,⟨38470,43551644⟩,⟨41059,45967941⟩,⟨42538,47362117⟩,⟨44512,49236427⟩,⟨47154,51766038⟩,⟨50678,55171528⟩,⟨51001,55485231⟩,⟨52943,57433997⟩,⟨58768,63416089⟩,⟨66535,71397707⟩,⟨75596,80714159⟩,⟨87679,93143362⟩]
theorem card_Shore7x19p2q6k0 : StreamCard 19 7 2 6 165000 75154 17440 783489 2383 23641855206355377354015 := by
  have hp : pageMix 19 7 165000 75154 783489 2383 2531 20272899 ns_Shore7x19p2q6k0=true := by decide +kernel
  refine streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p2q6k0_0 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 0 0 :=
  shoreAgree (xs:=[⟨157077,2429,2580279,26054460983631046169,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_1 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 1 1 :=
  shoreAgree (xs:=[⟨157018,2425,2580279,26063332034971208360,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_2 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 2 2 :=
  shoreAgree (xs:=[⟨156974,2422,2580279,26072366096341818802,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_3 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 3 3 :=
  shoreAgree (xs:=[⟨156929,2419,2580279,26080995231221508331,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_4 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 4 4 :=
  shoreAgree (xs:=[⟨156885,2416,2580279,26090107462449019763,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_5 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 5 5 :=
  shoreAgree (xs:=[⟨156841,2413,2580279,26099218828174719517,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_6 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 6 6 :=
  shoreAgree (xs:=[⟨156864,2410,2580279,26135749775929601261,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_7 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2580280 7 7 :=
  shoreAgree (xs:=[⟨156978,2408,2580279,26203952110338280518,29571⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k0_8 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2580280 2780280 0 7 :=
  shoreAgree (xs:=[⟨158023,2424,2655279,26549903944622022748,0⟩,⟨158864,2383,2764654,27159046443951892890,0⟩,⟨159073,2383,2780279,27247015639832924807,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p2q6k0 : CoverF 19 7 165000 75154 17440 75154 2 7 783489 2383 23641855206355377354015 2490349 2780280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k0_0 pass_Shore7x19p2q6k0_1) (CoverF.stack pass_Shore7x19p2q6k0_2 pass_Shore7x19p2q6k0_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k0_4 pass_Shore7x19p2q6k0_5) (CoverF.stack pass_Shore7x19p2q6k0_6 pass_Shore7x19p2q6k0_7))) pass_Shore7x19p2q6k0_8)
private def ns_Shore7x19p2q6k1 : List Node := [⟨3385,20988422⟩,⟨3830,21113623⟩,⟨4424,21325512⟩,⟨5462,21775849⟩,⟨6848,22475590⟩,⟨7886,23048286⟩,⟨9271,23859652⟩,⟨10656,24714378⟩,⟨12503,25910091⟩,⟨12614,25984840⟩,⟨13012,25987391⟩,⟨13691,26049257⟩,⟨14369,26171599⟩,⟨15275,26415597⟩,⟨15953,26649913⟩,⟨16859,27021934⟩,⟨17764,27451383⟩,⟨18971,28099751⟩,⟨19649,28496457⟩,⟨20555,29058085⟩,⟨21460,29650883⟩,⟨22667,30484311⟩,⟨23572,31137167⟩,⟨24779,32040128⟩,⟨25986,32975190⟩,⟨27596,34265059⟩,⟨29180,35574376⟩,⟨31292,37371616⟩,⟨33404,39217347⟩,⟨34610,40289597⟩,⟨36220,41738918⟩,⟨38332,43667100⟩,⟨41148,46277957⟩,⟨43964,48926336⟩,⟨45573,50453701⟩,⟨47720,52505555⟩,⟨49772,54479613⟩,⟨50594,55273596⟩,⟨54428,59187222⟩,⟨61820,66777192⟩,⟨71678,76907367⟩,⟨81535,87042559⟩,⟨94678,100562464⟩]
theorem card_Shore7x19p2q6k1 : StreamCard 19 7 2 6 165000 81153 20404 781672 2354 30172405205828855624245 := by
  have hp : pageMix 19 7 165000 81153 781672 2354 2607 20883320 ns_Shore7x19p2q6k1=true := by decide +kernel
  refine streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x19p2q6k1_0 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 0 0 :=
  shoreAgree (xs:=[⟨160655,2474,2790279,32313397295289364247,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_1 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 1 1 :=
  shoreAgree (xs:=[⟨160623,2472,2790279,32322410570027846432,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_2 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 2 2 :=
  shoreAgree (xs:=[⟨160591,2470,2790279,32331425064753748982,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_3 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 3 3 :=
  shoreAgree (xs:=[⟨160559,2468,2790279,32340440032625154680,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_4 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 4 4 :=
  shoreAgree (xs:=[⟨160527,2466,2790279,32349456220641909134,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_5 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 5 5 :=
  shoreAgree (xs:=[⟨160496,2464,2790279,32358973932745497109,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_6 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 6 6 :=
  shoreAgree (xs:=[⟨160464,2462,2790279,32367991814112083813,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_7 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2790280 7 7 :=
  shoreAgree (xs:=[⟨160448,2461,2790279,32377010915903743573,26175⟩]) (by decide +kernel)

private theorem pass_Shore7x19p2q6k1_8 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2790280 2840280 0 7 :=
  shoreAgree (xs:=[⟨161316,2472,2840279,32734866722897799860,0⟩]) (by decide +kernel)

theorem edge_Shore7x19p2q6k1 : CoverF 19 7 165000 81153 20404 81153 2 7 781672 2354 30172405205828855624245 2780280 2840280 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k1_0 pass_Shore7x19p2q6k1_1) (CoverF.stack pass_Shore7x19p2q6k1_2 pass_Shore7x19p2q6k1_3)) (CoverF.stack (CoverF.stack pass_Shore7x19p2q6k1_4 pass_Shore7x19p2q6k1_5) (CoverF.stack pass_Shore7x19p2q6k1_6 pass_Shore7x19p2q6k1_7))) pass_Shore7x19p2q6k1_8)
end Pine71.Bevel
end UnitShore7x19p2q6

section UnitShoreWest
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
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
end Pine71.Swell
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
namespace Pine71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := if b=9 then 212000000000000000 else 198000000000000000
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1030*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1030) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1030*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*47244) (k+1) (y-1030*k) y (y/1030)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*hazard u) (k+1) (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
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

end Pine71.Swell.Timber.Fir
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) y y &&
    cutTest (fuel b u) m n (1030*m*hazard u) (k+1) (y-1030*k) e y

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
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) y (y/1030))
    (hd : Cut c m n (1030*m*t) (k+1:ℚ) (y-1030*k) e (y/1030)) :
    Slash c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Timber.Fir
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber.Fir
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

end Pine71.Swell.Timber.Fir
end
end

noncomputable section
namespace Pine71.Swell.Timber.Fir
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

end Pine71.Swell.Timber.Fir
end
end TimberOffer

section TimberTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber.Fir
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1030*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1030/2:ℚ)*t/(y*z))<c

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
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1030/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1030*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1030*i) (2*i*e) j=true) :
    Turn c m n t i (j-1030*i) e (j/1030) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1030:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1030*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*47244) (k+1) (y-1030*k) (2060*k) (y/1030)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2060*x) (2060*x')=2060*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2060*x by positivity) (show 0<2060*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) (2060*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1030*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2060) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1030*k<y) (he : 0<e)
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) (2060*k) (y/1030))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1030*k) e (y/1030)) :
    SlashF c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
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
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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


end Pine71.Swell.Timber.Fir
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber.Fir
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

end Pine71.Swell.Timber.Fir
end
end TimberTurn

section TimberCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber.Fir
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

end Pine71.Swell.Timber.Fir
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber.Fir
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

end Pine71.Swell.Timber.Fir
end
end TimberCard

noncomputable section
namespace Pine71.Swell.Timber.Fir
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Timber.Fir
end

noncomputable section
namespace Pine71.Swell.Timber.Fir
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Timber.Fir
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
namespace Pine71.Swell.Timber.Fir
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
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((88200:ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) :=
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
    (hd : d≤1030) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Timber.Fir
end
end
end UnitFirSelect

section UnitCedarLane
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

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
def Hemlock.discount : Stipend := ⟨fun M => M*178315, fun _ => 0⟩
def Hemlock.fullRate : Affine.Scheme := ((30,0,false),false)

def CedarLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u → ∀ high : Bool,
  (∃ a w z₀ p l d c v t, ∃ (x : Bevel.Window) (T : Stipend),
    r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v ∧
    (Cedar.Page b u f v a w z₀ p l d c ∨
      high=true ∧ f=3 ∧ Affine.Voucher Hemlock.fullRate b u f q a w z₀ p l d c) ∧
    (T=Hemlock.empty ∨ high=false ∧ T=Hemlock.discount) ∧
    x.quad T b u t a w z₀ p (2*z₀) f l d c=true ∧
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
  intro h L g hh hd hl hr hg high
  exact .inr (.inl ⟨a,w,z₀,l,d,c,.inl ⟨hh',hc⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩)

theorem CedarLane.line (hc : Timber.Fir.StreamCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hq : q≤v)
    (ht : b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.Fir.fuel b u) (hr' : r≤1) :
    CedarLane b u r f q i j := by
  intro h L g hh hd hl hr hg high
  have hk : Timber.Fir.StreamCard b u r q a w z₀ l d c := ⟨hc.toBasics,fun q' hh' ht' =>
    hc.supply q' hh' (ht'.trans (min_le_min le_rfl hq))⟩
  exact .inr (.inl ⟨a,w,z₀,l,d,c,.inr ⟨ht,hr',hk⟩,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩)

theorem CedarLane.card (hc : Cedar.Page b u f v a w z₀ p l d c)
    (hx : Hemlock.Block b u a w z₀ p f l d c i j) (h : r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v) :
    CedarLane b u r f q i j := by
  intro h₀ L g hh hd hl hr hg high
  obtain ⟨t,x,hm⟩ := hx L g hl hr hg
  exact .inl ⟨a,w,z₀,p,l,d,c,v,t,x,Hemlock.empty,h.1,h.2.1,h.2.2.1,h.2.2.2,.inl hc,.inl rfl,hm⟩
theorem CedarLane.join (p : CedarLane b u r f q i j) (h : CedarLane b u r f q j i') :
    CedarLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg high
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg high
  exact h h' L g hh hd he hr hg high

theorem Trace.haltCedar (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₅ : Raw.index H≠5)
    (hextra : Cedar.budget H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hp : CedarPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨high,hmarked,hmiss⟩ :
      ∃ high : Bool, (high=true → 250140000000000000 < (hits fam jets H).card) ∧
        (high=false → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0) := by
    by_cases h : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
    · exact ⟨false, by simp, fun _ => h⟩
    push Not at h
    refine ⟨true, fun _ => ?_, by simp⟩
    refine lt_of_lt_of_le (show 250140000000000000 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,h z hz⟩
  rcases hchoose high with ⟨a,w,z₀,p,l,d₀,c,v,t,x,T,hz,hu₇,h₆,hv,page,ht,hwin,hlo,hhi,hg,he⟩|hchoose
  · have hpair : Bevel.topPair H = DoubleCut.topPair H := rfl
    have ht₄ := hemlockTag hz hu₇
    obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.quad_sound hwin τ.short hlo hhi hd'
    have hbalance : T.met (altitude (131071+D.natDegree) H) D.natDegree μ := by
      rcases ht with rfl|⟨hno,rfl⟩
      · exact fun _ => Nat.zero_le _
      obtain ⟨z,hz,hz'⟩ := hmiss hno
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      intro M
      simpa only [Hemlock.discount,zero_mul,add_zero] using
        Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
          hs' hc hμ (fun e => hz' (read_zero.mpr e)) M
    have hpay := Bevel.Window.licensed hguard hhi hbalance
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
    have hdata : ∃ r : ℕ → ℕ,
        (∑ t ∈ range (w+1), FourthMotion.increment ⟨a,w,z₀,p,2*z₀⟩
          ⟨a-H.totalDegree,w-Raw.index H,z₀-2,p-DoubleCut.topPair H,2*z₀-4⟩ Banner.scale
          (Banner.width (toE H)) t * r t) ≤ c ∧
        ((Cedar.Basics H.totalDegree (Raw.index H) a w l d₀ ∧
          ∀ n≤w,Cedar.Mixed H.totalDegree (Raw.index H) a w l d₀ (Banner.width (toE H)) n (r n)) ∨
         (high=true ∧ DoubleCut.topPair H=3 ∧ Affine.Basics Hemlock.fullRate H.totalDegree (Raw.index H) a w l d₀ ∧
          ∀ n≤w,Affine.Mixed Hemlock.fullRate H.totalDegree (Raw.index H) a w l d₀ (Banner.width (toE H)) n (r n))) := by
      rcases page with page|⟨hhit,hthree,page⟩
      · obtain ⟨r,hc,hval⟩ := page.supply _ h₆ hv ho
        exact ⟨r,hc,.inl ⟨page.toBasics,hval⟩⟩
      have hne : DoubleCut.topPair H ≠ 2 := by omega
      obtain ⟨r,hc,hval⟩ := page.supply (by
        simpa only [Affine.orderV,Affine.shiftV,Affine.scaleV,if_neg hne] using ho)
      refine ⟨r,?_,.inr ⟨hhit,hthree,page.toBasics,hval⟩⟩
      simpa only [Affine.shiftV,Affine.scaleV,if_neg hne] using hc
    obtain ⟨r,hc,hcase⟩ := hdata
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
    rcases hcase with ⟨basic,hval⟩|⟨hhit,hthree,basic,hval⟩
    · exact Cedar.rejectB hh.full table hextra hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
        ρ h₀ (FourthMotion.ordinary hroof) basic (hval n hn) τ.short hstep
        (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
    obtain ⟨δ',hd⟩ := Deck.has_shift hφ hf table.d
    have hpath : Affine.Highway Hemlock.fullRate φ δ' table.d (toE H) jets (hits fam jets H)
        H.totalDegree (Raw.index H) := .inl ⟨rfl,rfl,hd⟩
    have hne : DoubleCut.topPair H ≠ 2 := by omega
    apply Affine.rejectDuo (σ:=Hemlock.fullRate) (r₂:=DoubleCut.topPair H) (z₀:=z₀) (p₀:=p)
      hh.full table (hmarked hhit) hh.band (hh.toAtom.short g.seed) hpath hφ hf
      ρ h₀ _ (fun h => (hne h).elim) basic (hval n hn) τ.short hstep
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
    simpa only [Affine.scaleV,if_neg hne] using hroof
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

end Pine71.Swell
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
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := 220800000000000000
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1030*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1030) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1030*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1030*both b u a w l*47244) (k+1) (y-1030*k) y (y/1030)
  bend : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1030*both b u a w l*hazard u) (k+1) (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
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

end Pine71.Swell.Pear
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) y y &&
    cutTest (fuel b u) m n (1030*m*hazard u) (k+1) (y-1030*k) e y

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
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) y (y/1030))
    (hd : Cut c m n (1030*m*t) (k+1:ℚ) (y-1030*k) e (y/1030)) :
    Slash c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Pear
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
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

end Pine71.Swell.Pear
end
end

noncomputable section
namespace Pine71.Swell.Pear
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

end Pine71.Swell.Pear
end
end PearOffer

section PearTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Pear
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1030*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1030/2:ℚ)*t/(y*z))<c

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
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1030/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1030*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1030*i) (2*i*e) j=true) :
    Turn c m n t i (j-1030*i) e (j/1030) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1030:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1030*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (both b u a w l) (drift b u l)
    (1030*both b u a w l*47244) (k+1) (y-1030*k) (2060*k) (y/1030)
  bend : Turn (fuel b u) (both b u a w l) (drift b u l)
    (both b u a w l*hazard u) k (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2060*x) (2060*x')=2060*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2060*x by positivity) (show 0<2060*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (0<k ∧ 1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) (2060*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1030*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2060) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1030*k<y) (he : 0<e)
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) (2060*k) (y/1030))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1030*k) e (y/1030)) :
    SlashF c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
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
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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


end Pine71.Swell.Pear
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Pear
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

end Pine71.Swell.Pear
end
end PearTurn

section PearCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Pear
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

end Pine71.Swell.Pear
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Pear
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

end Pine71.Swell.Pear
end
end PearCard

noncomputable section
namespace Pine71.Swell.Pear
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Pear
end

noncomputable section
namespace Pine71.Swell.Pear
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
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

end Pine71.Swell.Pear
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
namespace Pine71.Swell.Pear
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
    (hd : d≤1030) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Pear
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
namespace Pine71.Swell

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
  ∀ h L g, h≤1030 → (131071+h)*b≤L → i≤L → L<j → g≤u →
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
  have hd : d≤132102 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178315 := by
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
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178315 ≤ 178324)))) (by omega)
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

end Pine71.Swell
end
end BrookProof
end UnitPearLane

section UnitShore7x18p1q7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Shore7x18p1q7k0 : List Node := [⟨1941,12036147⟩,⟨2537,12229938⟩,⟨3133,12489051⟩,⟨3928,12891182⟩,⟨4523,13220018⟩,⟨5318,13686470⟩,⟨6113,14177791⟩,⟨7173,14864900⟩,⟨7237,14908220⟩,⟨7673,14923734⟩,⟨8341,15037721⟩,⟨9009,15237691⟩,⟨9390,15383206⟩,⟨9900,15608114⟩,⟨10568,15947144⟩,⟨11459,16463569⟩,⟨12350,17038739⟩,⟨13538,17876807⟩,⟨14790,18828046⟩,⟨15505,19396162⟩,⟨16460,20178119⟩,⟨17175,20778457⟩,⟨18130,21597285⟩,⟨19084,22431946⟩,⟨20358,23568476⟩,⟨22028,25089416⟩,⟨22982,25971401⟩,⟨24255,27160767⟩,⟨26482,29269897⟩,⟨27755,30488954⟩,⟨29453,32127503⟩,⟨31331,33953795⟩,⟨33837,36409609⟩,⟨36342,38881834⟩,⟨39683,42200449⟩,⟨42188,44701471⟩,⟨45529,48050781⟩,⟨48869,51411704⟩,⟨53324,55910129⟩,⟨54623,57224572⟩,⟨57871,60554821⟩,⟨69563,72594634⟩,⟨85153,88649707⟩]
theorem card_Shore7x18p1q7k0 : Timber.StreamCard 18 7 1 7 165000 72989 21167 1014415 2458 20409435775062718147686 := by
  have hp : Timber.pageMix 18 7 165000 72989 1014415 2458 1495 11975697 ns_Shore7x18p1q7k0=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x18p1q7k0_0 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 0 0 :=
  shoreAgree (xs:=[⟨156376,2505,2450659,24223071514621277003,28719⟩,⟨156592,2458,2514096,24557524328764014120,28719⟩,⟨156717,2458,2523159,24605539964505756016,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_1 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 1 1 :=
  shoreAgree (xs:=[⟨156475,2503,2459721,24279080450830943300,28719⟩,⟨156717,2458,2523159,24613400930550925029,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_2 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 2 2 :=
  shoreAgree (xs:=[⟨156419,2499,2459721,24286392178073954307,28719⟩,⟨156717,2458,2523159,24621261978020527412,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_3 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 3 3 :=
  shoreAgree (xs:=[⟨156518,2497,2468784,24342519689383941446,28719⟩,⟨156717,2458,2523159,24629124093461417790,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_4 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 4 4 :=
  shoreAgree (xs:=[⟨156475,2494,2468784,24349667881441332025,28719⟩,⟨156717,2458,2523159,24636986290131917836,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_5 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 5 5 :=
  shoreAgree (xs:=[⟨156700,2492,2486909,24454523072541553703,28719⟩,⟨156717,2458,2523159,24644849554888103636,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_6 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 6 6 :=
  shoreAgree (xs:=[⟨156940,2491,2505034,24560239108918809979,28719⟩,⟨156717,2458,2523159,24652712900885213996,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_7 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2523160 7 7 :=
  shoreAgree (xs:=[⟨156897,2488,2505034,24567598499465612166,28719⟩,⟨156717,2458,2523159,24660577315082423016,28719⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k0_8 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2523160 2648160 0 7 :=
  shoreAgree (xs:=[⟨157202,2458,2558315,24859614507868334347,0⟩,⟨157821,2458,2603237,25101064848216507710,0⟩,⟨158441,2458,2648159,25344016338204952230,0⟩]) (by decide +kernel)

theorem edge_Shore7x18p1q7k0 : CoverF 18 7 165000 72989 21167 72989 1 7 1014415 2458 20409435775062718147686 2359278 2648160 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k0_0 pass_Shore7x18p1q7k0_1) (CoverF.stack pass_Shore7x18p1q7k0_2 pass_Shore7x18p1q7k0_3)) (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k0_4 pass_Shore7x18p1q7k0_5) (CoverF.stack pass_Shore7x18p1q7k0_6 pass_Shore7x18p1q7k0_7))) pass_Shore7x18p1q7k0_8)
private def ns_Shore7x18p1q7k1 : List Node := [⟨1979,12275306⟩,⟨2587,12472947⟩,⟨3195,12737281⟩,⟨4006,13147543⟩,⟨4613,13483049⟩,⟨5424,13958945⟩,⟨6234,14459581⟩,⟨7316,15161007⟩,⟨7381,15204860⟩,⟨7863,15224612⟩,⟨8593,15358496⟩,⟨9322,15589782⟩,⟨9739,15757471⟩,⟨10296,16014974⟩,⟨11025,16400924⟩,⟨11999,16986759⟩,⟨12972,17635491⟩,⟨14270,18577054⟩,⟨15638,19641468⟩,⟨16420,20276100⟩,⟨17463,21146697⟩,⟨18244,21814064⟩,⟨19287,22722852⟩,⟨20330,23648840⟩,⟨21721,24906217⟩,⟨23545,26586747⟩,⟨24588,27561063⟩,⟨25979,28873080⟩,⟨28412,31196605⟩,⟨29802,32537546⟩,⟨31657,34339590⟩,⟨34393,37019016⟩,⟨35957,38560218⟩,⟨38043,40624787⟩,⟨41692,44256624⟩,⟨43777,46341342⟩,⟨46559,49131770⟩,⟨49296,51885361⟩,⟨52946,55568068⟩,⟨53630,56259364⟩,⟨57737,60468237⟩,⟨72640,75814354⟩,⟨92512,96279273⟩]
theorem card_Shore7x18p1q7k1 : Timber.StreamCard 18 7 1 7 165000 79296 22996 989697 2428 26411393602302999618549 := by
  have hp : Timber.pageMix 18 7 165000 79296 989697 2428 1524 12213791 ns_Shore7x18p1q7k1=true := by decide +kernel
  refine Timber.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤7 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Shore7x18p1q7k1_0 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 0 0 :=
  shoreAgree (xs:=[⟨158579,2458,2658159,30116428725167850746,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_1 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 1 1 :=
  shoreAgree (xs:=[⟨158564,2457,2658159,30124494287001332143,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_2 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 2 2 :=
  shoreAgree (xs:=[⟨158533,2455,2658159,30132116105387162238,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_3 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 3 3 :=
  shoreAgree (xs:=[⟨158503,2453,2658159,30140205773351728777,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_4 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 4 4 :=
  shoreAgree (xs:=[⟨158473,2451,2658159,30148295867580006299,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_5 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 5 5 :=
  shoreAgree (xs:=[⟨158442,2449,2658159,30155918968392427448,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_6 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 6 6 :=
  shoreAgree (xs:=[⟨158412,2447,2658159,30164088883970339904,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_7 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2658160 7 7 :=
  shoreAgree (xs:=[⟨158397,2446,2658159,30172102682313353384,25576⟩]) (by decide +kernel)

private theorem pass_Shore7x18p1q7k1_8 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2658160 2708160 0 7 :=
  shoreAgree (xs:=[⟨159253,2457,2708159,30505819817621215855,0⟩]) (by decide +kernel)

theorem edge_Shore7x18p1q7k1 : CoverF 18 7 165000 79296 22996 79296 1 7 989697 2428 26411393602302999618549 2648160 2708160 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k1_0 pass_Shore7x18p1q7k1_1) (CoverF.stack pass_Shore7x18p1q7k1_2 pass_Shore7x18p1q7k1_3)) (CoverF.stack (CoverF.stack pass_Shore7x18p1q7k1_4 pass_Shore7x18p1q7k1_5) (CoverF.stack pass_Shore7x18p1q7k1_6 pass_Shore7x18p1q7k1_7))) pass_Shore7x18p1q7k1_8)
end Pine71.Bevel
end UnitShore7x18p1q7
end

section
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vent6k0 : List Node := [⟨2182,12925520⟩,⟨2747,13118287⟩,⟨3500,13453282⟩,⟨4254,13840382⟩,⟨5007,14260743⟩,⟨5760,14706292⟩,⟨6765,15332294⟩,⟨7758,15981480⟩,⟨7770,15981480⟩,⟨8056,15984964⟩,⟨8343,16010494⟩,⟨8725,16072312⟩,⟨9107,16162249⟩,⟨9489,16276908⟩,⟨9871,16413413⟩,⟨10380,16625072⟩,⟨10890,16866856⟩,⟨11271,17064467⟩,⟨11653,17275575⟩,⟨12162,17574936⟩,⟨12672,17893282⟩,⟨13181,18227218⟩,⟨13691,18576224⟩,⟨14370,19060601⟩,⟨15050,19565431⟩,⟨15766,20115496⟩,⟨16482,20682085⟩,⟨17437,21459960⟩,⟨18392,22259502⟩,⟨19347,23077464⟩,⟨20302,23911216⟩,⟨21576,25044379⟩,⟨22850,26197740⟩,⟨23805,27073583⟩,⟨24760,27957830⟩,⟨26034,29148910⟩,⟨27308,30351401⟩,⟨28581,31562806⟩,⟨29855,32783754⟩,⟨31553,34422593⟩,⟨33252,36073735⟩,⟨35759,38527383⟩,⟨38266,40997979⟩,⟨39698,42415546⟩,⟨41131,43838125⟩,⟨43041,45739793⟩,⟨44952,47648064⟩,⟨48295,50997769⟩,⟨51638,54359638⟩,⟨53548,56284998⟩,⟨55459,58214267⟩,⟨58006,60789631⟩,⟨60554,63370062⟩,⟨63897,66760949⟩,⟨67240,70157060⟩,⟨71697,74691729⟩,⟨76155,79233991⟩,⟨77640,80748323⟩,⟨79126,82265031⟩,⟨88041,91446635⟩,⟨96957,100629430⟩]
theorem card_Vent6k0 : Timber.Fir.StreamCard 9 7 1 6 227000 82506 22740 2677210 3479 30126316885990720645421 := by
  have hp : Timber.Fir.pageMix 9 7 227000 82506 2677210 3479 1618 12834562 ns_Vent6k0=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k0_0 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 0 0 :=
  shoreAgree (xs:=[⟨192237,3634,1198079,43556542919482190523,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_1 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 1 1 :=
  shoreAgree (xs:=[⟨192293,3642,1198079,43565640846860531540,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_2 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 2 2 :=
  shoreAgree (xs:=[⟨192279,3640,1198079,43569343274615810467,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_3 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 3 3 :=
  shoreAgree (xs:=[⟨192265,3638,1198079,43573044239754286258,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_4 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 4 4 :=
  shoreAgree (xs:=[⟨192258,3637,1198079,43577301838696956499,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_5 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 5 5 :=
  shoreAgree (xs:=[⟨192286,3641,1198079,43584349960806009919,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_6 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 6 6 :=
  shoreAgree (xs:=[⟨192272,3639,1198079,43588050179619647481,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_7 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1198080 7 7 :=
  shoreAgree (xs:=[⟨193158,3644,1198079,44072621510915084137,26210⟩]) (by decide +kernel)

private theorem pass_Vent6k0_8 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1198080 1323080 0 7 :=
  shoreAgree (xs:=[⟨192696,3544,1252766,44205957733777226317,0⟩,⟨193160,3536,1279134,44500030359262383472,0⟩,⟨193638,3530,1305501,44795109992340954527,0⟩,⟨193909,3520,1323079,44990417061066362388,0⟩]) (by decide +kernel)

theorem edge_Vent6k0 : CoverF 9 7 227000 82506 22740 82506 1 7 2677210 3479 30126316885990720645421 1179639 1323080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k0_0 pass_Vent6k0_1) (CoverF.stack pass_Vent6k0_2 pass_Vent6k0_3)) (CoverF.stack (CoverF.stack pass_Vent6k0_4 pass_Vent6k0_5) (CoverF.stack pass_Vent6k0_6 pass_Vent6k0_7))) pass_Vent6k0_8)
private def ns_Vent6k1 : List Node := [⟨2744,13226123⟩,⟨4248,13941832⟩,⟨5752,14803104⟩,⟨7759,16079053⟩,⟨7828,16125680⟩,⟨8344,16147079⟩,⟨9124,16291402⟩,⟨9904,16540671⟩,⟨10945,16997908⟩,⟨11725,17413048⟩,⟨12766,18042077⟩,⟨13807,18738924⟩,⟨15195,19749236⟩,⟨16658,20890872⟩,⟨18609,22503890⟩,⟨20560,24193120⟩,⟨23162,26530939⟩,⟨25112,28329941⟩,⟨27714,30776805⟩,⟨30315,33263077⟩,⟨33785,36626569⟩,⟨38906,41659438⟩,⟨41832,44561799⟩,⟨45735,48455564⟩,⟨52564,55313710⟩,⟨56466,59251511⟩,⟨61670,64519308⟩,⟨70775,73768666⟩,⟨76629,79731680⟩,⟨77605,80726834⟩,⟨98852,102605674⟩]
theorem card_Vent6k1 : Timber.Fir.StreamCard 9 7 1 6 227000 84731 23725 2644633 3433 32676882455225935195035 := by
  have hp : Timber.Fir.pageMix 9 7 227000 84731 2644633 3433 1616 12950723 ns_Vent6k1=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k1_0 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 0 0 :=
  shoreAgree (xs:=[⟨195472,3613,1364954,47873778159363629611,25402⟩,⟨195831,3614,1382228,48085675751780776383,25402⟩,⟨195148,3503,1392754,48211771463756452913,24902⟩,⟨195432,3504,1406825,48377741058128004436,25192⟩,⟨195819,3506,1425670,48604212891310492234,24902⟩,⟨196222,3508,1445301,48837471090592917479,25402⟩,⟨196462,3509,1457079,48978904235127425081,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_1 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 1 1 :=
  shoreAgree (xs:=[⟨195457,3611,1364954,47878351490652566748,25402⟩,⟨195873,3612,1385107,48128705674031186311,24402⟩,⟨195210,3502,1396353,48257031386802934586,25192⟩,⟨195517,3503,1411535,48438346514848619364,25192⟩,⟨195925,3505,1431460,48679744171391226895,24402⟩,⟨196382,3507,1453876,48948554162269224057,24402⟩,⟨196445,3507,1457079,48982873591461207813,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_2 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 2 2 :=
  shoreAgree (xs:=[⟨195441,3609,1364954,47882322121938243048,25402⟩,⟨195857,3610,1385107,48132438380344446588,24402⟩,⟨195194,3500,1396353,48261136650496576994,25192⟩,⟨195537,3501,1413432,48470618875780189068,23402⟩,⟨195929,3503,1432528,48692302414084470840,25402⟩,⟨196368,3505,1454010,48950204966779189517,25402⟩,⟨196428,3505,1457079,48986890116886901679,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_3 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 3 3 :=
  shoreAgree (xs:=[⟨195425,3607,1364954,47886293392462635548,25402⟩,⟨195637,3608,1375031,48009651606989122712,25402⟩,⟨195841,3608,1385107,48133044745985899351,25402⟩,⟨195178,3498,1396353,48266184337243101049,24902⟩,⟨195362,3500,1404893,48366486111742049019,25402⟩,⟨195529,3500,1413432,48467926146750168228,25402⟩,⟨195913,3501,1432528,48696753487973626189,25402⟩,⟨196351,3503,1454010,48954153455705744931,25402⟩,⟨196412,3503,1457079,48991576468341133903,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_4 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 4 4 :=
  shoreAgree (xs:=[⟨195078,3606,1348204,47686994302517446852,25402⟩,⟨195586,3606,1373329,47992614073995001075,25402⟩,⟨195745,3606,1381181,48088687696855838576,25402⟩,⟨195799,3593,1389032,48184421223055864368,25402⟩,⟨195172,3497,1396475,48269937894965450363,25402⟩,⟨195318,3497,1403917,48358569459008279972,25402⟩,⟨195514,3499,1413054,48467957069572585547,25402⟩,⟨195693,3499,1422191,48576863399348806381,25402⟩,⟨195924,3501,1433094,48707838735894330327,25402⟩,⟨196138,3501,1443996,48838382650866500241,25402⟩,⟨196403,3502,1457079,48995391577592529791,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_5 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 5 5 :=
  shoreAgree (xs:=[⟨195562,3603,1373329,47995927914678526052,25612⟩,⟨195729,3604,1381181,48092765503420863912,25402⟩,⟨195783,3591,1389032,48188550789844332723,25402⟩,⟨195156,3495,1396475,48274113735587887283,25402⟩,⟨195302,3495,1403917,48362823771993321013,25402⟩,⟨195514,3497,1413885,48481977117285640123,25402⟩,⟨195709,3497,1423853,48600703239605337331,25402⟩,⟨196133,3499,1444619,48849593879108130151,25402⟩,⟨196386,3500,1457079,48999360378546278837,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_6 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 6 6 :=
  shoreAgree (xs:=[⟨195547,3601,1373329,48001105865118920876,25402⟩,⟨195872,3602,1389032,48190912985788826319,26402⟩,⟨195294,3494,1403917,48364604151952300631,26402⟩,⟨195693,3495,1423853,48600330156678849851,27402⟩,⟨196117,3497,1444619,48854090468425595318,25402⟩,⟨196369,3498,1457079,49003328529048794998,25402⟩]) (by decide +kernel)

private theorem pass_Vent6k1_7 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 7 7 :=
  shoreAgree (xs:=[⟨195531,3599,1373329,48005133045542894674,25402⟩,⟨195856,3600,1389032,48196415136192706685,25902⟩,⟨195277,3492,1403917,48369616227304106858,25902⟩,⟨195684,3494,1423853,48607765227263900349,25902⟩,⟨196100,3495,1444619,48857976261179458717,25402⟩,⟨196353,3496,1457079,49007909155545880832,25402⟩]) (by decide +kernel)

theorem edge_Vent6k1 : CoverF 9 7 227000 84731 23725 84731 1 7 2644633 3433 32676882455225935195035 1323080 1457080 0 7 :=
  (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k1_0 pass_Vent6k1_1) (CoverF.stack pass_Vent6k1_2 pass_Vent6k1_3)) (CoverF.stack (CoverF.stack pass_Vent6k1_4 pass_Vent6k1_5) (CoverF.stack pass_Vent6k1_6 pass_Vent6k1_7)))
private def ns_Vent6k2 : List Node := [⟨2772,13362586⟩,⟨4292,14085888⟩,⟨5812,14956346⟩,⟨7839,16245026⟩,⟨7909,16292540⟩,⟨8437,16314567⟩,⟨9235,16464009⟩,⟨10033,16721598⟩,⟨11098,17193368⟩,⟨11896,17621226⟩,⟨12960,18268281⟩,⟨14024,18984452⟩,⟨15444,20022953⟩,⟨16940,21195049⟩,⟨18936,22850854⟩,⟨20931,24583041⟩,⟨23593,26980314⟩,⟨25588,28824411⟩,⟨28249,31330900⟩,⟨30910,33878075⟩,⟨34459,37322150⟩,⟨39697,42474769⟩,⟨42690,45445845⟩,⟨46682,49431001⟩,⟨53667,56449512⟩,⟨57658,60478871⟩,⟨62981,65869130⟩,⟨72294,75332623⟩,⟨78282,81433620⟩,⟨79280,82451433⟩,⟨101012,104829945⟩]
theorem card_Vent6k2 : Timber.Fir.StreamCard 9 7 1 6 227000 86582 24243 2670524 3506 34777189159057278092688 := by
  have hp : Timber.Fir.pageMix 9 7 227000 86582 2670524 3506 1632 13084479 ns_Vent6k2=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k2_0 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 0 0 :=
  shoreAgree (xs:=[⟨197617,3574,1487329,51425751603690478428,23859⟩,⟨198203,3576,1515688,51792431447887237333,23359⟩,⟨198464,3579,1527387,51939219452734432206,24359⟩,⟨198699,3579,1539085,52089949343852551029,24359⟩,⟨199051,3580,1556145,52313747375335503433,23859⟩,⟨199289,3579,1568482,52473574796232334916,23859⟩,⟨198817,3506,1578079,52591052190948568399,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_1 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 1 1 :=
  shoreAgree (xs:=[⟨197524,3572,1483547,51379110778101083657,24359⟩,⟨198074,3574,1510134,51720448700425067297,24359⟩,⟨198560,3576,1533490,52025989818475381922,23359⟩,⟨198914,3578,1550211,52238758941329062346,24359⟩,⟨199167,3579,1562403,52396569874237038596,24359⟩,⟨198740,3506,1574160,52553844142675774748,22359⟩,⟨198817,3506,1578079,52595465117056751629,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_2 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 2 2 :=
  shoreAgree (xs:=[⟨197507,3570,1483547,51383403316503797968,24359⟩,⟨197799,3573,1496841,51554522390966707599,24359⟩,⟨198065,3573,1510134,51724658089705511425,24359⟩,⟨198509,3575,1531367,52003117514387180597,23359⟩,⟨198693,3576,1540126,52112029522392336339,24359⟩,⟨198869,3576,1548884,52225550255564505916,24359⟩,⟨199006,3577,1555271,52308331279737874124,24359⟩,⟨199134,3577,1561657,52391177908332156508,24359⟩,⟨198595,3506,1566789,52455947453218124608,24359⟩,⟨198695,3506,1571920,52520756986985102083,24359⟩,⟨198817,3506,1578079,52599878737268043943,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_3 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 3 3 :=
  shoreAgree (xs:=[⟨197225,3568,1470313,51218667327235272988,24359⟩,⟨197490,3568,1483547,51387891108467016548,24359⟩,⟨197989,3571,1507180,51691320857316629893,24359⟩,⟨198397,3572,1527120,51948178837338832494,24359⟩,⟨198734,3574,1543045,52154145457291266153,24359⟩,⟨198875,3575,1549614,52239506138165081787,24359⟩,⟨199006,3575,1556183,52324261293193417819,24359⟩,⟨199180,3576,1564394,52432914922350982422,23859⟩,⟨198632,3506,1568671,52484280644978794598,24359⟩,⟨198716,3506,1572947,52538755677360320627,24359⟩,⟨198817,3506,1578079,52604292449575924021,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_4 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 4 4 :=
  shoreAgree (xs:=[⟨197397,3566,1479766,51343612877677585935,24359⟩,⟨197844,3568,1501272,51619193265550043084,24359⟩,⟨198246,3570,1520474,51866495522972455228,24359⟩,⟨198589,3572,1536676,52076264030185328753,24359⟩,⟨198727,3573,1543145,52159866641166810883,24359⟩,⟨198857,3573,1549614,52243736904982717375,24359⟩,⟨199034,3574,1554062,52352511698990588506,24359⟩,⟨199044,3574,1558510,52358989952779264939,24359⟩,⟨198748,3533,1562180,52406293330008651541,24359⟩,⟨198820,3533,1565849,52452969600987437920,24359⟩,⟨198651,3506,1569671,52500964039224800487,24359⟩,⟨198726,3506,1573492,52549629387456527504,24359⟩,⟨198817,3506,1578079,52608706856076196190,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_5 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 5 5 :=
  shoreAgree (xs:=[⟨197388,3565,1479766,51346309644528785581,24859⟩,⟨197836,3567,1501272,51623941942169816631,24359⟩,⟨198037,3568,1510873,51747597977399745143,24359⟩,⟨198229,3568,1520474,51871209751894796007,24359⟩,⟨198409,3570,1528575,51976078888690800487,24359⟩,⟨198571,3570,1536676,52080431024771986803,24359⟩,⟨198696,3571,1542498,52155494151636094431,24359⟩,⟨198813,3571,1548320,52231150264988551491,24359⟩,⟨198906,3572,1552505,52285586655293281272,24359⟩,⟨198990,3572,1556690,52339958149277825402,24359⟩,⟨199050,3572,1559698,52378845497623817332,24359⟩,⟨199110,3572,1562706,52417747253594883687,24359⟩,⟨198571,3506,1565589,52453419547794728907,24359⟩,⟨198628,3506,1568471,52490402395853131341,24359⟩,⟨198687,3506,1571474,52528695956261301012,24359⟩,⟨198746,3506,1574476,52567004031675382864,24359⟩,⟨198817,3506,1578079,52613121354688181820,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_6 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 6 6 :=
  shoreAgree (xs:=[⟨197371,3563,1479766,51346945741973964777,26359⟩,⟨197818,3565,1501272,51622643984445500512,26359⟩,⟨198172,3567,1518073,51844444773669865981,24359⟩,⟨198481,3568,1533075,52026576777579237867,28359⟩,⟨198602,3569,1538701,52110558604253673072,24359⟩,⟨198715,3569,1544326,52183590164437646361,24359⟩,⟨198809,3570,1548546,52238715754527618507,24359⟩,⟨198893,3570,1552765,52293042779338103540,24359⟩,⟨198948,3570,1555534,52328688131026303429,24359⟩,⟨199004,3570,1558303,52364994024636219506,24359⟩,⟨198975,3562,1560466,52392880284419105117,24359⟩,⟨199018,3562,1562629,52420773943586931585,24359⟩,⟨198556,3506,1564802,52448026054345407362,24359⟩,⟨198598,3506,1566974,52475285220744966128,24359⟩,⟨198646,3506,1569404,52506447191120977174,24359⟩,⟨198694,3506,1571833,52537618372196624940,24359⟩,⟨198740,3506,1574175,52567499394696567731,24359⟩,⟨198786,3506,1576517,52597388871678214719,24359⟩,⟨198817,3506,1578079,52617536547581843790,24359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_7 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1567939 7 7 :=
  shoreAgree (xs:=[⟨197279,3561,1475985,51308288941271443263,24359⟩,⟨197678,3563,1495128,51552343750152011866,24859⟩,⟨197998,3564,1510681,51753515996449978017,24359⟩,⟨198310,3566,1525424,51939303701753996101,26359⟩,⟨198550,3567,1536942,52088551021905702421,26359⟩,⟨198730,3567,1545941,52204493967573741556,26359⟩,⟨198859,3568,1551967,52282505814071433603,26359⟩,⟨198941,3568,1556047,52337861455684444097,25359⟩,⟨199019,3569,1559489,52361893116253854418,32359⟩,⟨198502,3506,1562103,52412544703946223616,26359⟩,⟨198561,3506,1565098,52450843992428117170,26359⟩,⟨198617,3506,1567938,52487209100733291035,26359⟩]) (by decide +kernel)

private theorem pass_Vent6k2_8 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1567939 1578080 7 7 :=
  shoreAgree (xs:=[⟨198680,3506,1571107,52522379768238418883,28359⟩,⟨198739,3506,1574157,52566476495430498602,26359⟩,⟨198807,3506,1577588,52604896026878529222,28359⟩,⟨198817,3506,1578079,52621951832453993760,24359⟩]) (by decide +kernel)

theorem edge_Vent6k2 : CoverF 9 7 227000 86582 24243 86582 1 7 2670524 3506 34777189159057278092688 1457080 1578080 0 7 :=
  (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k2_0 pass_Vent6k2_1) (CoverF.stack pass_Vent6k2_2 pass_Vent6k2_3)) (CoverF.stack (CoverF.stack pass_Vent6k2_4 pass_Vent6k2_5) (CoverF.stack pass_Vent6k2_6 (CoverF.join pass_Vent6k2_7 pass_Vent6k2_8))))
private def ns_Vent6k3 : List Node := [⟨2771,13358814⟩,⟨4291,14082122⟩,⟨5810,14952018⟩,⟨7837,16240709⟩,⟨7907,16288420⟩,⟨8449,16311697⟩,⟨9265,16468123⟩,⟨10081,16736507⟩,⟨11171,17227015⟩,⟨11987,17670505⟩,⟨13076,18340669⟩,⟨14165,19081280⟩,⟨15617,20152639⟩,⟨17147,21360393⟩,⟨19189,23065000⟩,⟨21230,24846364⟩,⟨23952,27308149⟩,⟨25993,29201492⟩,⟨28715,31773202⟩,⟨31437,34385408⟩,⟨35067,37915565⟩,⟨38128,40923456⟩,⟨42211,44968514⟩,⟨46294,49042005⟩,⟨51738,54505865⟩,⟨55820,58621178⟩,⟨61264,64128150⟩,⟨66708,69651545⟩,⟨73967,77035673⟩,⟨78135,81283314⟩,⟨103143,107035339⟩]
theorem card_Vent6k3 : Timber.Fir.StreamCard 9 7 1 6 227000 88409 25272 2641163 3458 37107881519465454617715 := by
  have hp : Timber.Fir.pageMix 9 7 227000 88409 2641163 3458 1632 13080869 ns_Vent6k3=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k3_0 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 0 0 :=
  shoreAgree (xs:=[⟨199336,3522,1596985,55151312732903731203,23641⟩,⟨199616,3525,1609747,55322897931377211828,23641⟩,⟨199868,3525,1622509,55494067782912361554,23641⟩,⟨200181,3528,1636866,55688649271443889074,23641⟩,⟨200465,3528,1651223,55882336795325189688,23641⟩,⟨201027,3531,1678142,56247982943672098663,23641⟩,⟨201471,3534,1699079,56533432515920427736,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_1 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 1 1 :=
  shoreAgree (xs:=[⟨199317,3521,1587532,55149271980192354643,23641⟩,⟨199327,3521,1596985,55156051316949802520,23641⟩,⟨199787,3523,1619318,55456113059086367671,23641⟩,⟨200308,3526,1644244,55792425499991261837,23641⟩,⟨200869,3529,1657953,56157194059310200111,23641⟩,⟨200879,3529,1671662,56164075373117344171,23641⟩,⟨201383,3532,1695652,56490724304701057945,23641⟩,⟨201451,3532,1699079,56537661494796185147,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_2 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 2 2 :=
  shoreAgree (xs:=[⟨199261,3519,1586587,55128240390551470641,23641⟩,⟨199271,3519,1595094,55135020906200868776,23641⟩,⟨199675,3521,1614592,55397081302938422947,23641⟩,⟨200162,3524,1626473,55710148428435136614,23641⟩,⟨200172,3524,1638354,55716964276151936549,23641⟩,⟨200651,3527,1661126,56025469991209943384,23641⟩,⟨201140,3529,1684847,56348070884178530503,23641⟩,⟨201441,3531,1699079,56541985897529844233,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_3 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 3 3 :=
  shoreAgree (xs:=[⟨199066,3517,1585642,55012971649933969643,23641⟩,⟨199215,3517,1593204,55114023142160884702,23641⟩,⟨199593,3519,1611401,55359296201687331465,23431⟩,⟨199837,3522,1622361,55505979992973126849,23641⟩,⟨200054,3522,1633321,55653761418083209369,23641⟩,⟨200529,3525,1655925,55959472385150483137,23641⟩,⟨200788,3527,1668062,56124269934166424599,23641⟩,⟨201029,3527,1680199,56289565280552724780,23641⟩,⟨201422,3529,1699079,56547001381788792228,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_4 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 4 4 :=
  shoreAgree (xs:=[⟨199038,3516,1584696,55004771331556966142,23641⟩,⟨199169,3516,1591313,55093594695442486499,23641⟩,⟨199353,3518,1599732,55206251548090506875,23641⟩,⟨199519,3518,1608151,55319022375228720642,23641⟩,⟨199734,3520,1618096,55453000542052818477,23641⟩,⟨199931,3520,1628041,55587138866083436945,23641⟩,⟨200169,3522,1639141,55737127063193258785,23641⟩,⟨200388,3522,1650240,55886909650075666533,23641⟩,⟨200839,3525,1671607,56176642625233339137,23641⟩,⟨201266,3527,1692211,56457358485042295368,23641⟩,⟨201412,3528,1699079,56551326607044671218,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_5 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 5 5 :=
  shoreAgree (xs:=[⟨199001,3514,1583751,54996562780890904600,23641⟩,⟨199113,3514,1589423,55072520973068831778,23641⟩,⟨199392,3516,1596277,55249731935288939449,23641⟩,⟨199402,3516,1603130,55256527243252312274,23641⟩,⟨199736,3518,1611376,55471471793938579117,23641⟩,⟨199746,3518,1619621,55478280566777383247,23641⟩,⟨199961,3520,1629554,55612497762608054089,23641⟩,⟨200157,3520,1639486,55746192092712676572,23641⟩,⟨200570,3522,1649729,56016165194418189538,23641⟩,⟨200580,3522,1659971,56023048023196516425,23641⟩,⟨200986,3524,1679525,56289042006511738531,23641⟩,⟨201402,3527,1699079,56555795603883010519,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_6 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 6 6 :=
  shoreAgree (xs:=[⟨199039,3512,1586587,55027400804162741235,27641⟩,⟨199265,3514,1597133,55177906606573198064,24641⟩,⟨199416,3515,1604301,55276938565219580339,23641⟩,⟨199557,3515,1611469,55372848624244632940,23641⟩,⟨199738,3517,1619683,55483825698453037129,23641⟩,⟨199900,3517,1627896,55594230549025536673,23641⟩,⟨200270,3519,1645692,55834522166329522395,23641⟩,⟨200651,3521,1664043,56082950323838298245,23641⟩,⟨200865,3523,1673897,56217098806885823279,23641⟩,⟨201060,3523,1683750,56351251355032636798,23641⟩,⟨201382,3525,1699079,56559978566741278798,23641⟩]) (by decide +kernel)

private theorem pass_Vent6k3_7 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 7 7 :=
  shoreAgree (xs:=[⟨198993,3511,1584696,55008896784439623021,27641⟩,⟨199160,3512,1592738,55121690538988849929,25641⟩,⟨199366,3513,1602708,55258960708635136126,24141⟩,⟨199613,3514,1614755,55421927867117154116,23641⟩,⟨199891,3516,1627931,55599139862280167446,23641⟩,⟨200207,3517,1643494,55808992364363352030,23641⟩,⟨200559,3519,1652180,56037475593448822340,23641⟩,⟨200569,3519,1660865,56044364716518825810,23641⟩,⟨200919,3521,1677583,56271938308692734670,23641⟩,⟨201257,3523,1693705,56491662947665835190,23641⟩,⟨201373,3524,1699079,56565015105559895352,23641⟩]) (by decide +kernel)

theorem edge_Vent6k3 : CoverF 9 7 227000 88409 25272 88409 1 7 2641163 3458 37107881519465454617715 1578080 1699080 0 7 :=
  (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k3_0 pass_Vent6k3_1) (CoverF.stack pass_Vent6k3_2 pass_Vent6k3_3)) (CoverF.stack (CoverF.stack pass_Vent6k3_4 pass_Vent6k3_5) (CoverF.stack pass_Vent6k3_6 pass_Vent6k3_7)))
private def ns_Vent6k4 : List Node := [⟨2777,13387466⟩,⟨4300,14112214⟩,⟨5823,14984429⟩,⟨7854,16275709⟩,⟨7924,16323440⟩,⟨8486,16348853⟩,⟨9329,16515415⟩,⟨10172,16799575⟩,⟨11297,17316287⟩,⟨12140,17782542⟩,⟨13265,18485519⟩,⟨14389,19260095⟩,⟨15889,20379454⟩,⟨17470,21639497⟩,⟨19579,23414195⟩,⟨21687,25266272⟩,⟨24499,27823322⟩,⟨26607,29787707⟩,⟨29419,32454689⟩,⟨32230,35161044⟩,⟨35979,38816749⟩,⟨39141,41930889⟩,⟨43358,46116624⟩,⟨47575,50330456⟩,⟨53198,55981339⟩,⟨57415,60237409⟩,⟨63038,65930759⟩,⟨68660,71639241⟩,⟨76158,79271504⟩,⟨80463,83685599⟩,⟨106293,110288299⟩]
theorem card_Vent6k4 : Timber.Fir.StreamCard 9 7 1 6 227000 91109 26044 2612125 3436 40405657675147278577552 := by
  have hp : Timber.Fir.pageMix 9 7 227000 91109 2612125 3436 1636 13108892 ns_Vent6k4=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k4_0 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 0 0 :=
  shoreAgree (xs:=[⟨202870,3622,1725547,60338062860748249088,22944⟩,⟨203371,3624,1749180,60691031927159187585,22944⟩,⟨202705,3506,1775767,61069394182487235872,22944⟩,⟨203291,3510,1803462,61472410848669661470,22944⟩,⟨203639,3512,1820079,61715391313147344554,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_1 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 1 1 :=
  shoreAgree (xs:=[⟨202582,3620,1712313,60147319064692279745,22944⟩,⟨202850,3620,1725547,60342903283478045916,22944⟩,⟨203300,3623,1746226,60651167809541933036,22944⟩,⟨202557,3504,1769305,60980082515151771167,22944⟩,⟨203160,3508,1797865,61395571374281068896,22944⟩,⟨203629,3511,1820079,61720574046400334518,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_2 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 2 2 :=
  shoreAgree (xs:=[⟨202764,3619,1721766,60292037176617343443,22944⟩,⟨203210,3621,1732519,60604675999534971526,22944⟩,⟨203220,3621,1743272,60612024389797833491,22944⟩,⟨202450,3503,1754073,60913678422328310171,22944⟩,⟨202460,3503,1764874,60921044853559761136,22944⟩,⟨202965,3506,1789026,61271443525436163233,22944⟩,⟨203608,3510,1804553,61717654538053639659,22944⟩,⟨203618,3510,1820079,61725067443476426944,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_3 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 3 3 :=
  shoreAgree (xs:=[⟨202667,3617,1717985,60240419781047775182,22944⟩,⟨203075,3619,1737128,60525110130173701188,22944⟩,⟨202063,3500,1746201,60655932503600988104,22944⟩,⟨202241,3500,1755273,60786891125292863602,22944⟩,⟨202669,3503,1775525,61080200724224191784,22944⟩,⟨203193,3506,1800586,61445203941897695569,22944⟩,⟨203608,3509,1820079,61730387913029815244,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_4 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 4 4 :=
  shoreAgree (xs:=[⟨202657,3616,1717985,60245232715803405262,22944⟩,⟨203033,3618,1735532,60506508117687366260,22944⟩,⟨203164,3615,1743459,60624848915366909068,22944⟩,⟨203325,3615,1751385,60743300715434216080,22944⟩,⟨202554,3501,1770705,61015204183562084006,22944⟩,⟨202827,3504,1783049,61194580878491425762,22944⟩,⟨203070,3504,1795392,61374274955143914020,22944⟩,⟨203597,3508,1820079,61734967139718688692,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_5 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 5 5 :=
  shoreAgree (xs:=[⟨202599,3614,1716094,60222179469986926810,22944⟩,⟨202784,3616,1724218,60343535396307653421,22944⟩,⟨202948,3616,1732342,60463649070379363514,22944⟩,⟨203226,3617,1739197,60660692453186813478,22944⟩,⟨203237,3617,1746051,60668786657772986154,22944⟩,⟨202358,3499,1754148,60890475304279318734,22944⟩,⟨202368,3499,1762244,60897847052320824624,22944⟩,⟨202778,3501,1782124,61185706423576994642,22944⟩,⟨203275,3504,1805846,61531467523210295444,22944⟩,⟨203576,3506,1820079,61739819323707156810,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_6 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 6 6 :=
  shoreAgree (xs:=[⟨202541,3613,1706642,60191820279313729316,22944⟩,⟨202551,3613,1714204,60199113931418505884,22944⟩,⟨202829,3614,1727439,60395800814221277510,22944⟩,⟨202981,3616,1733953,60493084155894754861,22944⟩,⟨203113,3616,1740466,60589854867177100746,22944⟩,⟨202144,3496,1746686,60759898484736937950,22944⟩,⟨202154,3496,1752906,60767264849432076984,22944⟩,⟨202339,3498,1761303,60888871616693548436,22944⟩,⟨202504,3498,1769700,61010678985120575501,22944⟩,⟨202905,3501,1788592,61284715573862474072,22944⟩,⟨203390,3504,1800400,61621704639110837916,22944⟩,⟨203400,3504,1812207,61629174112868306401,22944⟩,⟨203566,3505,1820079,61745006103360027281,22944⟩]) (by decide +kernel)

private theorem pass_Vent6k4_7 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 7 7 :=
  shoreAgree (xs:=[⟨202359,3611,1705696,60078053294389778892,22944⟩,⟨202493,3611,1712313,60176036257110457748,22944⟩,⟨202741,3613,1718207,60343372442500104747,22944⟩,⟨202751,3613,1724100,60350711404985480872,22944⟩,⟨202974,3614,1734598,60513427888827544256,18944⟩,⟨203124,3610,1743948,60656513600572706166,14944⟩,⟨202085,3495,1749896,60728784183127055612,22944⟩,⟨202202,3495,1755844,60815002356299795290,22944⟩,⟨202497,3497,1769895,61017883283005152568,22944⟩,⟨202713,3500,1779305,61155288343236321718,22944⟩,⟨202898,3500,1788714,61292101537280903480,22944⟩,⟨203352,3503,1810277,61606214044880076000,22944⟩,⟨203555,3504,1820079,61749448304127032422,22944⟩]) (by decide +kernel)

theorem edge_Vent6k4 : CoverF 9 7 227000 91109 26044 91109 1 7 2612125 3436 40405657675147278577552 1699080 1820080 0 7 :=
  (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k4_0 pass_Vent6k4_1) (CoverF.stack pass_Vent6k4_2 pass_Vent6k4_3)) (CoverF.stack (CoverF.stack pass_Vent6k4_4 pass_Vent6k4_5) (CoverF.stack pass_Vent6k4_6 pass_Vent6k4_7)))
private def ns_Vent6k5 : List Node := [⟨2781,13404565⟩,⟨4306,14130358⟩,⟨5830,15003173⟩,⟨7864,16296373⟩,⟨7934,16344040⟩,⟨8514,16371581⟩,⟨9382,16547765⟩,⟨10249,16846480⟩,⟨11406,17387611⟩,⟨12273,17874619⟩,⟨13430,18607364⟩,⟨14587,19413991⟩,⟨16130,20576937⟩,⟨17756,21883751⟩,⟨19925,23721686⟩,⟨22094,25638342⟩,⟨24986,28280531⟩,⟨27155,30309681⟩,⟨30047,33061635⟩,⟨32939,35853723⟩,⟨36795,39622456⟩,⟨40047,42831416⟩,⟨44385,47144236⟩,⟨48723,51484835⟩,⟨54507,57303997⟩,⟨58845,61686276⟩,⟨64629,67547295⟩,⟨70413,73424207⟩,⟨78125,81278696⟩,⟨82553,85820648⟩,⟨109124,113186720⟩]
theorem card_Vent6k5 : Timber.Fir.StreamCard 9 7 1 6 227000 93535 26944 2583406 3520 43619457348998956693057 := by
  have hp : Timber.Fir.pageMix 9 7 227000 93535 2583406 3520 1638 13125439 ns_Vent6k5=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k5_0 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 0 0 :=
  shoreAgree (xs:=[⟨204805,3583,1841079,65382426573603300234,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_1 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 1 1 :=
  shoreAgree (xs:=[⟨204794,3582,1841079,65387319206112004472,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_2 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 2 2 :=
  shoreAgree (xs:=[⟨204783,3581,1841079,65392212609979566731,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_3 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 3 3 :=
  shoreAgree (xs:=[⟨204773,3580,1841079,65397894286926865298,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_4 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 4 4 :=
  shoreAgree (xs:=[⟨204762,3579,1841079,65402788760499508758,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_5 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 5 5 :=
  shoreAgree (xs:=[⟨204752,3578,1841079,65408489890420357548,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_6 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 6 6 :=
  shoreAgree (xs:=[⟨204741,3577,1841079,65413450636426406579,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_7 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1841080 7 7 :=
  shoreAgree (xs:=[⟨204730,3576,1841079,65418411324682685423,22481⟩]) (by decide +kernel)

private theorem pass_Vent6k5_8 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1841080 1941080 0 7 :=
  shoreAgree (xs:=[⟨205286,3581,1866079,65825937285495415003,0⟩,⟨205611,3585,1880142,66049569817117438476,0⟩,⟨205894,3585,1894204,66272729658706775668,0⟩,⟨206469,3589,1920571,66694670088761386711,0⟩,⟨206112,3520,1941079,67014933950611721213,0⟩]) (by decide +kernel)

theorem edge_Vent6k5 : CoverF 9 7 227000 93535 26944 93535 1 7 2583406 3520 43619457348998956693057 1820080 1941080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k5_0 pass_Vent6k5_1) (CoverF.stack pass_Vent6k5_2 pass_Vent6k5_3)) (CoverF.stack (CoverF.stack pass_Vent6k5_4 pass_Vent6k5_5) (CoverF.stack pass_Vent6k5_6 pass_Vent6k5_7))) pass_Vent6k5_8)
private def ns_Vent6k6 : List Node := [⟨2118,13132901⟩,⟨2769,13344890⟩,⟨4287,14067409⟩,⟨5805,14936839⟩,⟨7829,16223729⟩,⟨7898,16269880⟩,⟨8483,16299375⟩,⟨9356,16478413⟩,⟨10228,16781340⟩,⟨11392,17329499⟩,⟨12264,17822203⟩,⟨13428,18563151⟩,⟨14591,19377513⟩,⟨16143,20551589⟩,⟨17778,21869742⟩,⟨19960,23723489⟩,⟨22141,25654868⟩,⟨25050,28317223⟩,⟨27231,30360553⟩,⟨30140,33132072⟩,⟨33049,35943457⟩,⟨36928,39737908⟩,⟨42654,45406248⟩,⟨45926,48671109⟩,⟨50290,53046999⟩,⟨57925,60746086⟩,⟨62288,65163920⟩,⟨68106,71070241⟩,⟨76589,79705542⟩,⟨79983,83187265⟩,⟨109677,113769648⟩]
theorem card_Vent6k6 : Timber.Fir.StreamCard 9 7 1 6 227000 94009 26947 2553719 3431 44161938595876086822518 := by
  have hp : Timber.Fir.pageMix 9 7 227000 94009 2553719 3431 1631 13066841 ns_Vent6k6=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k6_0 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 0 0 :=
  shoreAgree (xs:=[⟨205892,3488,1948079,67712945318821459002,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_1 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 1 1 :=
  shoreAgree (xs:=[⟨205881,3487,1948079,67717931045388941009,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_2 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 2 2 :=
  shoreAgree (xs:=[⟨205870,3486,1948079,67722967365395235437,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_3 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 3 3 :=
  shoreAgree (xs:=[⟨205859,3485,1948079,67728004382249588624,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_4 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 4 4 :=
  shoreAgree (xs:=[⟨205859,3485,1948079,67732756577844455446,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_5 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 5 5 :=
  shoreAgree (xs:=[⟨205847,3484,1948079,67736905872109965728,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_6 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 6 6 :=
  shoreAgree (xs:=[⟨205836,3483,1948079,67741860630907927207,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_7 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 1948080 7 7 :=
  shoreAgree (xs:=[⟨205825,3482,1948079,67746815766394951644,21554⟩]) (by decide +kernel)

private theorem pass_Vent6k6_8 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1948080 2073080 0 7 :=
  shoreAgree (xs:=[⟨206504,3488,1979329,68251519087095529174,0⟩,⟨207261,3494,2014485,68810789666238703321,0⟩,⟨208049,3500,2051106,69397493646958105555,0⟩,⟨208516,3503,2073079,69751627003351912386,0⟩]) (by decide +kernel)

theorem edge_Vent6k6 : CoverF 9 7 227000 94009 26947 94009 1 7 2553719 3431 44161938595876086822518 1941080 2073080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k6_0 pass_Vent6k6_1) (CoverF.stack pass_Vent6k6_2 pass_Vent6k6_3)) (CoverF.stack (CoverF.stack pass_Vent6k6_4 pass_Vent6k6_5) (CoverF.stack pass_Vent6k6_6 pass_Vent6k6_7))) pass_Vent6k6_8)
private def ns_Vent6k7 : List Node := [⟨2108,13071666⟩,⟨2755,13282272⟩,⟨4266,14001317⟩,⟨5777,14866681⟩,⟨7792,16147816⟩,⟨7862,16195720⟩,⟨8450,16224250⟩,⟨9328,16406101⟩,⟨10205,16713242⟩,⟨11376,17268463⟩,⟨12253,17766898⟩,⟨13424,18516099⟩,⟨14594,19338974⟩,⟨16156,20525084⟩,⟨17801,21855549⟩,⟨19996,23725304⟩,⟨22190,25672452⟩,⟨25117,28356077⟩,⟨27311,30414647⟩,⟨30238,33206826⟩,⟨33164,36037626⟩,⟨37066,39857912⟩,⟨42826,45563840⟩,⟨46118,48850506⟩,⟨50508,53254592⟩,⟨58189,61003068⟩,⟨62578,65448636⟩,⟨68432,71393118⟩,⟨74406,77473297⟩,⟨79527,82730307⟩,⟨110254,114376522⟩]
theorem card_Vent6k7 : Timber.Fir.StreamCard 9 7 1 6 227000 94504 26805 2523105 3347 44661961620069822610274 := by
  have hp : Timber.Fir.pageMix 9 7 227000 94504 2523105 3347 1623 13005943 ns_Vent6k7=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k7_0 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 0 0 :=
  shoreAgree (xs:=[⟨208904,3524,2080079,70484614855413129156,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_1 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 1 1 :=
  shoreAgree (xs:=[⟨208892,3523,2080079,70488259143981700386,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_2 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 2 2 :=
  shoreAgree (xs:=[⟨208892,3523,2080079,70491904074649956561,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_3 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 3 3 :=
  shoreAgree (xs:=[⟨208881,3522,2080079,70496379418879571416,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_4 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 4 4 :=
  shoreAgree (xs:=[⟨208869,3521,2080079,70500025336169031400,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_5 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 5 5 :=
  shoreAgree (xs:=[⟨208869,3521,2080079,70503671895758215912,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_6 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 6 6 :=
  shoreAgree (xs:=[⟨208857,3520,2080079,70507318799765528296,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_7 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2080080 7 7 :=
  shoreAgree (xs:=[⟨208857,3520,2080079,70510966346190469416,19265⟩]) (by decide +kernel)

private theorem pass_Vent6k7_8 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2080080 2205080 0 7 :=
  shoreAgree (xs:=[⟨209713,3527,2119141,71160731334513560913,0⟩,⟨209126,3411,2162110,71833600035530495451,0⟩,⟨210037,3418,2205079,72528116941513733541,0⟩]) (by decide +kernel)

theorem edge_Vent6k7 : CoverF 9 7 227000 94504 26805 94504 1 7 2523105 3347 44661961620069822610274 2073080 2205080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k7_0 pass_Vent6k7_1) (CoverF.stack pass_Vent6k7_2 pass_Vent6k7_3)) (CoverF.stack (CoverF.stack pass_Vent6k7_4 pass_Vent6k7_5) (CoverF.stack pass_Vent6k7_6 pass_Vent6k7_7))) pass_Vent6k7_8)
private def ns_Vent6k8 : List Node := [⟨2096,12992649⟩,⟨2739,13202070⟩,⟨4241,13916954⟩,⟨5742,14776636⟩,⟨7745,16050163⟩,⟨7814,16096840⟩,⟨8408,16127131⟩,⟨9293,16312938⟩,⟨10177,16625958⟩,⟨11357,17190575⟩,⟨12241,17696908⟩,⟨13421,18456964⟩,⟨14600,19290969⟩,⟨16174,20492070⟩,⟨17832,21838594⟩,⟨20044,23729287⟩,⟨22255,25697048⟩,⟨25205,28407971⟩,⟨27416,30486442⟩,⟨30365,33304127⟩,⟨33314,36161011⟩,⟨37247,40015943⟩,⟨43052,45771512⟩,⟨46369,49085516⟩,⟨50793,53526438⟩,⟨58534,61339295⟩,⟨62957,65821107⟩,⟨68856,71813353⟩,⟨73156,76189851⟩,⟨74877,77949385⟩,⟨111003,115155885⟩]
theorem card_Vent6k8 : Timber.Fir.StreamCard 9 7 1 6 227000 95146 26716 2483878 3275 45354422591208777339938 := by
  have hp : Timber.Fir.pageMix 9 7 227000 95146 2483878 3275 1614 12927135 ns_Vent6k8=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k8_0 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 0 0 :=
  shoreAgree (xs:=[⟨210552,3442,2216079,73592730212531685742,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_1 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 1 1 :=
  shoreAgree (xs:=[⟨210539,3441,2216079,73595504854465582378,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_2 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 2 2 :=
  shoreAgree (xs:=[⟨210539,3441,2216079,73598409349045153441,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_3 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 3 3 :=
  shoreAgree (xs:=[⟨210527,3440,2216079,73602108378262344812,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_4 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 4 4 :=
  shoreAgree (xs:=[⟨210527,3440,2216079,73604981384755975022,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_5 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 5 5 :=
  shoreAgree (xs:=[⟨210514,3439,2216079,73607854708331427632,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_6 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 6 6 :=
  shoreAgree (xs:=[⟨210514,3439,2216079,73610728577773206632,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_7 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2216080 7 7 :=
  shoreAgree (xs:=[⟨210501,3438,2216079,73613602764368712748,17641⟩]) (by decide +kernel)

private theorem pass_Vent6k8_8 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2216080 2416080 0 7 :=
  shoreAgree (xs:=[⟨211595,3448,2266079,74449969698506612411,0⟩,⟨211205,3350,2312954,75215406683832604377,0⟩,⟨212227,3345,2370962,76161454997493517997,0⟩,⟨213184,3353,2416079,76907412272186695894,0⟩]) (by decide +kernel)

theorem edge_Vent6k8 : CoverF 9 7 227000 95146 26716 95146 1 7 2483878 3275 45354422591208777339938 2205080 2416080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k8_0 pass_Vent6k8_1) (CoverF.stack pass_Vent6k8_2 pass_Vent6k8_3)) (CoverF.stack (CoverF.stack pass_Vent6k8_4 pass_Vent6k8_5) (CoverF.stack pass_Vent6k8_6 pass_Vent6k8_7))) pass_Vent6k8_8)
private def ns_Vent6k9 : List Node := [⟨2080,12895667⟩,⟨2719,13103788⟩,⟨4210,13813526⟩,⟨5700,14666972⟩,⟨7688,15931029⟩,⟨7756,15977360⟩,⟨8357,16008393⟩,⟨9250,16199015⟩,⟨10143,16519479⟩,⟨11334,17095724⟩,⟨12227,17612078⟩,⟨13418,18385528⟩,⟨14609,19233973⟩,⟨16197,20453018⟩,⟨17871,21819348⟩,⟨20104,23735900⟩,⟨22336,25729108⟩,⟨25314,28473333⟩,⟨27546,30576353⟩,⟨30523,33426289⟩,⟨33500,36314961⟩,⟨37470,40211365⟩,⟨43330,46027588⟩,⟨46679,49376438⟩,⟨51145,53862820⟩,⟨58959,61754010⟩,⟨63424,66280560⟩,⟨69379,72332186⟩,⟨71983,74982713⟩,⟨75457,78549678⟩,⟨111925,116108446⟩]
theorem card_Vent6k9 : Timber.Fir.StreamCard 9 7 1 6 227000 95936 26801 2436451 3215 46314885805031513216589 := by
  have hp : Timber.Fir.pageMix 9 7 227000 95936 2436451 3215 1602 12830727 ns_Vent6k9=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k9_0 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 0 0 :=
  shoreAgree (xs:=[⟨213738,3378,2427079,78334627968902921869,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_1 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 1 1 :=
  shoreAgree (xs:=[⟨213724,3377,2427079,78337532731052354119,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_2 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 2 2 :=
  shoreAgree (xs:=[⟨213724,3377,2427079,78340437832303632619,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_3 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 3 3 :=
  shoreAgree (xs:=[⟨213710,3376,2427079,78343343490310026319,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_4 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 4 4 :=
  shoreAgree (xs:=[⟨213710,3376,2427079,78346249487421176899,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_5 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 5 5 :=
  shoreAgree (xs:=[⟨213710,3376,2427079,78349156253954082413,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_6 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 6 6 :=
  shoreAgree (xs:=[⟨213697,3375,2427079,78352962256820370791,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_7 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2427080 7 7 :=
  shoreAgree (xs:=[⟨213697,3375,2427079,78355869706972127684,17354⟩]) (by decide +kernel)

private theorem pass_Vent6k9_8 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2427080 2627080 0 7 :=
  shoreAgree (xs:=[⟨215051,3387,2489579,79431183922290568096,0⟩,⟨214808,3281,2558329,80556883060550074213,0⟩,⟨216253,3293,2627079,81722606794902549307,0⟩]) (by decide +kernel)

theorem edge_Vent6k9 : CoverF 9 7 227000 95936 26801 95936 1 7 2436451 3215 46314885805031513216589 2416080 2627080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k9_0 pass_Vent6k9_1) (CoverF.stack pass_Vent6k9_2 pass_Vent6k9_3)) (CoverF.stack (CoverF.stack pass_Vent6k9_4 pass_Vent6k9_5) (CoverF.stack pass_Vent6k9_6 pass_Vent6k9_7))) pass_Vent6k9_8)
private def ns_Vent6k10 : List Node := [⟨2064,12799267⟩,⟨2698,13005680⟩,⟨4178,13710106⟩,⟨5657,14557232⟩,⟨7630,15811739⟩,⟨7698,15857880⟩,⟨8305,15890259⟩,⟨9207,16085837⟩,⟨10108,16413367⟩,⟨11311,17001722⟩,⟨12212,17527523⟩,⟨13414,18314333⟩,⟨14616,19176455⟩,⟨16219,20414139⟩,⟨17908,21799398⟩,⟨20162,23741717⟩,⟨22415,25760291⟩,⟨25421,28537727⟩,⟨27674,30665236⟩,⟨30680,33548318⟩,⟨33685,36468726⟩,⟨37692,40406540⟩,⟨40227,42917363⟩,⟨43607,46283341⟩,⟨46987,49665997⟩,⟨51495,54197789⟩,⟨59383,62168253⟩,⟨63890,66739507⟩,⟨69901,72850477⟩,⟨76036,79148962⟩,⟨112847,117061029⟩]
theorem card_Vent6k10 : Timber.Fir.StreamCard 9 7 1 6 227000 96726 27109 2389930 3156 47411837496019740723320 := by
  have hp : Timber.Fir.pageMix 9 7 227000 96726 2389930 3156 1589 12734923 ns_Vent6k10=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k10_0 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 0 0 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83326050090817583915,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_1 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 1 1 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83328385349066151390,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_2 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 2 2 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83330720932190952085,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_3 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 3 3 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83333057001756351685,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_4 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 4 4 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83335393396219004485,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_5 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 5 5 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83337730277235829045,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_6 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 6 6 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83340067483232630485,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_7 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2638080 7 7 :=
  shoreAgree (xs:=[⟨215116,3204,2638079,83342405175897194926,15713⟩]) (by decide +kernel)

private theorem pass_Vent6k10_8 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2638080 2838080 0 7 :=
  shoreAgree (xs:=[⟨216557,3210,2713079,84621644844807330401,0⟩,⟨218203,3225,2791204,85971209569362820765,0⟩,⟨219196,3234,2838079,86790350908424858499,0⟩]) (by decide +kernel)

theorem edge_Vent6k10 : CoverF 9 7 227000 96726 27109 96726 1 7 2389930 3156 47411837496019740723320 2627080 2838080 0 7 :=
  (CoverF.join (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k10_0 pass_Vent6k10_1) (CoverF.stack pass_Vent6k10_2 pass_Vent6k10_3)) (CoverF.stack (CoverF.stack pass_Vent6k10_4 pass_Vent6k10_5) (CoverF.stack pass_Vent6k10_6 pass_Vent6k10_7))) pass_Vent6k10_8)
private def ns_Vent6k11 : List Node := [⟨1387,13670771⟩,⟨1863,13960696⟩,⟨2755,14692180⟩,⟨3946,15802983⟩,⟨7071,18907892⟩,⟨11239,23152340⟩,⟨11894,23216554⟩,⟨12769,23478064⟩,⟨13643,23878622⟩,⟨14810,24561767⟩,⟨15684,25152311⟩,⟨16851,26016106⟩,⟨18017,26942885⟩,⟨19573,28251194⟩,⟨21213,29693880⟩,⟨23400,31688690⟩,⟨25587,33740121⟩,⟨28503,36535337⟩,⟨30690,38663628⟩,⟨33606,41531652⟩,⟨36522,44425304⟩,⟨40411,48313220⟩,⟨46151,54093001⟩,⟨53806,61850245⟩,⟨61460,69641467⟩,⟨71666,80063813⟩,⟨79320,87896415⟩,⟨89526,98355067⟩,⟨99732,108825345⟩,⟨113341,122799108⟩]
theorem card_Vent6k11 : Timber.Fir.StreamCard 9 7 1 6 227000 97150 25474 1005197 190 52375780865107094471081 := by
  have hp : Timber.Fir.pageMix 9 7 227000 97150 1005197 190 1030 13576039 ns_Vent6k11=true := by decide +kernel
  refine Timber.Fir.streamCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  change q≤6 at ht
  interval_cases q <;> decide +kernel

private theorem pass_Vent6k11_0 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 0 0 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86220401323787308713,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_1 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 1 1 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86222787823389535089,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_2 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 2 2 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86225174817718651129,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_3 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 3 3 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86227562143124720159,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_4 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 4 4 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86229949963372729459,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_5 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 5 5 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86232338114781625569,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_6 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 6 6 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86234726761147531083,15782⟩]) (by decide +kernel)

private theorem pass_Vent6k11_7 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 7 7 :=
  shoreAgree (xs:=[⟨169957,190,2853184,86237115738695992093,15782⟩]) (by decide +kernel)

theorem edge_Vent6k11 : CoverF 9 7 227000 97150 25474 97150 1 7 1005197 190 52375780865107094471081 2838080 2853185 0 7 :=
  (CoverF.stack (CoverF.stack (CoverF.stack pass_Vent6k11_0 pass_Vent6k11_1) (CoverF.stack pass_Vent6k11_2 pass_Vent6k11_3)) (CoverF.stack (CoverF.stack pass_Vent6k11_4 pass_Vent6k11_5) (CoverF.stack pass_Vent6k11_6 pass_Vent6k11_7)))
end Pine71.Bevel
end
