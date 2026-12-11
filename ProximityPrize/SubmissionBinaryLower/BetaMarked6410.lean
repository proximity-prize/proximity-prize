import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedCapture6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
open B6407GradedShear
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

private theorem moments_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private theorem source_chunk_0 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel
private theorem source_sum_256 : affineMoments 1048575 6200 21500 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [zero_add,affineMoments] using source_chunk_0
private theorem source_chunk_256 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel
private theorem source_sum_512 : affineMoments 1048575 6200 21500 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  rw [show 512=256+256 from rfl, moments_add, source_sum_256, source_chunk_256]
  decide +kernel
private theorem source_chunk_512 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel
private theorem source_sum_768 : affineMoments 1048575 6200 21500 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  rw [show 768=512+256 from rfl, moments_add, source_sum_512, source_chunk_512]
  decide +kernel
private theorem source_chunk_768 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel
private theorem source_sum_1024 : affineMoments 1048575 6200 21500 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  rw [show 1024=768+256 from rfl, moments_add, source_sum_768, source_chunk_768]
  decide +kernel
private theorem source_chunk_1024 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel
private theorem source_sum_1280 : affineMoments 1048575 6200 21500 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  rw [show 1280=1024+256 from rfl, moments_add, source_sum_1024, source_chunk_1024]
  decide +kernel
private theorem source_chunk_1280 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel
private theorem source_sum_1536 : affineMoments 1048575 6200 21500 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  rw [show 1536=1280+256 from rfl, moments_add, source_sum_1280, source_chunk_1280]
  decide +kernel
private theorem source_chunk_1536 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel
private theorem source_sum_1792 : affineMoments 1048575 6200 21500 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  rw [show 1792=1536+256 from rfl, moments_add, source_sum_1536, source_chunk_1536]
  decide +kernel
private theorem source_chunk_1792 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel
private theorem source_sum_2048 : affineMoments 1048575 6200 21500 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  rw [show 2048=1792+256 from rfl, moments_add, source_sum_1792, source_chunk_1792]
  decide +kernel
private theorem source_chunk_2048 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel
private theorem source_sum_2304 : affineMoments 1048575 6200 21500 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  rw [show 2304=2048+256 from rfl, moments_add, source_sum_2048, source_chunk_2048]
  decide +kernel
private theorem source_chunk_2304 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel
private theorem source_sum_2560 : affineMoments 1048575 6200 21500 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  rw [show 2560=2304+256 from rfl, moments_add, source_sum_2304, source_chunk_2304]
  decide +kernel
private theorem source_chunk_2560 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel
private theorem source_sum_2816 : affineMoments 1048575 6200 21500 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by
  rw [show 2816=2560+256 from rfl, moments_add, source_sum_2560, source_chunk_2560]
  decide +kernel
private theorem source_chunk_2816 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel
private theorem source_sum_3072 : affineMoments 1048575 6200 21500 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by
  rw [show 3072=2816+256 from rfl, moments_add, source_sum_2816, source_chunk_2816]
  decide +kernel
private theorem source_chunk_3072 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel
private theorem source_sum_3328 : affineMoments 1048575 6200 21500 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by
  rw [show 3328=3072+256 from rfl, moments_add, source_sum_3072, source_chunk_3072]
  decide +kernel
private theorem source_chunk_3328 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel
private theorem source_sum_3584 : affineMoments 1048575 6200 21500 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by
  rw [show 3584=3328+256 from rfl, moments_add, source_sum_3328, source_chunk_3328]
  decide +kernel
private theorem source_chunk_3584 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel
private theorem source_sum_3840 : affineMoments 1048575 6200 21500 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by
  rw [show 3840=3584+256 from rfl, moments_add, source_sum_3584, source_chunk_3584]
  decide +kernel
private theorem source_chunk_3840 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel
private theorem source_sum_4096 : affineMoments 1048575 6200 21500 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by
  rw [show 4096=3840+256 from rfl, moments_add, source_sum_3840, source_chunk_3840]
  decide +kernel
private theorem source_chunk_4096 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel
private theorem source_sum_4352 : affineMoments 1048575 6200 21500 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by
  rw [show 4352=4096+256 from rfl, moments_add, source_sum_4096, source_chunk_4096]
  decide +kernel
private theorem source_chunk_4352 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel
private theorem source_sum_4608 : affineMoments 1048575 6200 21500 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by
  rw [show 4608=4352+256 from rfl, moments_add, source_sum_4352, source_chunk_4352]
  decide +kernel
private theorem source_chunk_4608 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (4608+d)) = ![1212544,5743400192,0,6022382984626304,28532880490799947712,0,0,0] := by decide +kernel
private theorem source_sum_4864 : affineMoments 1048575 6200 21500 4864 = ![11831680,38358306560,0,40221542121998720,146708074889990331200,0,0,0] := by
  rw [show 4864=4608+256 from rfl, moments_add, source_sum_4608, source_chunk_4608]
  decide +kernel
private theorem source_chunk_4864 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (4864+d)) = ![1278080,6380934400,0,6690885098012800,33412189421243899840,0,0,0] := by decide +kernel
private theorem source_sum_5120 : affineMoments 1048575 6200 21500 5120 = ![13109760,44739240960,0,46912427220011520,180120264311234231040,0,0,0] := by
  rw [show 5120=4864+256 from rfl, moments_add, source_sum_4864, source_chunk_4864]
  decide +kernel
private theorem source_chunk_5120 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (5120+d)) = ![1343616,7052023040,0,7394571533156480,38818401162162560960,0,0,0] := by decide +kernel
private theorem source_sum_5376 : affineMoments 1048575 6200 21500 5376 = ![14453376,51791264000,0,54306998753168000,218938665473396792000,0,0,0] := by
  rw [show 5376=5120+256 from rfl, moments_add, source_sum_5120, source_chunk_5120]
  decide +kernel
private theorem source_chunk_5376 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (5376+d)) = ![1409152,7756666112,0,8133442290057344,44778537272665448384,0,0,0] := by decide +kernel
private theorem source_sum_5632 : affineMoments 1048575 6200 21500 5632 = ![15862528,59547930112,0,62440441043225344,263717202746062240384,0,0,0] := by
  rw [show 5632=5376+256 from rfl, moments_add, source_sum_5376, source_chunk_5376]
  decide +kernel
private theorem source_chunk_5632 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (5632+d)) = ![1474688,8494863616,0,8907497368715392,51319619311862079424,0,0,0] := by decide +kernel
private theorem source_sum_5888 : affineMoments 1048575 6200 21500 5888 = ![17337216,68042793728,0,71347938411940736,315036822057924319808,0,0,0] := by
  rw [show 5888=5632+256 from rfl, moments_add, source_sum_5632, source_chunk_5632]
  decide +kernel
private theorem source_chunk_5888 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (5888+d)) = ![1540224,9266615552,0,9716736769130624,58468668838861971392,0,0,0] := by decide +kernel
private theorem source_sum_6144 : affineMoments 1048575 6200 21500 6144 = ![18877440,77309409280,0,81064675181071360,373505490896786291200,0,0,0] := by
  rw [show 6144=5888+256 from rfl, moments_add, source_sum_5888, source_chunk_5888]
  decide +kernel
private theorem source_chunk_6144 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (6144+d)) = ![1585760,9945265220,0,10428351567433840,65411603812150172450,0,0,0] := by decide +kernel
private theorem source_sum_6400 : affineMoments 1048575 6200 21500 6400 = ![20463200,87254674500,0,91493026748505200,438917094708936463650,0,0,0] := by
  rw [show 6400=6144+256 from rfl, moments_add, source_sum_6144, source_chunk_6144]
  decide +kernel
private theorem source_chunk_6400 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (6400+d)) = ![1587328,10361283456,0,10864577879555200,70927621552503340800,0,0,0] := by decide +kernel
private theorem source_sum_6656 : affineMoments 1048575 6200 21500 6656 = ![22050528,97615957956,0,102357604628060400,509844716261439804450,0,0,0] := by
  rw [show 6656=6400+256 from rfl, moments_add, source_sum_6400, source_chunk_6400]
  decide +kernel
private theorem source_chunk_6656 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (6656+d)) = ![1587328,10767639424,0,11290672588700800,76599366931978796800,0,0,0] := by decide +kernel
private theorem source_sum_6912 : affineMoments 1048575 6200 21500 6912 = ![23637856,108383597380,0,113648277216761200,586444083193418601250,0,0,0] := by
  rw [show 6912=6656+256 from rfl, moments_add, source_sum_6656, source_chunk_6656]
  decide +kernel
private theorem source_chunk_6912 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (6912+d)) = ![1587328,11173995392,0,11716767297846400,82489272802536800000,0,0,0] := by decide +kernel
private theorem source_sum_7168 : affineMoments 1048575 6200 21500 7168 = ![25225184,119557592772,0,125365044514607600,668933355995955401250,0,0,0] := by
  rw [show 7168=6912+256 from rfl, moments_add, source_sum_6912, source_chunk_6912]
  decide +kernel
private theorem source_chunk_7168 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (7168+d)) = ![1587328,11580351360,0,12142862006992000,88597339164177350400,0,0,0] := by decide +kernel
private theorem source_sum_7424 : affineMoments 1048575 6200 21500 7424 = ![26812512,131137944132,0,137507906521599600,757530695160132751650,0,0,0] := by
  rw [show 7424=7168+256 from rfl, moments_add, source_sum_7168, source_chunk_7168]
  decide +kernel
private theorem source_chunk_7424 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (7424+d)) = ![1587328,11986707328,0,12568956716137600,94923566016900448000,0,0,0] := by decide +kernel
private theorem source_sum_7680 : affineMoments 1048575 6200 21500 7680 = ![28399840,143124651460,0,150076863237737200,852454261177033199650,0,0,0] := by
  rw [show 7680=7424+256 from rfl, moments_add, source_sum_7424, source_chunk_7424]
  decide +kernel
private theorem source_chunk_7680 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (7680+d)) = ![1587328,12393063296,0,12995051425283200,101467953360706092800,0,0,0] := by decide +kernel
private theorem source_sum_7936 : affineMoments 1048575 6200 21500 7936 = ![29987168,155517714756,0,163071914663020400,953922214537739292450,0,0,0] := by
  rw [show 7936=7680+256 from rfl, moments_add, source_sum_7680, source_chunk_7680]
  decide +kernel
private theorem source_chunk_7936 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (7936+d)) = ![1587328,12799419264,0,13421146134428800,108230501195594284800,0,0,0] := by decide +kernel
private theorem source_sum_8192 : affineMoments 1048575 6200 21500 8192 = ![31574496,168317134020,0,176493060797449200,1062152715733333577250,0,0,0] := by
  rw [show 8192=7936+256 from rfl, moments_add, source_sum_7936, source_chunk_7936]
  decide +kernel
private theorem source_chunk_8192 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (8192+d)) = ![1587328,13205775232,0,13847240843574400,115211209521565024000,0,0,0] := by decide +kernel
private theorem source_sum_8448 : affineMoments 1048575 6200 21500 8448 = ![33161824,181522909252,0,190340301641023600,1177363925254898601250,0,0,0] := by
  rw [show 8448=8192+256 from rfl, moments_add, source_sum_8192, source_chunk_8192]
  decide +kernel
private theorem source_chunk_8448 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (8448+d)) = ![1587328,13612131200,0,14273335552720000,122410078338618310400,0,0,0] := by decide +kernel
private theorem source_sum_8704 : affineMoments 1048575 6200 21500 8704 = ![34749152,195135040452,0,204613637193743600,1299774003593516911650,0,0,0] := by
  rw [show 8704=8448+256 from rfl, moments_add, source_sum_8448, source_chunk_8448]
  decide +kernel
private theorem source_chunk_8704 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (8704+d)) = ![1587328,14018487168,0,14699430261865600,129827107646754144000,0,0,0] := by decide +kernel
private theorem source_sum_8960 : affineMoments 1048575 6200 21500 8960 = ![36336480,209153527620,0,219313067455609200,1429601111240271055650,0,0,0] := by
  rw [show 8960=8704+256 from rfl, moments_add, source_sum_8704, source_chunk_8704]
  decide +kernel
private theorem source_chunk_8960 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (8960+d)) = ![1587328,14424843136,0,15125524971011200,137462297445972524800,0,0,0] := by decide +kernel
private theorem source_sum_9216 : affineMoments 1048575 6200 21500 9216 = ![37923808,223578370756,0,234438592426620400,1567063408686243580450,0,0,0] := by
  rw [show 9216=8960+256 from rfl, moments_add, source_sum_8960, source_chunk_8960]
  decide +kernel
private theorem source_chunk_9216 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (9216+d)) = ![1587328,14831199104,0,15551619680156800,145315647736273452800,0,0,0] := by decide +kernel
private theorem source_sum_9472 : affineMoments 1048575 6200 21500 9472 = ![39511136,238409569860,0,249990212106777200,1712379056422517033250,0,0,0] := by
  rw [show 9472=9216+256 from rfl, moments_add, source_sum_9216, source_chunk_9216]
  decide +kernel
private theorem source_chunk_9472 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (9472+d)) = ![1587328,15237555072,0,15977714389302400,153387158517656928000,0,0,0] := by decide +kernel
private theorem source_sum_9728 : affineMoments 1048575 6200 21500 9728 = ![41098464,253647124932,0,265967926496079600,1865766214940173961250,0,0,0] := by
  rw [show 9728=9472+256 from rfl, moments_add, source_sum_9472, source_chunk_9472]
  decide +kernel
private theorem source_chunk_9728 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (9728+d)) = ![1587328,15643911040,0,16403809098448000,161676829790122950400,0,0,0] := by decide +kernel
private theorem source_sum_9984 : affineMoments 1048575 6200 21500 9984 = ![42685792,269291035972,0,282371735594527600,2027443044730296911650,0,0,0] := by
  rw [show 9984=9728+256 from rfl, moments_add, source_sum_9728, source_chunk_9728]
  decide +kernel
private theorem source_chunk_9984 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (9984+d)) = ![1587328,16050267008,0,16829903807593600,170184661553671520000,0,0,0] := by decide +kernel
private theorem source_sum_10240 : affineMoments 1048575 6200 21500 10240 = ![44273120,285341302980,0,299201639402121200,2197627706283968431650,0,0,0] := by
  rw [show 10240=9984+256 from rfl, moments_add, source_sum_9984, source_chunk_9984]
  decide +kernel
private theorem source_chunk_10240 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (10240+d)) = ![1587328,16456622976,0,17255998516739200,178910653808302636800,0,0,0] := by decide +kernel
private theorem source_sum_10496 : affineMoments 1048575 6200 21500 10496 = ![45860448,301797925956,0,316457637918860400,2376538360092271068450,0,0,0] := by
  rw [show 10496=10240+256 from rfl, moments_add, source_sum_10240, source_chunk_10240]
  decide +kernel
private theorem source_chunk_10496 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (10496+d)) = ![1587328,16862978944,0,17682093225884800,187854806554016300800,0,0,0] := by decide +kernel
private theorem source_sum_10752 : affineMoments 1048575 6200 21500 10752 = ![47447776,318660904900,0,334139731144745200,2564393166646287369250,0,0,0] := by
  rw [show 10752=10496+256 from rfl, moments_add, source_sum_10496, source_chunk_10496]
  decide +kernel
private theorem source_chunk_10752 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (10752+d)) = ![1587328,17269334912,0,18108187935030400,197017119790812512000,0,0,0] := by decide +kernel
private theorem source_sum_11008 : affineMoments 1048575 6200 21500 11008 = ![49035104,335930239812,0,352247919079775600,2761410286437099881250,0,0,0] := by
  rw [show 11008=10752+256 from rfl, moments_add, source_sum_10752, source_chunk_10752]
  decide +kernel
private theorem source_chunk_11008 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (11008+d)) = ![1587328,17675690880,0,18534282644176000,206397593518691270400,0,0,0] := by decide +kernel
private theorem source_sum_11264 : affineMoments 1048575 6200 21500 11264 = ![50622432,353605930692,0,370782201723951600,2967807879955791151650,0,0,0] := by
  rw [show 11264=11008+256 from rfl, moments_add, source_sum_11008, source_chunk_11008]
  decide +kernel
private theorem source_chunk_11264 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (11264+d)) = ![1587328,18082046848,0,18960377353321600,215996227737652576000,0,0,0] := by decide +kernel
private theorem source_sum_11520 : affineMoments 1048575 6200 21500 11520 = ![52209760,371687977540,0,389742579077273200,3183804107693443727650,0,0,0] := by
  rw [show 11520=11264+256 from rfl, moments_add, source_sum_11264, source_chunk_11264]
  decide +kernel
private theorem source_chunk_11520 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (11520+d)) = ![1587328,18488402816,0,19386472062467200,225813022447696428800,0,0,0] := by decide +kernel
private theorem source_sum_11776 : affineMoments 1048575 6200 21500 11776 = ![53797088,390176380356,0,409129051139740400,3409617130141140156450,0,0,0] := by
  rw [show 11776=11520+256 from rfl, moments_add, source_sum_11520, source_chunk_11520]
  decide +kernel
private theorem source_chunk_11776 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (11776+d)) = ![1587328,18894758784,0,19812566771612800,235847977648822828800,0,0,0] := by decide +kernel
private theorem source_sum_12032 : affineMoments 1048575 6200 21500 12032 = ![55384416,409071139140,0,428941617911353200,3645465107789962985250,0,0,0] := by
  rw [show 12032=11776+256 from rfl, moments_add, source_sum_11776, source_chunk_11776]
  decide +kernel
private theorem source_chunk_12032 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (12032+d)) = ![1587328,19301114752,0,20238661480758400,246101093341031776000,0,0,0] := by decide +kernel
private theorem source_sum_12288 : affineMoments 1048575 6200 21500 12288 = ![56971744,428372253892,0,449180279392111600,3891566201130994761250,0,0,0] := by
  rw [show 12288=12032+256 from rfl, moments_add, source_sum_12032, source_chunk_12032]
  decide +kernel
private theorem source_chunk_12288 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (12288+d)) = ![1587328,19707470720,0,20664756189904000,256572369524323270400,0,0,0] := by decide +kernel
private theorem source_sum_12544 : affineMoments 1048575 6200 21500 12544 = ![58559072,448079724612,0,469845035582015600,4148138570655318031650,0,0,0] := by
  rw [show 12544=12288+256 from rfl, moments_add, source_sum_12288, source_chunk_12288]
  decide +kernel
private theorem source_chunk_12544 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (12544+d)) = ![1587328,20113826688,0,21090850899049600,267261806198697312000,0,0,0] := by decide +kernel
private theorem source_sum_12800 : affineMoments 1048575 6200 21500 12800 = ![60146400,468193551300,0,490935886481065200,4415400376854015343650,0,0,0] := by
  rw [show 12800=12544+256 from rfl, moments_add, source_sum_12544, source_chunk_12544]
  decide +kernel
private theorem source_chunk_12800 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (12800+d)) = ![1587328,20520182656,0,21516945608195200,278169403364153900800,0,0,0] := by decide +kernel
private theorem source_sum_13056 : affineMoments 1048575 6200 21500 13056 = ![61733728,488713733956,0,512452832089260400,4693569780218169244450,0,0,0] := by
  rw [show 13056=12800+256 from rfl, moments_add, source_sum_12800, source_chunk_12800]
  decide +kernel
private theorem source_chunk_13056 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (13056+d)) = ![1587328,20926538624,0,21943040317340800,289295161020693036800,0,0,0] := by decide +kernel
private theorem source_sum_13312 : affineMoments 1048575 6200 21500 13312 = ![63321056,509640272580,0,534395872406601200,4982864941238862281250,0,0,0] := by
  rw [show 13312=13056+256 from rfl, moments_add, source_sum_13056, source_chunk_13056]
  decide +kernel
private theorem source_chunk_13312 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (13312+d)) = ![1587328,21332894592,0,22369135026486400,300639079168314720000,0,0,0] := by decide +kernel
private theorem source_sum_13568 : affineMoments 1048575 6200 21500 13568 = ![64908384,530973167172,0,556765007433087600,5283504020407177001250,0,0,0] := by
  rw [show 13568=13312+256 from rfl, moments_add, source_sum_13312, source_chunk_13312]
  decide +kernel
private theorem source_chunk_13568 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (13568+d)) = ![1587328,21739250560,0,22795229735632000,312201157807018950400,0,0,0] := by decide +kernel
private theorem source_sum_13824 : affineMoments 1048575 6200 21500 13824 = ![66495712,552712417732,0,579560237168719600,5595705178214195951650,0,0,0] := by
  rw [show 13824=13568+256 from rfl, moments_add, source_sum_13568, source_chunk_13568]
  decide +kernel
private theorem source_chunk_13824 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (13824+d)) = ![1587328,22145606528,0,23221324444777600,323981396936805728000,0,0,0] := by decide +kernel
private theorem source_sum_14080 : affineMoments 1048575 6200 21500 14080 = ![68083040,574858024260,0,602781561613497200,5919686575151001679650,0,0,0] := by
  rw [show 14080=13824+256 from rfl, moments_add, source_sum_13824, source_chunk_13824]
  decide +kernel
private theorem source_chunk_14080 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (14080+d)) = ![1587328,22551962496,0,23647419153923200,335979796557675052800,0,0,0] := by decide +kernel
private theorem source_sum_14336 : affineMoments 1048575 6200 21500 14336 = ![69670368,597409986756,0,626428980767420400,6255666371708676732450,0,0,0] := by
  rw [show 14336=14080+256 from rfl, moments_add, source_sum_14080, source_chunk_14080]
  decide +kernel
private theorem source_chunk_14336 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (14336+d)) = ![1587328,22958318464,0,24073513863068800,348196356669626924800,0,0,0] := by decide +kernel
private theorem source_sum_14592 : affineMoments 1048575 6200 21500 14592 = ![71257696,620368305220,0,650502494630489200,6603862728378303657250,0,0,0] := by
  rw [show 14592=14336+256 from rfl, moments_add, source_sum_14336, source_chunk_14336]
  decide +kernel
private theorem source_chunk_14592 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (14592+d)) = ![1587328,23364674432,0,24499608572214400,360631077272661344000,0,0,0] := by decide +kernel
private theorem source_sum_14848 : affineMoments 1048575 6200 21500 14848 = ![72845024,643732979652,0,675002103202703600,6964493805650965001250,0,0,0] := by
  rw [show 14848=14592+256 from rfl, moments_add, source_sum_14592, source_chunk_14592]
  decide +kernel
private theorem source_chunk_14848 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (14848+d)) = ![1587328,23771030400,0,24925703281360000,373283958366778310400,0,0,0] := by decide +kernel
private theorem source_sum_15104 : affineMoments 1048575 6200 21500 15104 = ![74432352,667504010052,0,699927806484063600,7337777764017743311650,0,0,0] := by
  rw [show 15104=14848+256 from rfl, moments_add, source_sum_14848, source_chunk_14848]
  decide +kernel
private theorem source_chunk_15104 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (15104+d)) = ![1587328,24177386368,0,25351797990505600,386154999951977824000,0,0,0] := by decide +kernel
private theorem source_sum_15360 : affineMoments 1048575 6200 21500 15360 = ![76019680,691681396420,0,725279604474569200,7723932763969721135650,0,0,0] := by
  rw [show 15360=15104+256 from rfl, moments_add, source_sum_15104, source_chunk_15104]
  decide +kernel
private theorem source_chunk_15360 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (15360+d)) = ![1587328,24583742336,0,25777892699651200,399244202028259884800,0,0,0] := by decide +kernel
private theorem source_sum_15616 : affineMoments 1048575 6200 21500 15616 = ![77607008,716265138756,0,751057497174220400,8123176965997981020450,0,0,0] := by
  rw [show 15616=15360+256 from rfl, moments_add, source_sum_15360, source_chunk_15360]
  decide +kernel
private theorem source_chunk_15616 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (15616+d)) = ![1587328,24990098304,0,26203987408796800,412551564595624492800,0,0,0] := by decide +kernel
private theorem source_sum_15872 : affineMoments 1048575 6200 21500 15872 = ![79194336,741255237060,0,777261484583017200,8535728530593605513250,0,0,0] := by
  rw [show 15872=15616+256 from rfl, moments_add, source_sum_15616, source_chunk_15616]
  decide +kernel
private theorem source_chunk_15872 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (15872+d)) = ![1587328,25396454272,0,26630082117942400,426077087654071648000,0,0,0] := by decide +kernel
private theorem source_sum_16128 : affineMoments 1048575 6200 21500 16128 = ![80781664,766651691332,0,803891566700959600,8961805618247677161250,0,0,0] := by
  rw [show 16128=15872+256 from rfl, moments_add, source_sum_15872, source_chunk_15872]
  decide +kernel
private theorem source_chunk_16128 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (16128+d)) = ![1587328,25802810240,0,27056176827088000,439820771203601350400,0,0,0] := by decide +kernel
private theorem source_sum_16384 : affineMoments 1048575 6200 21500 16384 = ![82368992,792454501572,0,830947743528047600,9401626389451278511650,0,0,0] := by
  rw [show 16384=16128+256 from rfl, moments_add, source_sum_16128, source_chunk_16128]
  decide +kernel
private theorem source_chunk_16384 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (16384+d)) = ![1587328,26209166208,0,27482271536233600,453782615244213600000,0,0,0] := by decide +kernel
private theorem source_sum_16640 : affineMoments 1048575 6200 21500 16640 = ![83956320,818663667780,0,858430015064281200,9855409004695492111650,0,0,0] := by
  rw [show 16640=16384+256 from rfl, moments_add, source_sum_16384, source_chunk_16384]
  decide +kernel
private theorem source_chunk_16640 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (16640+d)) = ![1587328,26615522176,0,27908366245379200,467962619775908396800,0,0,0] := by decide +kernel
private theorem source_sum_16896 : affineMoments 1048575 6200 21500 16896 = ![85543648,845279189956,0,886338381309660400,10323371624471400508450,0,0,0] := by
  rw [show 16896=16640+256 from rfl, moments_add, source_sum_16640, source_chunk_16640]
  decide +kernel
private theorem source_chunk_16896 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (16896+d)) = ![1587328,27021878144,0,28334460954524800,482360784798685740800,0,0,0] := by decide +kernel
private theorem source_sum_17152 : affineMoments 1048575 6200 21500 17152 = ![87130976,872301068100,0,914672842264185200,10805732409270086249250,0,0,0] := by
  rw [show 17152=16896+256 from rfl, moments_add, source_sum_16896, source_chunk_16896]
  decide +kernel
private theorem source_chunk_17152 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (17152+d)) = ![1587328,27428234112,0,28760555663670400,496977110312545632000,0,0,0] := by decide +kernel
private theorem source_sum_17408 : affineMoments 1048575 6200 21500 17408 = ![88718304,899729302212,0,943433397927855600,11302709519582631881250,0,0,0] := by
  rw [show 17408=17152+256 from rfl, moments_add, source_sum_17152, source_chunk_17152]
  decide +kernel
private theorem source_chunk_17408 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (17408+d)) = ![1587328,27834590080,0,29186650372816000,511811596317488070400,0,0,0] := by decide +kernel
private theorem source_sum_17664 : affineMoments 1048575 6200 21500 17664 = ![90305632,927563892292,0,972620048300671600,11814521115900119951650,0,0,0] := by
  rw [show 17664=17408+256 from rfl, moments_add, source_sum_17408, source_chunk_17408]
  decide +kernel
private theorem source_chunk_17664 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (17664+d)) = ![1587328,28240946048,0,29612745081961600,526864242813513056000,0,0,0] := by decide +kernel
private theorem source_sum_17920 : affineMoments 1048575 6200 21500 17920 = ![91892960,955804838340,0,1002232793382633200,12341385358713633007650,0,0,0] := by
  rw [show 17920=17664+256 from rfl, moments_add, source_sum_17664, source_chunk_17664]
  decide +kernel
private theorem source_chunk_17920 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (17920+d)) = ![1587328,28647302016,0,30038839791107200,542135049800620588800,0,0,0] := by decide +kernel
private theorem source_sum_18176 : affineMoments 1048575 6200 21500 18176 = ![93480288,984452140356,0,1032271633173740400,12883520408514253596450,0,0,0] := by
  rw [show 18176=17920+256 from rfl, moments_add, source_sum_17920, source_chunk_17920]
  decide +kernel
private theorem source_chunk_18176 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (18176+d)) = ![1587328,29053657984,0,30464934500252800,557624017278810668800,0,0,0] := by decide +kernel
private theorem source_sum_18432 : affineMoments 1048575 6200 21500 18432 = ![95067616,1013505798340,0,1062736567673993200,13441144425793064265250,0,0,0] := by
  rw [show 18432=18176+256 from rfl, moments_add, source_sum_18176, source_chunk_18176]
  decide +kernel
private theorem source_chunk_18432 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (18432+d)) = ![1587328,29460013952,0,30891029209398400,573331145248083296000,0,0,0] := by decide +kernel
private theorem source_sum_18688 : affineMoments 1048575 6200 21500 18688 = ![96654944,1042965812292,0,1093627596883391600,14014475571041147561250,0,0,0] := by
  rw [show 18688=18432+256 from rfl, moments_add, source_sum_18432, source_chunk_18432]
  decide +kernel
private theorem source_chunk_18688 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (18688+d)) = ![1587328,29866369920,0,31317123918544000,589256433708438470400,0,0,0] := by decide +kernel
private theorem source_sum_18944 : affineMoments 1048575 6200 21500 18944 = ![98242272,1072832182212,0,1124944720801935600,14603732004749586031650,0,0,0] := by
  rw [show 18944=18688+256 from rfl, moments_add, source_sum_18688, source_chunk_18688]
  decide +kernel
private theorem source_chunk_18944 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (18944+d)) = ![1587328,30272725888,0,31743218627689600,605399882659876192000,0,0,0] := by decide +kernel
private theorem source_sum_19200 : affineMoments 1048575 6200 21500 19200 = ![99829600,1103104908100,0,1156687939429625200,15209131887409462223650,0,0,0] := by
  rw [show 19200=18944+256 from rfl, moments_add, source_sum_18944, source_chunk_18944]
  decide +kernel
private theorem source_chunk_19200 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (19200+d)) = ![1587328,30679081856,0,32169313336835200,621761492102396460800,0,0,0] := by decide +kernel
private theorem source_sum_19456 : affineMoments 1048575 6200 21500 19456 = ![101416928,1133783989956,0,1188857252766460400,15830893379511858684450,0,0,0] := by
  rw [show 19456=19200+256 from rfl, moments_add, source_sum_19200, source_chunk_19200]
  decide +kernel
private theorem source_chunk_19456 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (19456+d)) = ![1587328,31085437824,0,32595408045980800,638341262035999276800,0,0,0] := by decide +kernel
private theorem source_sum_19712 : affineMoments 1048575 6200 21500 19712 = ![103004256,1164869427780,0,1221452660812441200,16469234641547857961250,0,0,0] := by
  rw [show 19712=19456+256 from rfl, moments_add, source_sum_19456, source_chunk_19456]
  decide +kernel
private theorem source_chunk_19712 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (19712+d)) = ![1587328,31491793792,0,33021502755126400,655139192460684640000,0,0,0] := by decide +kernel
private theorem source_sum_19968 : affineMoments 1048575 6200 21500 19968 = ![104591584,1196361221572,0,1254474163567567600,17124373834008542601250,0,0,0] := by
  rw [show 19968=19712+256 from rfl, moments_add, source_sum_19712, source_chunk_19712]
  decide +kernel
private theorem source_chunk_19968 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (19968+d)) = ![1587328,31898149760,0,33447597464272000,672155283376452550400,0,0,0] := by decide +kernel
private theorem source_sum_20224 : affineMoments 1048575 6200 21500 20224 = ![106178912,1228259371332,0,1287921761031839600,17796529117384995151650,0,0,0] := by
  rw [show 20224=19968+256 from rfl, moments_add, source_sum_19968, source_chunk_19968]
  decide +kernel
private theorem source_chunk_20224 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (20224+d)) = ![1587328,32304505728,0,33873692173417600,689389534783303008000,0,0,0] := by decide +kernel
private theorem source_sum_20480 : affineMoments 1048575 6200 21500 20480 = ![107766240,1260563877060,0,1321795453205257200,18485918652168298159650,0,0,0] := by
  rw [show 20480=20224+256 from rfl, moments_add, source_sum_20224, source_chunk_20224]
  decide +kernel
private theorem source_chunk_20480 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (20480+d)) = ![1587328,32710861696,0,34299786882563200,706841946681236012800,0,0,0] := by decide +kernel
private theorem source_sum_20736 : affineMoments 1048575 6200 21500 20736 = ![109353568,1293274738756,0,1356095240087820400,19192760598849534172450,0,0,0] := by
  rw [show 20736=20480+256 from rfl, moments_add, source_sum_20480, source_chunk_20480]
  decide +kernel
private theorem source_chunk_20736 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (20736+d)) = ![1587328,33117217664,0,34725881591708800,724512519070251564800,0,0,0] := by decide +kernel
private theorem source_sum_20992 : affineMoments 1048575 6200 21500 20992 = ![110940896,1326391956420,0,1390821121679529200,19917273117919785737250,0,0,0] := by
  rw [show 20992=20736+256 from rfl, moments_add, source_sum_20736, source_chunk_20736]
  decide +kernel
private theorem source_chunk_20992 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (20992+d)) = ![1587328,33523573632,0,35151976300854400,742401251950349664000,0,0,0] := by decide +kernel
private theorem source_sum_21248 : affineMoments 1048575 6200 21500 21248 = ![112528224,1359915530052,0,1425973097980383600,20659674369870135401250,0,0,0] := by
  rw [show 21248=20992+256 from rfl, moments_add, source_sum_20992, source_chunk_20992]
  decide +kernel
private theorem source_chunk_21248 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (21248+d)) = ![1587322,33929800586,37188,35577935729144954,760505236467487997711,838470620091811,799628768,86768] := by decide +kernel
private theorem source_sum_21504 : affineMoments 1048575 6200 21500 21504 = ![114115546,1393845330638,37188,1461551033709528554,21420179606337623398961,838470620091811,799628768,86768] := by
  rw [show 21504=21248+256 from rfl, moments_add, source_sum_21248, source_chunk_21248]
  decide +kernel
private theorem source_chunk_21504 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (21504+d)) = ![1553664,33606684672,202908672,35239124462518016,762252304863086501184,4611128918949157184,4397520029952,34983581952] := by decide +kernel
private theorem source_sum_21760 : affineMoments 1048575 6200 21500 21760 = ![115669210,1427452015310,202945860,1496790158172046570,22182431911200709900145,4611967389569248995,4398319658720,34983668720] := by
  rw [show 21760=21504+256 from rfl, moments_add, source_sum_21504, source_chunk_21504]
  decide +kernel
private theorem source_chunk_21760 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (21760+d)) = ![1488128,32570003456,575251456,34152086473424640,747480226134619069760,13210366955989309760,12598401501440,230495197440] := by decide +kernel
private theorem source_sum_22016 : affineMoments 1048575 6200 21500 22016 = ![117157338,1460022018766,778197316,1530942244645471210,22929912137335328969905,17822334345558558755,16996721160160,265478866160] := by
  rw [show 22016=21760+256 from rfl, moments_add, source_sum_21760, source_chunk_21760]
  decide +kernel
private theorem source_chunk_22016 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (22016+d)) = ![1422592,31499767808,914039808,33029864162574080,731372479926905625920,21230400431562905920,20246909913344,595054041344] := by decide +kernel
private theorem source_sum_22272 : affineMoments 1048575 6200 21500 22272 = ![118579930,1491521786574,1692237124,1563972108808045290,23661284617262234595825,39052734777121464675,37243631073504,860532907504] := by
  rw [show 22272=22016+256 from rfl, moments_add, source_sum_22016, source_chunk_22016]
  decide +kernel
private theorem source_chunk_22272 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (22272+d)) = ![1357056,30395977728,1219273728,31872457529966336,713902044680836652352,28644207786560428352,27317275461888,1102890309888] := by decide +kernel
private theorem source_sum_22528 : affineMoments 1048575 6200 21500 22528 = ![119936986,1521917764302,2911510852,1595844566338011626,24375186661943071248177,67696942563681893027,64560906535392,1963423217392] := by
  rw [show 22528=22272+256 from rfl, moments_add, source_sum_22272, source_chunk_22272]
  decide +kernel
private theorem source_chunk_22528 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (22528+d)) = ![1291520,29258633216,1490953216,30679866575601408,695041898837302631744,35424767461872359744,33783728343296,1728234199296] := by decide +kernel
private theorem source_sum_22784 : affineMoments 1048575 6200 21500 22784 = ![121228506,1551176397518,4402464068,1626524432913613034,25070228560780373879921,103121710025554252771,98344634878688,3691657416688] := by
  rw [show 22784=22528+256 from rfl, moments_add, source_sum_22528, source_chunk_22528]
  decide +kernel
private theorem source_chunk_22784 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (22784+d)) = ![1225984,28087734272,1729078272,29452091299479296,674765020837194046784,41545057898389182784,39620498753792,2445315905792] := by decide +kernel
private theorem source_sum_23040 : affineMoments 1048575 6200 21500 23040 = ![122454490,1579264131790,6131542340,1655976524213092330,25744993581617567926705,144666767923943435555,137965133632480,6136973322480] := by
  rw [show 23040=22784+256 from rfl, moments_add, source_sum_22784, source_chunk_22784]
  decide +kernel
private theorem source_chunk_23040 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (23040+d)) = ![1160448,26883280896,1933648896,28189131701600000,653044389121401380160,46978057537001380160,44801816889600,3228365625600] := by decide +kernel
private theorem source_sum_23296 : affineMoments 1048575 6200 21500 23296 = ![123614938,1606147412686,8065191236,1684165655914692330,26398037970738969306865,191644825460944815715,182766950522080,9365338948080] := by
  rw [show 23296=23040+256 from rfl, moments_add, source_sum_23040, source_chunk_23040]
  decide +kernel
private theorem source_chunk_23296 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (23296+d)) = ![1094912,25645273088,2104665088,26890987781963520,629852982130815114560,51696744818599434560,49301912946944,4051613554944] := by decide +kernel
private theorem source_sum_23552 : affineMoments 1048575 6200 21500 23552 = ![124709850,1631792685774,10169856324,1711056643696655850,27027890952869784421425,243341570279544250275,232068863469024,13416952503024] := by
  rw [show 23552=23296+256 from rfl, moments_add, source_sum_23296, source_chunk_23296]
  decide +kernel
private theorem source_chunk_23552 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (23552+d)) = ![1029376,24373710848,2242126848,25557659540569856,605163778306325732672,55674098184073828672,53095017122048,4889289890048] := by decide +kernel
private theorem source_sum_23808 : affineMoments 1048575 6200 21500 23808 = ![125739226,1656166396622,12411983172,1736614303237225706,27633054731176110154097,299015668463618078947,285163880591072,18306242393072] := by
  rw [show 23808=23552+256 from rfl, moments_add, source_sum_23552, source_chunk_23552]
  decide +kernel
private theorem source_chunk_23808 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (23808+d)) = ![963840,23068594176,2346034176,24189146977419008,578949756088823717184,58883096074315045184,56155359611136,5715624827136] := by decide +kernel
private theorem source_sum_24064 : affineMoments 1048575 6200 21500 24064 = ![126703066,1679234990798,14758017348,1760803450214644714,28212004487264933871281,357898764537933124131,341319240202208,24021867220208] := by
  rw [show 24064=23808+256 from rfl, moments_add, source_sum_23808, source_chunk_23808]
  decide +kernel
private theorem source_chunk_24064 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (24064+d)) = ![898304,21729923072,2416387072,22785450092510976,551183893919199550784,61296716930213566784,58457170610432,6504848562432] := by decide +kernel
private theorem source_sum_24320 : affineMoments 1048575 6200 21500 24320 = ![127601370,1700964913870,17174404420,1783588900307155690,28763188381184133422065,419195481468146690915,399776410812640,30526715782640] := by
  rw [show 24320=24064+256 from rfl, moments_add, source_sum_24064, source_chunk_24064]
  decide +kernel
private theorem source_chunk_24320 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (24320+d)) = ![832768,20357697536,2453185536,21346568885845760,521839170238343716160,62887939192659876160,59974680316160,7231191292160] := by decide +kernel
private theorem source_sum_24576 : affineMoments 1048575 6200 21500 24576 = ![128434138,1721322611406,19627589956,1804935469193001450,29285027551422477138225,482083420660806567075,459751091128800,37757907074800] := by
  rw [show 24576=24320+256 from rfl, moments_add, source_sum_24320, source_chunk_24320]
  decide +kernel
private theorem source_chunk_24576 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (24576+d)) = ![767232,18951917568,2456429568,19872503357423360,490888563487146696000,63629741302544456000,60682118924544,7868883212544] := by decide +kernel
private theorem source_sum_24832 : affineMoments 1048575 6200 21500 24832 = ![129201370,1740274528974,22084019524,1824807972550424810,29775916114909623834225,545713161963351023075,520433210053344,45626790287344] := by
  rw [show 24832=24576+256 from rfl, moments_add, source_sum_24576, source_chunk_24576]
  decide +kernel
private theorem source_chunk_24832 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (24832+d)) = ![701696,17512583168,2426119168,18363253507243776,458305052106498972992,63495101700757788992,60553716631808,8392154519808] := by decide +kernel
private theorem source_sum_25088 : affineMoments 1048575 6200 21500 25088 = ![129903066,1757787112142,24510138692,1843171226057668586,30234221167016122807217,609208263664108812067,580986926685152,54018944807152] := by
  rw [show 25088=24832+256 from rfl, moments_add, source_sum_24832, source_chunk_24832]
  decide +kernel
private theorem source_chunk_25088 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (25088+d)) = ![636160,16039694336,2362254336,16818819335307008,424061614537291029824,62456998828190357824,59563703634176,8775235410176] := by decide +kernel
private theorem source_sum_25344 : affineMoments 1048575 6200 21500 25344 = ![130539226,1773826806478,26872393028,1859990045392975594,30658282781553413837041,671665262492299169891,640550630319328,62794180217328] := by
  rw [show 25344=25088+256 from rfl, moments_add, source_sum_25088, source_chunk_25088]
  decide +kernel
private theorem source_chunk_25344 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (25344+d)) = ![570624,14533251072,2264835072,15239200841613056,388131229220413349184,60488411125732645184,57686310127872,8992356079872] := by decide +kernel
private theorem source_sum_25600 : affineMoments 1048575 6200 21500 25600 = ![131109850,1788360057550,29137228100,1875229246234588650,31046414010773827186225,732153673618031815075,698236940447200,71786536297200] := by
  rw [show 25600=25344+256 from rfl, moments_add, source_sum_25344, source_chunk_25344]
  decide +kernel
private theorem source_chunk_25600 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (25600+d)) = ![505088,12993253376,2133861376,13624398026161920,350486874596756413760,57562317034275133760,54895766309120,9017746725120] := by decide +kernel
private theorem source_sum_25856 : affineMoments 1048575 6200 21500 25856 = ![131614938,1801353310926,31271089476,1888853644260750570,31396900885370583599985,789715990652306948835,753132706756320,80804283022320] := by
  rw [show 25856=25600+256 from rfl, moments_add, source_sum_25600, source_chunk_25600]
  decide +kernel
private theorem source_chunk_25856 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (25856+d)) = ![439552,11419701248,1969333248,11974410888953600,311101529107210706240,53651694994708306240,51166302374144,8825637542144] := by decide +kernel
private theorem source_sum_26112 : affineMoments 1048575 6200 21500 26112 = ![132054490,1812773012174,33240422724,1900828055149704170,31708002414477794306225,843367685647015255075,804299009130464,89629920564464] := by
  rw [show 26112=25856+256 from rfl, moments_add, source_sum_25856, source_chunk_25856]
  decide +kernel
private theorem source_chunk_26112 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (26112+d)) = ![374016,9812594688,1771250688,10289239429988096,269948171192666709312,48729523447922645312,46472148519168,8390258727168] := by decide +kernel
private theorem source_sum_26368 : affineMoments 1048575 6200 21500 26368 = ![132428506,1822585606862,35011673412,1911117294579692266,31977950585670461015537,892097209094937900387,850771157649632,98020179291632] := by
  rw [show 26368=26112+256 from rfl, moments_add, source_sum_26112, source_chunk_26112]
  decide +kernel
private theorem source_chunk_26368 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (26368+d)) = ![308480,8171933696,1539613696,8568883649265408,226999779294014905664,42768780834808633664,40787534940416,7685840476416] := by decide +kernel
private theorem source_sum_26624 : affineMoments 1048575 6200 21500 26624 = ![132736986,1830757540558,36551287108,1919686178228957674,32204950364964475921201,934865989929746534051,891558692590048,105706019768048] := by
  rw [show 26624=26368+256 from rfl, moments_add, source_sum_26368, source_chunk_26368]
  decide +kernel
private theorem source_chunk_26624 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (26624+d)) = ![242944,6497718272,1274422272,6813343546785536,182229331852145777984,35742445596256753984,34086691834112,6686612986112] := by decide +kernel
private theorem source_sum_26880 : affineMoments 1048575 6200 21500 26880 = ![132979930,1837255258830,37825709380,1926499521775743210,32387179696816621699185,970608435526003288035,925645384424160,112392632754160] := by
  rw [show 26880=26624+256 from rfl, moments_add, source_sum_26624, source_chunk_26624]
  decide +kernel
private theorem source_chunk_26880 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (26880+d)) = ![177408,4789948416,975676416,5022619122548480,135609807307949808960,27623496173157488960,26343849396480,5366806452480] := by decide +kernel
private theorem source_sum_27136 : affineMoments 1048575 6200 21500 27136 = ![133157338,1842045207246,38801385796,1931522140898291690,32522789504124571508145,998231931699160776995,951989233820640,117759439206640] := by
  rw [show 27136=26880+256 from rfl, moments_add, source_sum_26880, source_chunk_26880]
  decide +kernel
private theorem source_chunk_27136 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (27136+d)) = ![111872,3048624128,643376128,3196710376554240,87114184102317481280,18384911006401321280,17533237823744,3700651071744] := by decide +kernel
private theorem source_sum_27392 : affineMoments 1048575 6200 21500 27392 = ![133269210,1845093831374,39444761924,1934718851274845930,32609903688226888989425,1016616842705562098275,969522471644384,121460090278384] := by
  rw [show 27392=27136+256 from rfl, moments_add, source_sum_27136, source_chunk_27136]
  decide +kernel
private theorem source_chunk_27392 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6200 21500 (27392+d)) = ![46336,1273745408,277521408,1335617308802816,36715440676139277632,7999668536878733632,7629087312128,1662377040128] := by decide +kernel
private theorem source_sum_27648 : affineMoments 1048575 6200 21500 27648 = ![133315546,1846367576782,39722283332,1936054468583648746,32646619128903028267057,1024616511242440831907,977151558956512,123122467318512] := by
  rw [show 27648=27392+256 from rfl, moments_add, source_sum_27392, source_chunk_27392]
  decide +kernel
private theorem source_chunk_27648 : (∑ d∈Finset.range 53,affineMomentAt 1048575 6200 21500 (27648+d)) = ![1405,38869568,8662068,40757648579404,1127567627331410243,251278182874224243,239637828888,53403366888] := by decide +kernel
theorem source_moments : affineMoments 1048575 6200 21500 27701 = ![133316951,1846406446350,39730945400,1936095226232228150,32647746696530359677300,1024867789425315056150,977391196785400,123175870685400] := by
  rw [show 27701=27648+53 from rfl, moments_add, source_sum_27648, source_chunk_27648]
  decide +kernel

private theorem cofactor_chunk_0 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel
private theorem cofactor_sum_256 : affineMoments 1048575 6199 21496 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by
  simpa only [zero_add,affineMoments] using cofactor_chunk_0
private theorem cofactor_chunk_256 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel
private theorem cofactor_sum_512 : affineMoments 1048575 6199 21496 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by
  rw [show 512=256+256 from rfl, moments_add, cofactor_sum_256, cofactor_chunk_256]
  decide +kernel
private theorem cofactor_chunk_512 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel
private theorem cofactor_sum_768 : affineMoments 1048575 6199 21496 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by
  rw [show 768=512+256 from rfl, moments_add, cofactor_sum_512, cofactor_chunk_512]
  decide +kernel
private theorem cofactor_chunk_768 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel
private theorem cofactor_sum_1024 : affineMoments 1048575 6199 21496 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by
  rw [show 1024=768+256 from rfl, moments_add, cofactor_sum_768, cofactor_chunk_768]
  decide +kernel
private theorem cofactor_chunk_1024 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel
private theorem cofactor_sum_1280 : affineMoments 1048575 6199 21496 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by
  rw [show 1280=1024+256 from rfl, moments_add, cofactor_sum_1024, cofactor_chunk_1024]
  decide +kernel
private theorem cofactor_chunk_1280 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel
private theorem cofactor_sum_1536 : affineMoments 1048575 6199 21496 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by
  rw [show 1536=1280+256 from rfl, moments_add, cofactor_sum_1280, cofactor_chunk_1280]
  decide +kernel
private theorem cofactor_chunk_1536 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel
private theorem cofactor_sum_1792 : affineMoments 1048575 6199 21496 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by
  rw [show 1792=1536+256 from rfl, moments_add, cofactor_sum_1536, cofactor_chunk_1536]
  decide +kernel
private theorem cofactor_chunk_1792 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel
private theorem cofactor_sum_2048 : affineMoments 1048575 6199 21496 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by
  rw [show 2048=1792+256 from rfl, moments_add, cofactor_sum_1792, cofactor_chunk_1792]
  decide +kernel
private theorem cofactor_chunk_2048 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel
private theorem cofactor_sum_2304 : affineMoments 1048575 6199 21496 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by
  rw [show 2304=2048+256 from rfl, moments_add, cofactor_sum_2048, cofactor_chunk_2048]
  decide +kernel
private theorem cofactor_chunk_2304 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel
private theorem cofactor_sum_2560 : affineMoments 1048575 6199 21496 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by
  rw [show 2560=2304+256 from rfl, moments_add, cofactor_sum_2304, cofactor_chunk_2304]
  decide +kernel
private theorem cofactor_chunk_2560 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel
private theorem cofactor_sum_2816 : affineMoments 1048575 6199 21496 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by
  rw [show 2816=2560+256 from rfl, moments_add, cofactor_sum_2560, cofactor_chunk_2560]
  decide +kernel
private theorem cofactor_chunk_2816 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel
private theorem cofactor_sum_3072 : affineMoments 1048575 6199 21496 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by
  rw [show 3072=2816+256 from rfl, moments_add, cofactor_sum_2816, cofactor_chunk_2816]
  decide +kernel
private theorem cofactor_chunk_3072 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel
private theorem cofactor_sum_3328 : affineMoments 1048575 6199 21496 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by
  rw [show 3328=3072+256 from rfl, moments_add, cofactor_sum_3072, cofactor_chunk_3072]
  decide +kernel
private theorem cofactor_chunk_3328 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel
private theorem cofactor_sum_3584 : affineMoments 1048575 6199 21496 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by
  rw [show 3584=3328+256 from rfl, moments_add, cofactor_sum_3328, cofactor_chunk_3328]
  decide +kernel
private theorem cofactor_chunk_3584 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel
private theorem cofactor_sum_3840 : affineMoments 1048575 6199 21496 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by
  rw [show 3840=3584+256 from rfl, moments_add, cofactor_sum_3584, cofactor_chunk_3584]
  decide +kernel
private theorem cofactor_chunk_3840 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel
private theorem cofactor_sum_4096 : affineMoments 1048575 6199 21496 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by
  rw [show 4096=3840+256 from rfl, moments_add, cofactor_sum_3840, cofactor_chunk_3840]
  decide +kernel
private theorem cofactor_chunk_4096 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel
private theorem cofactor_sum_4352 : affineMoments 1048575 6199 21496 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by
  rw [show 4352=4096+256 from rfl, moments_add, cofactor_sum_4096, cofactor_chunk_4096]
  decide +kernel
private theorem cofactor_chunk_4352 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel
private theorem cofactor_sum_4608 : affineMoments 1048575 6199 21496 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by
  rw [show 4608=4352+256 from rfl, moments_add, cofactor_sum_4352, cofactor_chunk_4352]
  decide +kernel
private theorem cofactor_chunk_4608 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (4608+d)) = ![1212544,5743400192,0,6022382984626304,28532880490799947712,0,0,0] := by decide +kernel
private theorem cofactor_sum_4864 : affineMoments 1048575 6199 21496 4864 = ![11831680,38358306560,0,40221542121998720,146708074889990331200,0,0,0] := by
  rw [show 4864=4608+256 from rfl, moments_add, cofactor_sum_4608, cofactor_chunk_4608]
  decide +kernel
private theorem cofactor_chunk_4864 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (4864+d)) = ![1278080,6380934400,0,6690885098012800,33412189421243899840,0,0,0] := by decide +kernel
private theorem cofactor_sum_5120 : affineMoments 1048575 6199 21496 5120 = ![13109760,44739240960,0,46912427220011520,180120264311234231040,0,0,0] := by
  rw [show 5120=4864+256 from rfl, moments_add, cofactor_sum_4864, cofactor_chunk_4864]
  decide +kernel
private theorem cofactor_chunk_5120 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (5120+d)) = ![1343616,7052023040,0,7394571533156480,38818401162162560960,0,0,0] := by decide +kernel
private theorem cofactor_sum_5376 : affineMoments 1048575 6199 21496 5376 = ![14453376,51791264000,0,54306998753168000,218938665473396792000,0,0,0] := by
  rw [show 5376=5120+256 from rfl, moments_add, cofactor_sum_5120, cofactor_chunk_5120]
  decide +kernel
private theorem cofactor_chunk_5376 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (5376+d)) = ![1409152,7756666112,0,8133442290057344,44778537272665448384,0,0,0] := by decide +kernel
private theorem cofactor_sum_5632 : affineMoments 1048575 6199 21496 5632 = ![15862528,59547930112,0,62440441043225344,263717202746062240384,0,0,0] := by
  rw [show 5632=5376+256 from rfl, moments_add, cofactor_sum_5376, cofactor_chunk_5376]
  decide +kernel
private theorem cofactor_chunk_5632 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (5632+d)) = ![1474688,8494863616,0,8907497368715392,51319619311862079424,0,0,0] := by decide +kernel
private theorem cofactor_sum_5888 : affineMoments 1048575 6199 21496 5888 = ![17337216,68042793728,0,71347938411940736,315036822057924319808,0,0,0] := by
  rw [show 5888=5632+256 from rfl, moments_add, cofactor_sum_5632, cofactor_chunk_5632]
  decide +kernel
private theorem cofactor_chunk_5888 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (5888+d)) = ![1540224,9266615552,0,9716736769130624,58468668838861971392,0,0,0] := by decide +kernel
private theorem cofactor_sum_6144 : affineMoments 1048575 6199 21496 6144 = ![18877440,77309409280,0,81064675181071360,373505490896786291200,0,0,0] := by
  rw [show 6144=5888+256 from rfl, moments_add, cofactor_sum_5888, cofactor_chunk_5888]
  decide +kernel
private theorem cofactor_chunk_6144 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (6144+d)) = ![1585560,9944005420,0,10427030573888740,65403282174829492550,0,0,0] := by decide +kernel
private theorem cofactor_sum_6400 : affineMoments 1048575 6199 21496 6400 = ![20463000,87253414700,0,91491705754960100,438908773071615783750,0,0,0] := by
  rw [show 6400=6144+256 from rfl, moments_add, cofactor_sum_6144, cofactor_chunk_6144]
  decide +kernel
private theorem cofactor_chunk_6400 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (6400+d)) = ![1587072,10359612544,0,10862825804591872,70916184293293071744,0,0,0] := by decide +kernel
private theorem cofactor_sum_6656 : affineMoments 1048575 6199 21496 6656 = ![22050072,97613027244,0,102354531559551972,509824957364908855494,0,0,0] := by
  rw [show 6656=6400+256 from rfl, moments_add, cofactor_sum_6400, cofactor_chunk_6400]
  decide +kernel
private theorem cofactor_chunk_6656 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (6656+d)) = ![1587072,10765902976,0,11288851794326272,76587015017811746176,0,0,0] := by decide +kernel
private theorem cofactor_sum_6912 : affineMoments 1048575 6199 21496 6912 = ![23637144,108378930220,0,113643383353878244,586411972382720601670,0,0,0] := by
  rw [show 6912=6656+256 from rfl, moments_add, cofactor_sum_6656, cofactor_chunk_6656]
  decide +kernel
private theorem cofactor_chunk_6912 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (6912+d)) = ![1587072,11172193408,0,11714877784060672,82475971049074433408,0,0,0] := by decide +kernel
private theorem cofactor_sum_7168 : affineMoments 1048575 6199 21496 7168 = ![25224216,119551123628,0,125358261137938916,668887943431795035078,0,0,0] := by
  rw [show 7168=6912+256 from rfl, moments_add, cofactor_sum_6912, cofactor_chunk_6912]
  decide +kernel
private theorem cofactor_chunk_7168 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (7168+d)) = ![1587072,11578483840,0,12140903773795072,88583052387081133440,0,0,0] := by decide +kernel
private theorem cofactor_sum_7424 : affineMoments 1048575 6199 21496 7424 = ![26811288,131129607468,0,137499164911733988,757470995818876168518,0,0,0] := by
  rw [show 7424=7168+256 from rfl, moments_add, cofactor_sum_7168, cofactor_chunk_7168]
  decide +kernel
private theorem cofactor_chunk_7424 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (7424+d)) = ![1587072,11984774272,0,12566929763529472,94908259031831846272,0,0,0] := by decide +kernel
private theorem cofactor_sum_7680 : affineMoments 1048575 6199 21496 7680 = ![28398360,143114381740,0,150066094675263460,852379254850708014790,0,0,0] := by
  rw [show 7680=7424+256 from rfl, moments_add, cofactor_sum_7424, cofactor_chunk_7424]
  decide +kernel
private theorem cofactor_chunk_7680 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (7680+d)) = ![1587072,12391064704,0,12992955753263872,101451590983326571904,0,0,0] := by decide +kernel
private theorem cofactor_sum_7936 : affineMoments 1048575 6199 21496 7936 = ![29985432,155505446444,0,163059050428527332,953830845834034586694,0,0,0] := by
  rw [show 7936=7680+256 from rfl, moments_add, cofactor_sum_7680, cofactor_chunk_7680]
  decide +kernel
private theorem cofactor_chunk_7936 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (7936+d)) = ![1587072,12797355136,0,13418981742998272,108213048241565310336,0,0,0] := by decide +kernel
private theorem cofactor_sum_8192 : affineMoments 1048575 6199 21496 8192 = ![31572504,168302801580,0,176478032171525604,1062043894075599897030,0,0,0] := by
  rw [show 8192=7936+256 from rfl, moments_add, cofactor_sum_7936, cofactor_chunk_7936]
  decide +kernel
private theorem cofactor_chunk_8192 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (8192+d)) = ![1587072,13203645568,0,13845007732732672,115192630806548061568,0,0,0] := by decide +kernel
private theorem cofactor_sum_8448 : affineMoments 1048575 6199 21496 8448 = ![33159576,181506447148,0,190323039904258276,1177236524882147958598,0,0,0] := by
  rw [show 8448=8192+256 from rfl, moments_add, cofactor_sum_8192, cofactor_chunk_8192]
  decide +kernel
private theorem cofactor_chunk_8448 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (8448+d)) = ![1587072,13609936000,0,14271033722467072,122390338678274825600,0,0,0] := by decide +kernel
private theorem cofactor_sum_8704 : affineMoments 1048575 6199 21496 8704 = ![34746648,195116383148,0,204594073626725348,1299626863560422784198,0,0,0] := by
  rw [show 8704=8448+256 from rfl, moments_add, cofactor_sum_8448, cofactor_chunk_8448]
  decide +kernel
private theorem cofactor_chunk_8704 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (8704+d)) = ![1587072,14016226432,0,14697059712201472,129806171856745602432,0,0,0] := by decide +kernel
private theorem cofactor_sum_8960 : affineMoments 1048575 6199 21496 8960 = ![36333720,209132609580,0,219291133338926820,1429433035417168386630,0,0,0] := by
  rw [show 8960=8704+256 from rfl, moments_add, cofactor_sum_8704, cofactor_chunk_8704]
  decide +kernel
private theorem cofactor_chunk_8960 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (8960+d)) = ![1587072,14422516864,0,15123085701935872,137440130341960392064,0,0,0] := by decide +kernel
private theorem cofactor_sum_9216 : affineMoments 1048575 6199 21496 9216 = ![37920792,223555126444,0,234414219040862692,1566873165759128778694,0,0,0] := by
  rw [show 9216=8960+256 from rfl, moments_add, cofactor_sum_8960, cofactor_chunk_8960]
  decide +kernel
private theorem cofactor_chunk_9216 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (9216+d)) = ![1587072,14828807296,0,15549111691670272,145292214133919194496,0,0,0] := by decide +kernel
private theorem cofactor_sum_9472 : affineMoments 1048575 6199 21496 9472 = ![39507864,238383933740,0,249963330732532964,1712165379893047973190,0,0,0] := by
  rw [show 9472=9216+256 from rfl, moments_add, cofactor_sum_9216, cofactor_chunk_9216]
  decide +kernel
private theorem cofactor_chunk_9472 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (9472+d)) = ![1587072,15235097728,0,15975137681404672,153362423232622009728,0,0,0] := by decide +kernel
private theorem cofactor_sum_9728 : affineMoments 1048575 6199 21496 9728 = ![41094936,253619031468,0,265938468413937636,1865527803125669982918,0,0,0] := by
  rw [show 9728=9472+256 from rfl, moments_add, cofactor_sum_9472, cofactor_chunk_9472]
  decide +kernel
private theorem cofactor_chunk_9728 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (9728+d)) = ![1587072,15641388160,0,16401163671139072,161650757638068837760,0,0,0] := by decide +kernel
private theorem cofactor_sum_9984 : affineMoments 1048575 6199 21496 9984 = ![42682008,269260419628,0,282339632085076708,2027178560763738820678,0,0,0] := by
  rw [show 9984=9728+256 from rfl, moments_add, cofactor_sum_9728, cofactor_chunk_9728]
  decide +kernel
private theorem cofactor_chunk_9984 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (9984+d)) = ![1587072,16047678592,0,16827189660873472,170157217350259678592,0,0,0] := by decide +kernel
private theorem cofactor_sum_10240 : affineMoments 1048575 6199 21496 10240 = ![44269080,285308098220,0,299166821745950180,2197335778113998499270,0,0,0] := by
  rw [show 10240=9984+256 from rfl, moments_add, cofactor_sum_9984, cofactor_chunk_9984]
  decide +kernel
private theorem cofactor_chunk_10240 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (10240+d)) = ![1587072,16453969024,0,17253215650607872,178881802369194532224,0,0,0] := by decide +kernel
private theorem cofactor_sum_10496 : affineMoments 1048575 6199 21496 10496 = ![45856152,301762067244,0,316420037396558052,2376217580483193031494,0,0,0] := by
  rw [show 10496=10240+256 from rfl, moments_add, cofactor_sum_10240, cofactor_chunk_10240]
  decide +kernel
private theorem cofactor_chunk_10496 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (10496+d)) = ![1587072,16860259456,0,17679241640342272,187824512694873398656,0,0,0] := by decide +kernel
private theorem cofactor_sum_10752 : affineMoments 1048575 6199 21496 10752 = ![47443224,318622326700,0,334099279036900324,2564042093178066430150,0,0,0] := by
  rw [show 10752=10496+256 from rfl, moments_add, cofactor_sum_10496, cofactor_chunk_10496]
  decide +kernel
private theorem cofactor_chunk_10752 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (10752+d)) = ![1587072,17266549888,0,18105267630076672,196985348327296277888,0,0,0] := by decide +kernel
private theorem cofactor_sum_11008 : affineMoments 1048575 6199 21496 11008 = ![49030296,335888876588,0,352204546666976996,2761027441505362708038,0,0,0] := by
  rw [show 11008=10752+256 from rfl, moments_add, cofactor_sum_10752, cofactor_chunk_10752]
  decide +kernel
private theorem cofactor_chunk_11008 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (11008+d)) = ![1587072,17672840320,0,18531293619811072,206364309266463169920,0,0,0] := by decide +kernel
private theorem cofactor_sum_11264 : affineMoments 1048575 6199 21496 11264 = ![50617368,353561716908,0,370735840286788068,2967391750771825877958,0,0,0] := by
  rw [show 11264=11008+256 from rfl, moments_add, cofactor_sum_11008, cofactor_chunk_11008]
  decide +kernel
private theorem cofactor_chunk_11264 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (11264+d)) = ![1587072,18079130752,0,18957319609545472,215961395512374074752,0,0,0] := by decide +kernel
private theorem cofactor_sum_11520 : affineMoments 1048575 6199 21496 11520 = ![52204440,371640847660,0,389693159896333540,3183353146284199952710,0,0,0] := by
  rw [show 11520=11264+256 from rfl, moments_add, cofactor_sum_11264, cofactor_chunk_11264]
  decide +kernel
private theorem cofactor_chunk_11520 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (11520+d)) = ![1587072,18485421184,0,19383345599279872,225776607065028992384,0,0,0] := by decide +kernel
private theorem cofactor_sum_11776 : affineMoments 1048575 6199 21496 11776 = ![53791512,390126268844,0,409076505495613412,3409129753349228945094,0,0,0] := by
  rw [show 11776=11520+256 from rfl, moments_add, cofactor_sum_11520, cofactor_chunk_11520]
  decide +kernel
private theorem cofactor_chunk_11776 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (11776+d)) = ![1587072,18891711616,0,19809371589014272,235809943924427922816,0,0,0] := by decide +kernel
private theorem cofactor_sum_12032 : affineMoments 1048575 6199 21496 12032 = ![55378584,409017980460,0,428885877084627684,3644939697273656867910,0,0,0] := by
  rw [show 12032=11776+256 from rfl, moments_add, cofactor_sum_11776, cofactor_chunk_11776]
  decide +kernel
private theorem cofactor_chunk_12032 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (12032+d)) = ![1587072,19298002048,0,20235397578748672,246061406090570866048,0,0,0] := by decide +kernel
private theorem cofactor_sum_12288 : affineMoments 1048575 6199 21496 12288 = ![56965656,428315982508,0,449121274663376356,3891001103364227733958,0,0,0] := by
  rw [show 12288=12032+256 from rfl, moments_add, cofactor_sum_12032, cofactor_chunk_12032]
  decide +kernel
private theorem cofactor_chunk_12288 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (12288+d)) = ![1587072,19704292480,0,20661423568483072,256530993563457822080,0,0,0] := by decide +kernel
private theorem cofactor_sum_12544 : affineMoments 1048575 6199 21496 12544 = ![58552728,448020274988,0,469782698231859428,4147532096927685556038,0,0,0] := by
  rw [show 12544=12288+256 from rfl, moments_add, cofactor_sum_12288, cofactor_chunk_12288]
  decide +kernel
private theorem cofactor_chunk_12544 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (12544+d)) = ![1587072,20110582912,0,21087449558217472,267218706343088790912,0,0,0] := by decide +kernel
private theorem cofactor_sum_12800 : affineMoments 1048575 6199 21496 12800 = ![60139800,468130857900,0,490870147790076900,4414750803270774346950,0,0,0] := by
  rw [show 12800=12544+256 from rfl, moments_add, cofactor_sum_12544, cofactor_chunk_12544]
  decide +kernel
private theorem cofactor_chunk_12800 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (12800+d)) = ![1587072,20516873344,0,21513475547951872,278124544429463772544,0,0,0] := by decide +kernel
private theorem cofactor_sum_13056 : affineMoments 1048575 6199 21496 13056 = ![61726872,488647731244,0,512383623338028772,4692875347700238119494,0,0,0] := by
  rw [show 13056=12800+256 from rfl, moments_add, cofactor_sum_12800, cofactor_chunk_12800]
  decide +kernel
private theorem cofactor_chunk_13056 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (13056+d)) = ![1587072,20923163776,0,21939501537686272,289248507822582766976,0,0,0] := by decide +kernel
private theorem cofactor_sum_13312 : affineMoments 1048575 6199 21496 13312 = ![63313944,509570895020,0,534323124875715044,4982123855522820886470,0,0,0] := by
  rw [show 13312=13056+256 from rfl, moments_add, cofactor_sum_13056, cofactor_chunk_13056]
  decide +kernel
private theorem cofactor_chunk_13312 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (13312+d)) = ![1587072,21329454208,0,22365527527420672,300590596522445774208,0,0,0] := by decide +kernel
private theorem cofactor_sum_13568 : affineMoments 1048575 6199 21496 13568 = ![64901016,530900349228,0,556688652403135716,5282714452045266660678,0,0,0] := by
  rw [show 13568=13312+256 from rfl, moments_add, cofactor_sum_13312, cofactor_chunk_13312]
  decide +kernel
private theorem cofactor_chunk_13568 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (13568+d)) = ![1587072,21735744640,0,22791553517155072,312150810529052794240,0,0,0] := by decide +kernel
private theorem cofactor_sum_13824 : affineMoments 1048575 6199 21496 13824 = ![66488088,552636093868,0,579480205920290788,5594865262574319454918,0,0,0] := by
  rw [show 13824=13568+256 from rfl, moments_add, cofactor_sum_13568, cofactor_chunk_13568]
  decide +kernel
private theorem cofactor_chunk_13824 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (13824+d)) = ![1587072,22142035072,0,23217579506889472,323929149842403827072,0,0,0] := by decide +kernel
private theorem cofactor_sum_14080 : affineMoments 1048575 6199 21496 14080 = ![68075160,574778128940,0,602697785427180260,5918794412416723281990,0,0,0] := by
  rw [show 14080=13824+256 from rfl, moments_add, cofactor_sum_13824, cofactor_chunk_13824]
  decide +kernel
private theorem cofactor_chunk_14080 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (14080+d)) = ![1587072,22548325504,0,23643605496623872,335925614462498872704,0,0,0] := by decide +kernel
private theorem cofactor_sum_14336 : affineMoments 1048575 6199 21496 14336 = ![69662232,597326454444,0,626341390923804132,6254720026879222154694,0,0,0] := by
  rw [show 14336=14080+256 from rfl, moments_add, cofactor_sum_14080, cofactor_chunk_14080]
  decide +kernel
private theorem cofactor_chunk_14336 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (14336+d)) = ![1587072,22954615936,0,24069631486358272,348140204389337931136,0,0,0] := by decide +kernel
private theorem cofactor_sum_14592 : affineMoments 1048575 6199 21496 14592 = ![71249304,620281070380,0,650411022410162404,6602860231268560085830,0,0,0] := by
  rw [show 14592=14336+256 from rfl, moments_add, cofactor_sum_14336, cofactor_chunk_14336]
  decide +kernel
private theorem cofactor_chunk_14592 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (14592+d)) = ![1587072,23360906368,0,24495657476092672,360572919622921002368,0,0,0] := by decide +kernel
private theorem cofactor_sum_14848 : affineMoments 1048575 6199 21496 14848 = ![72836376,643641976748,0,674906679886255076,6963433150891481088198,0,0,0] := by
  rw [show 14848=14592+256 from rfl, moments_add, cofactor_sum_14592, cofactor_chunk_14592]
  decide +kernel
private theorem cofactor_chunk_14848 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (14848+d)) = ![1587072,23767196800,0,24921683465827072,373223760163248086400,0,0,0] := by decide +kernel
private theorem cofactor_sum_15104 : affineMoments 1048575 6199 21496 15104 = ![74423448,667409173548,0,699828363352082148,7336656911054729174598,0,0,0] := by
  rw [show 15104=14848+256 from rfl, moments_add, cofactor_sum_14848, cofactor_chunk_14848]
  decide +kernel
private theorem cofactor_chunk_15104 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (15104+d)) = ![1587072,24173487232,0,25347709455561472,386092726010319183232,0,0,0] := by decide +kernel
private theorem cofactor_sum_15360 : affineMoments 1048575 6199 21496 15360 = ![76010520,691582660780,0,725176072807643620,7722749637065048357830,0,0,0] := by
  rw [show 15360=15104+256 from rfl, moments_add, cofactor_sum_15104, cofactor_chunk_15104]
  decide +kernel
private theorem cofactor_chunk_15360 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (15360+d)) = ![1587072,24579777664,0,25773735445295872,399179817164134292864,0,0,0] := by decide +kernel
private theorem cofactor_sum_15616 : affineMoments 1048575 6199 21496 15616 = ![77597592,716162438444,0,750949808252939492,8121929454229182650694,0,0,0] := by
  rw [show 15616=15360+256 from rfl, moments_add, cofactor_sum_15360, cofactor_chunk_15360]
  decide +kernel
private theorem cofactor_chunk_15616 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (15616+d)) = ![1587072,24986068096,0,26199761435030272,412485033624693415296,0,0,0] := by decide +kernel
private theorem cofactor_sum_15872 : affineMoments 1048575 6199 21496 15872 = ![79184664,741148506540,0,777149569687969764,8534414487853876065990,0,0,0] := by
  rw [show 15872=15616+256 from rfl, moments_add, cofactor_sum_15616, cofactor_chunk_15616]
  decide +kernel
private theorem cofactor_chunk_15872 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (15872+d)) = ![1587072,25392358528,0,26625787424764672,426008375391996550528,0,0,0] := by decide +kernel
private theorem cofactor_sum_16128 : affineMoments 1048575 6199 21496 16128 = ![80771736,766540865068,0,803775357112734436,8960422863245872616518,0,0,0] := by
  rw [show 16128=15872+256 from rfl, moments_add, cofactor_sum_15872, cofactor_chunk_15872]
  decide +kernel
private theorem cofactor_chunk_16128 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (16128+d)) = ![1587072,25798648960,0,27051813414499072,439749842466043698560,0,0,0] := by decide +kernel
private theorem cofactor_sum_16384 : affineMoments 1048575 6199 21496 16384 = ![82358808,792339514028,0,830827170527233508,9400172705711916315078,0,0,0] := by
  rw [show 16384=16128+256 from rfl, moments_add, cofactor_sum_16128, cofactor_chunk_16128]
  decide +kernel
private theorem cofactor_chunk_16384 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (16384+d)) = ![1587072,26204939392,0,27477839404233472,453709434846834859392,0,0,0] := by decide +kernel
private theorem cofactor_sum_16640 : affineMoments 1048575 6199 21496 16640 = ![83945880,818544453420,0,858305009931466980,9853882140558751174470,0,0,0] := by
  rw [show 16640=16384+256 from rfl, moments_add, cofactor_sum_16384, cofactor_chunk_16384]
  decide +kernel
private theorem cofactor_chunk_16640 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (16640+d)) = ![1587072,26611229824,0,27903865393967872,467887152534370033024,0,0,0] := by decide +kernel
private theorem cofactor_sum_16896 : affineMoments 1048575 6199 21496 16896 = ![85532952,845155683244,0,886208875325434852,10321769293093121207494,0,0,0] := by
  rw [show 16896=16640+256 from rfl, moments_add, cofactor_sum_16640, cofactor_chunk_16640]
  decide +kernel
private theorem cofactor_chunk_16896 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (16896+d)) = ![1587072,27017520256,0,28329891383702272,482282995528649219456,0,0,0] := by decide +kernel
private theorem cofactor_sum_17152 : affineMoments 1048575 6199 21496 17152 = ![87120024,872173203500,0,914538766709137124,10804052288621770426950,0,0,0] := by
  rw [show 17152=16896+256 from rfl, moments_add, cofactor_sum_16896, cofactor_chunk_16896]
  decide +kernel
private theorem cofactor_chunk_17152 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (17152+d)) = ![1587072,27423810688,0,28755917373436672,496896963829672418688,0,0,0] := by decide +kernel
private theorem cofactor_sum_17408 : affineMoments 1048575 6199 21496 17408 = ![88707096,899597014188,0,943294684082573796,11300949252451442845638,0,0,0] := by
  rw [show 17408=17152+256 from rfl, moments_add, cofactor_sum_17152, cofactor_chunk_17152]
  decide +kernel
private theorem cofactor_chunk_17408 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (17408+d)) = ![1587072,27830101120,0,29181943363171072,511729057437439630720,0,0,0] := by decide +kernel
private theorem cofactor_sum_17664 : affineMoments 1048575 6199 21496 17664 = ![90294168,927427115308,0,972476627445744868,11812678309888882476358,0,0,0] := by
  rw [show 17664=17408+256 from rfl, moments_add, cofactor_sum_17408, cofactor_chunk_17408]
  decide +kernel
private theorem cofactor_chunk_17664 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (17664+d)) = ![1587072,28236391552,0,29607969352905472,526779276351950855552,0,0,0] := by decide +kernel
private theorem cofactor_sum_17920 : affineMoments 1048575 6199 21496 17920 = ![91881240,955663506860,0,1002084596798650340,12339457586240833331910,0,0,0] := by
  rw [show 17920=17664+256 from rfl, moments_add, cofactor_sum_17664, cofactor_chunk_17664]
  decide +kernel
private theorem cofactor_chunk_17920 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (17920+d)) = ![1587072,28642681984,0,30033995342639872,542047620573206093184,0,0,0] := by decide +kernel
private theorem cofactor_sum_18176 : affineMoments 1048575 6199 21496 18176 = ![93468312,984306188844,0,1032118592141290212,12881505206814039425094,0,0,0] := by
  rw [show 18176=17920+256 from rfl, moments_add, cofactor_sum_17920, cofactor_chunk_17920]
  decide +kernel
private theorem cofactor_chunk_18176 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (18176+d)) = ![1587072,29048972416,0,30460021332374272,557534090101205343616,0,0,0] := by decide +kernel
private theorem cofactor_sum_18432 : affineMoments 1048575 6199 21496 18432 = ![95055384,1013355161260,0,1062578613473664484,13439039296915244768710,0,0,0] := by
  rw [show 18432=18176+256 from rfl, moments_add, cofactor_sum_18176, cofactor_chunk_18176]
  decide +kernel
private theorem cofactor_chunk_18432 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (18432+d)) = ![1587072,29455262848,0,30886047322108672,573238684935948606848,0,0,0] := by decide +kernel
private theorem cofactor_sum_18688 : affineMoments 1048575 6199 21496 18688 = ![96642456,1042810424108,0,1093464660795773156,14012277981851193375558,0,0,0] := by
  rw [show 18688=18432+256 from rfl, moments_add, cofactor_sum_18432, cofactor_chunk_18432]
  decide +kernel
private theorem cofactor_chunk_18688 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (18688+d)) = ![1587072,29861553280,0,31312073311843072,589161405077435882880,0,0,0] := by decide +kernel
private theorem cofactor_sum_18944 : affineMoments 1048575 6199 21496 18944 = ![98229528,1072671977388,0,1124776734107616228,14601439386928629258438,0,0,0] := by
  rw [show 18944=18688+256 from rfl, moments_add, cofactor_sum_18688, cofactor_chunk_18688]
  decide +kernel
private theorem cofactor_chunk_18944 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (18944+d)) = ![1587072,30267843712,0,31738099301577472,605302250525667171712,0,0,0] := by decide +kernel
private theorem cofactor_sum_19200 : affineMoments 1048575 6199 21496 19200 = ![99816600,1102939821100,0,1156514833409193700,15206741637454296430150,0,0,0] := by
  rw [show 19200=18944+256 from rfl, moments_add, cofactor_sum_18944, cofactor_chunk_18944]
  decide +kernel
private theorem cofactor_chunk_19200 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (19200+d)) = ![1587072,30674134144,0,32164125291311872,621661221280642473344,0,0,0] := by decide +kernel
private theorem cofactor_sum_19456 : affineMoments 1048575 6199 21496 19456 = ![101403672,1133613955244,0,1188678958700505572,15828402858734938903494,0,0,0] := by
  rw [show 19456=19200+256 from rfl, moments_add, cofactor_sum_19200, cofactor_chunk_19200]
  decide +kernel
private theorem cofactor_chunk_19456 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (19456+d)) = ![1587072,31080424576,0,32590151281046272,638238317342361787776,0,0,0] := by decide +kernel
private theorem cofactor_sum_19712 : affineMoments 1048575 6199 21496 19712 = ![102990744,1164694379820,0,1221269109981551844,16466641176077300691270,0,0,0] := by
  rw [show 19712=19456+256 from rfl, moments_add, cofactor_sum_19456, cofactor_chunk_19456]
  decide +kernel
private theorem cofactor_chunk_19712 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (19712+d)) = ![1587072,31486715008,0,33016177270780672,655033538710825115008,0,0,0] := by decide +kernel
private theorem cofactor_sum_19968 : affineMoments 1048575 6199 21496 19968 = ![104577816,1196181094828,0,1254285287252332516,17121674714788125806278,0,0,0] := by
  rw [show 19968=19712+256 from rfl, moments_add, cofactor_sum_19712, cofactor_chunk_19712]
  decide +kernel
private theorem cofactor_chunk_19968 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (19968+d)) = ![1587072,31893005440,0,33442203260515072,672046885386032455040,0,0,0] := by decide +kernel
private theorem cofactor_sum_20224 : affineMoments 1048575 6199 21496 20224 = ![106164888,1228074100268,0,1287727490512847588,17793721600174158261318,0,0,0] := by
  rw [show 20224=19968+256 from rfl, moments_add, cofactor_sum_19968, cofactor_chunk_19968]
  decide +kernel
private theorem cofactor_chunk_20224 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (20224+d)) = ![1587072,32299295872,0,33868229250249472,689278357367983807872,0,0,0] := by decide +kernel
private theorem cofactor_sum_20480 : affineMoments 1048575 6199 21496 20480 = ![107751960,1260373396140,0,1321595719763097060,18482999957542142069190,0,0,0] := by
  rw [show 20480=20224+256 from rfl, moments_add, cofactor_sum_20224, cofactor_chunk_20224]
  decide +kernel
private theorem cofactor_chunk_20480 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (20480+d)) = ![1587072,32705586304,0,34294255239983872,706727954656679173504,0,0,0] := by decide +kernel
private theorem cofactor_sum_20736 : affineMoments 1048575 6199 21496 20736 = ![109339032,1293078982444,0,1355889975003080932,19189727912198821242694,0,0,0] := by
  rw [show 20736=20480+256 from rfl, moments_add, cofactor_sum_20480, cofactor_chunk_20480]
  decide +kernel
private theorem cofactor_chunk_20736 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (20736+d)) = ![1587072,33111876736,0,34720281229718272,724395677252118551936,0,0,0] := by decide +kernel
private theorem cofactor_sum_20992 : affineMoments 1048575 6199 21496 20992 = ![110926104,1326190859180,0,1390610256232799204,19914123589450939794630,0,0,0] := by
  rw [show 20992=20736+256 from rfl, moments_add, cofactor_sum_20736, cofactor_chunk_20736]
  decide +kernel
private theorem cofactor_chunk_20992 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (20992+d)) = ![1587072,33518167168,0,35146307219452672,742281525154301943168,0,0,0] := by decide +kernel
private theorem cofactor_sum_21248 : affineMoments 1048575 6199 21496 21248 = ![112513176,1359709026348,0,1425756563452251876,20656405114605241737798,0,0,0] := by
  rw [show 21248=20992+256 from rfl, moments_add, cofactor_sum_20992, cofactor_chunk_20992]
  decide +kernel
private theorem cofactor_chunk_21248 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (21248+d)) = ![1587044,33923855572,173448,35571701937677028,760371925394403810898,3910455838252110,3729305368,867160] := by decide +kernel
private theorem cofactor_sum_21504 : affineMoments 1048575 6199 21496 21504 = ![114100220,1393632881920,173448,1461328265389928904,21416777039999645548696,3910455838252110,3729305368,867160] := by
  rw [show 21504=21248+256 from rfl, moments_add, cofactor_sum_21248, cofactor_chunk_21248]
  decide +kernel
private theorem cofactor_chunk_21504 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (21504+d)) = ![1552384,33578996480,208950016,35210091318314880,761624269977630497984,4748146999133837504,4528190797056,36601253120] := by decide +kernel
private theorem cofactor_sum_21760 : affineMoments 1048575 6199 21496 21760 = ![115652604,1427211878400,209123464,1496538356708243784,22178401309977276046680,4752057454972089614,4531920102424,36602120280] := by
  rw [show 21760=21504+256 from rfl, moments_add, cofactor_sum_21504, cofactor_chunk_21504]
  decide +kernel
private theorem cofactor_chunk_21760 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (21760+d)) = ![1486848,32541987584,580702976,34122709732427648,746837238323781246144,13335469915516524736,12717709112576,234917940480] := by decide +kernel
private theorem cofactor_sum_22016 : affineMoments 1048575 6199 21496 22016 = ![117139452,1459753865984,789826440,1530661066440671432,22925238548301057292824,18087527370488614350,17249629215000,271520060760] := by
  rw [show 22016=21760+256 from rfl, moments_add, cofactor_sum_21760, cofactor_chunk_21760]
  decide +kernel
private theorem cofactor_chunk_22016 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (22016+d)) = ![1421312,31471424256,918901504,33000143824783232,730714363269127527616,21343271611587172544,20354552378624,601845648640] := by decide +kernel
private theorem cofactor_sum_22272 : affineMoments 1048575 6199 21496 22272 = ![118560764,1491225290240,1708727944,1563661210265454664,23655952911570184820440,39430798982075786894,37604181593624,873365709400] := by
  rw [show 22272=22016+256 from rfl, moments_add, cofactor_sum_22016, cofactor_chunk_22016]
  decide +kernel
private theorem cofactor_chunk_22272 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (22272+d)) = ![1355776,30367306496,1223545600,31842393595381632,713228623254559825088,28744530528236263616,27412950791424,1111614573824] := by decide +kernel
private theorem cofactor_sum_22528 : affineMoments 1048575 6199 21496 22528 = ![119916540,1521592596736,2932273544,1595503603860836296,24369181534824744645528,68175329510312050510,65017132385048,1984980283224] := by
  rw [show 22528=22272+256 from rfl, moments_add, cofactor_sum_22272, cofactor_chunk_22272]
  decide +kernel
private theorem cofactor_chunk_22528 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (22528+d)) = ![1290240,29229634304,1494635264,30649459044222848,694352996720968621248,35512225106354280640,33867134547200,1738454912256] := by decide +kernel
private theorem cofactor_sum_22784 : affineMoments 1048575 6199 21496 22784 = ![121206780,1550822231040,4426908808,1626153062905059144,25063534531545713266776,103687554616666331150,98884266932248,3723435195480] := by
  rw [show 22784=22528+256 from rfl, moments_add, cofactor_sum_22528, cofactor_chunk_22528]
  decide +kernel
private theorem cofactor_chunk_22784 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (22784+d)) = ![1224704,28058407680,1732170496,29421340171306880,674060462109244398784,41619333786831706304,39691333842176,2456596860160] := by decide +kernel
private theorem cofactor_sum_23040 : affineMoments 1048575 6199 21496 23040 = ![122431484,1578880638720,6159079304,1655574403076366024,25737594993654957665560,145306888403498037454,138575600774424,6180032055640] := by
  rw [show 23040=22784+256 from rfl, moments_add, cofactor_sum_22784, cofactor_chunk_22784]
  decide +kernel
private theorem cofactor_chunk_23040 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (23040+d)) = ![1159168,26853626624,1936151296,28158036976633728,652323997860277640384,47038835010559023296,44859778872576,3240270613760] := by decide +kernel
private theorem cofactor_sum_23296 : affineMoments 1048575 6199 21496 23296 = ![123590652,1605734265344,8095230600,1683732440052999752,26389918991515235305944,192345723414057060750,183435379647000,9420302669400] := by
  rw [show 23296=23040+256 from rfl, moments_add, cofactor_sum_23040, cofactor_chunk_23040]
  decide +kernel
private theorem cofactor_chunk_23296 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (23296+d)) = ![1093632,25615291136,2106577664,26859549460203392,629116582414958828736,51743707218426714304,49346699834624,4063706369280] := by decide +kernel
private theorem cofactor_sum_23552 : affineMoments 1048575 6199 21496 23552 = ![124684284,1631349556480,10201808264,1710591989513203144,27019035573930194134680,244089430632483775054,232782079481624,13484009038680] := by
  rw [show 23552=23296+256 from rfl, moments_add, cofactor_sum_23296, cofactor_chunk_23296]
  decide +kernel
private theorem cofactor_chunk_23552 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (23552+d)) = ![1028096,24343401216,2243449600,25525877622015872,604411194214178446528,55706928851325262016,53126326924544,4901134322944] := by decide +kernel
private theorem cofactor_sum_23808 : affineMoments 1048575 6199 21496 23808 = ![125712380,1655692957696,12445257864,1736117867135219016,27623446768144372581208,299796359483809037070,285908406406168,18385143361624] := by
  rw [show 23808=23552+256 from rfl, moments_add, cofactor_sum_23552, cofactor_chunk_23552]
  decide +kernel
private theorem cofactor_chunk_23808 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (23808+d)) = ![962560,23037956864,2346767104,24157021462071168,578180811698826976448,58901478350145149120,56172890338560,5726784670976] := by decide +kernel
private theorem cofactor_sum_24064 : affineMoments 1048575 6199 21496 24064 = ![126674940,1678730914560,14792024968,1760274888597290184,28201627579843199557656,358697837833954186190,342081296744728,24111928032600] := by
  rw [show 24064=23808+256 from rfl, moments_add, cofactor_sum_23808, cofactor_chunk_23808]
  decide +kernel
private theorem cofactor_chunk_24064 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (24064+d)) = ![897024,21698958080,2416530176,22752980980369280,550398413309794901184,61300334155776858304,58460620272896,6514887609600] := by decide +kernel
private theorem cofactor_sum_24320 : affineMoments 1048575 6199 21496 24320 = ![127571964,1700429872640,17208555144,1783027869577659464,28752025993152994458840,419998171989731044494,400541917017624,30626815642200] := by
  rw [show 24320=24064+256 from rfl, moments_add, cofactor_sum_24064, cofactor_chunk_24064]
  decide +kernel
private theorem cofactor_chunk_24320 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (24320+d)) = ![831488,20326404864,2452738816,21313756176910208,521036977487972703424,62876474709110872256,59963746923776,7239673335040] := by decide +kernel
private theorem cofactor_sum_24576 : affineMoments 1048575 6199 21496 24576 = ![128403452,1720756277504,19661293960,1804341625754569672,29273062970640967162264,482874646698841916750,460505663941400,37866488977240] := by
  rw [show 24576=24320+256 from rfl, moments_add, cofactor_sum_24320, cofactor_chunk_24320]
  decide +kernel
private theorem cofactor_chunk_24576 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (24576+d)) = ![765952,18920297216,2455393024,19839347051693952,490069482674250865856,63602878451037673664,60656500487424,7875372043520] := by decide +kernel
private theorem cofactor_sum_24832 : affineMoments 1048575 6199 21496 24832 = ![129169404,1739676574720,22116686984,1824180972806263624,29763132453315218028120,546477525149879590414,521162164428824,45741861020760] := by
  rw [show 24832=24576+256 from rfl, moments_add, cofactor_sum_24576, cofactor_chunk_24576]
  decide +kernel
private theorem cofactor_chunk_24832 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (24832+d)) = ![700416,17480635136,2424492800,18329753604720512,457468907309519871168,63452523822447745216,60513111160064,8396213931264] := by decide +kernel
private theorem cofactor_sum_25088 : affineMoments 1048575 6199 21496 25088 = ![129869820,1757157209856,24541179784,1842510726410984136,30220601360624737899288,609930048972327335630,581675275588888,54138074952024] := by
  rw [show 25088=24832+256 from rfl, moments_add, cofactor_sum_24832, cofactor_chunk_24832]
  decide +kernel
private theorem cofactor_chunk_25088 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (25088+d)) = ![634880,16007418624,2360038144,16784975835989888,423208229834670202048,62398389264231569600,59507809137920,8776429194496] := by decide +kernel
private theorem cofactor_sum_25344 : affineMoments 1048575 6199 21496 25344 = ![130504700,1773164628480,26901217928,1859295702246974024,30643809590459408101336,672328438236558905230,641183084726808,62914504146520] := by
  rw [show 25344=25088+256 from rfl, moments_add, cofactor_sum_25088, cofactor_chunk_25088]
  decide +kernel
private theorem cofactor_chunk_25344 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (25344+d)) = ![569344,14500647680,2262029056,15205013745502080,387260428690592341184,60413453217279629504,57614824617216,8990248029440] := by decide +kernel
private theorem cofactor_sum_25600 : affineMoments 1048575 6199 21496 25600 = ![131074044,1787665276160,29163246984,1874500715992476104,31031070019150000442520,732741891453838534734,698797909344024,71904752175960] := by
  rw [show 25600=25344+256 from rfl, moments_add, cofactor_sum_25344, cofactor_chunk_25344]
  decide +kernel
private theorem cofactor_chunk_25600 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (25600+d)) = ![503808,12960322304,2130465536,13589867333257088,349598482318176771264,57470694122482407616,54808387794176,9011900632320] := by decide +kernel
private theorem cofactor_sum_25856 : affineMoments 1048575 6199 21496 25856 = ![131577852,1800625598464,31293712520,1888090583325733192,31380668501468177213784,790212585576320942350,753606297138200,80916652808280] := by
  rw [show 25856=25600+256 from rfl, moments_add, cofactor_sum_25600, cofactor_chunk_25600]
  decide +kernel
private theorem cofactor_chunk_25856 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (25856+d)) = ![438272,11386442496,1965347584,11939536599254912,310195369158313974976,53543090420730386624,51062728865024,8815617199360] := by decide +kernel
private theorem cofactor_sum_26112 : affineMoments 1048575 6199 21496 26112 = ![132016124,1812012040960,33259060104,1900030119924988104,31690863870626491188760,843755675997051328974,804669026003224,89732270007640] := by
  rw [show 26112=25856+256 from rfl, moments_add, cofactor_sum_25856, cofactor_chunk_25856]
  decide +kernel
private theorem cofactor_chunk_26112 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (26112+d)) = ![372736,9779008256,1766675200,10254021543495552,269024067651894435008,48603620552914049216,46352078025984,8375627926784] := by decide +kernel
private theorem cofactor_sum_26368 : affineMoments 1048575 6199 21496 26368 = ![132388860,1821791049216,35025735304,1910284141468483656,31959887938278385623768,892359296549965378190,851021104029208,98107897934424] := by
  rw [show 26368=26112+256 from rfl, moments_add, cofactor_sum_26112, cofactor_chunk_26112]
  decide +kernel
private theorem cofactor_chunk_26368 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (26368+d)) = ![307200,8138019584,1534448384,8533322165979008,226057556239808634048,42625262959923878080,40650665473280,7666163010816] := by decide +kernel
private theorem cofactor_sum_26624 : affineMoments 1048575 6199 21496 26624 = ![132696060,1829929068800,36560183688,1918817463634462664,32185945494518194257816,934984559509889256270,891671769502488,105774060945240] := by
  rw [show 26624=26368+256 from rfl, moments_add, cofactor_sum_26368, cofactor_chunk_26368]
  decide +kernel
private theorem cofactor_chunk_26624 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (26624+d)) = ![241664,6463476480,1268667136,6777438466705280,181268813362947054784,35580996082650355904,33932721403136,6661452647680] := by decide +kernel
private theorem cofactor_sum_26880 : affineMoments 1048575 6199 21496 26880 = ![132937724,1836392545280,37828850824,1925594902101167944,32367214307881141312600,970565555592539612174,925604490905624,112435513592920] := by
  rw [show 26880=26624+256 from rfl, moments_add, cofactor_sum_26624, cofactor_chunk_26624]
  decide +kernel
private theorem cofactor_chunk_26880 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (26880+d)) = ![176128,4755378944,969331456,4986370445674368,134630817462200179904,27443798361983965376,26172476011776,5335727033600] := by decide +kernel
private theorem cofactor_sum_27136 : affineMoments 1048575 6199 21496 27136 = ![133113852,1841147924224,38798182280,1930581272546842312,32501845125343341492504,998009353954523577550,951776966917400,117771240626520] := by
  rw [show 27136=26880+256 from rfl, moments_add, cofactor_sum_26880, cofactor_chunk_26880]
  decide +kernel
private theorem cofactor_chunk_27136 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (27136+d)) = ![110592,3013726976,636441344,3160118102886272,86116546978458492096,18186648238815189184,17344159495424,3663216364800] := by decide +kernel
private theorem cofactor_sum_27392 : affineMoments 1048575 6199 21496 27392 = ![133224444,1844161651200,39434623624,1933741390649728584,32587961672321799984600,1016196002193338766734,969121126412824,121434456991320] := by
  rw [show 27392=27136+256 from rfl, moments_add, cofactor_sum_27136, cofactor_chunk_27136]
  decide +kernel
private theorem cofactor_chunk_27392 : (∑ d∈Finset.range 256,affineMomentAt 1048575 6199 21496 (27392+d)) = ![45056,1238520576,269996800,1298681438340992,35698980352612474048,7782524154034510016,7422002050304,1618150837504] := by decide +kernel
private theorem cofactor_sum_27648 : affineMoments 1048575 6199 21496 27648 = ![133269500,1845400171776,39704620424,1935040072088069576,32623660652674412458648,1023978526347373276750,976543128463128,123052607828824] := by
  rw [show 27648=27392+256 from rfl, moments_add, cofactor_sum_27392, cofactor_chunk_27392]
  decide +kernel
private theorem cofactor_chunk_27648 : (∑ d∈Finset.range 48,affineMomentAt 1048575 6199 21496 (27648+d)) = ![1152,31868368,7104976,33416366852776,924414283334115396,206096061466842500,196548749872,43820185776] := by decide +kernel
theorem cofactor_moments : affineMoments 1048575 6199 21496 27696 = ![133270652,1845432040144,39711725400,1935073488454922352,32624585066957746574044,1024184622408840119250,976739677213000,123096428014600] := by
  rw [show 27696=27648+48 from rfl, moments_add, cofactor_sum_27648, cofactor_chunk_27648]
  decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open P64Caps.Weighted B6407IntFarkas
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 7000
abbrev slopeCap : ℕ := 6200
abbrev regularDepth : ℕ := 2500
abbrev finiteDepth : ℕ := 0
abbrev ordinateCap : ℕ := 21500
abbrev priceDegree : ℕ := 46300
abbrev priceWeight : ℕ := 48672946199
abbrev priceGap : ℕ := 142593800
abbrev auxSeed (q : ℕ) := 580000000*q
abbrev priceSeed (q : ℕ) := 580669600*q
abbrev priceBudget (q : ℕ) := 4850000000000000000*q

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,818,10383530831,300,173,433280,8309424230,10383716503*q,0,0⟩

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
      (priceBudget q) (priceWitness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem height_budget (q H : ℕ) (height : H≤108*q) :
    auxSeed q+slopeCap*H≤priceSeed q := by
  simp only [auxSeed,slopeCap,priceSeed]
  omega

/-- Spatial weight of the capturing resultant after dividing the regular locator. -/
def sourceWeight (nReg nThree nFinite : ℕ) : ℕ :=
  2*(base*1482028+regularDepth*(nReg+nThree)+finiteDepth*nFinite)-1

theorem cleaned_weight {W WF nReg nThree nFinite : ℕ}
    (wf : WF≤5540540) (three : nThree≤14873) (finite : nFinite≤89241)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)) :
    W≤priceWeight := by
  have raw' := raw.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
    (sourceWeight nReg nThree nFinite))
  have pos : 1≤2*(base*1482028+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    exact (by decide : 1≤2*(base*1482028)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight at raw'
  zify [pos] at raw' three finite ⊢
  norm_num [base,regularDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
  linarith only [raw',three,finite]

/-- The agreement term cancels with the interpolation root budget after
removing the regular locator. With `finiteDepth = 0`, finite-one misses add zero deficit. -/
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite : ℕ)
    (G lineSum charge : ℤ)
    (raw : W+2*regularDepth*nReg≤sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
    (wf : 1048574≤WF) (finite : nFinite≤89241)
    (gap : G<23000) (rootGap : G=(WF:ℤ)-1048574-charge)
    (order : (2*base:ℤ)*fits+2*regularDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤lineSum) :
    (W:ℤ)-lineSum+2*base*(fits-1482028)≤priceGap := by
  have sp : 1≤2*(base*1482028+regularDepth*(nReg+nThree)+finiteDepth*nFinite) := by
    simp only [base,regularDepth,finiteDepth]
    omega
  unfold sourceWeight at raw
  zify [sp,wf] at raw
  simp only [base,regularDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407MixedGradedShear (resultantOrder)
open B6401FactorBound (G_val)
open B6407GateOrdinary (fit_counts_sum forced_a3)
open scoped Classical BigOperators
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def primary {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  base+(if i∈regular f then regularDepth else 0)+(if i∈three f then regularDepth else 0)+
    (if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def missed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (marks : Bool := true) :=
  (if i∈regular f then regularDepth else 0)+(if i∈finiteOnes f marks then finiteDepth else 0)

noncomputable def W {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : ℕ :=
  sourceWeight (regular f).card (three f).card (finiteOnes f marks).card

private theorem abstract_load {J : Type} [Fintype J] [DecidableEq J]
    (R F B A : Finset J) (all : B⊆A) (many : 1482028≤A.card) :
    sourceWeight R.card B.card F.card <
      ∑ i,if i∈A then 2*(7000+(if i∈R then 2500 else 0)+(if i∈B then 2500 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 2500 else 0)+(if i∈F then 0 else 0)) := by
  have h (i : J) :
      (if i∈A then 2*(7000+(if i∈R then 2500 else 0)+(if i∈B then 2500 else 0)+(if i∈F then 0 else 0))
        else 2*((if i∈R then 2500 else 0)+(if i∈F then 0 else 0))) =
      ((if i∈A then 2*7000 else 0)+(if i∈R then 2*2500 else 0)+(if i∈B then 2*2500 else 0)+
        (if i∈F then 2*0 else 0)) := by
    by_cases hi : i∈A
    · simp only [ite_eq_left hi]
      split_ifs <;> rfl
    · have nb : i∉B := fun h => hi (all h)
      simp only [ite_eq_right hi,ite_eq_right nb,zero_add,add_zero]
      split_ifs <;> rfl
  simp only [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,sourceWeight,base,regularDepth,finiteDepth]
  omega

theorem all_three_fits {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f⊆Az := by
  intro i hi
  rw [←d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

theorem fit_load {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (many : 1482028≤Az.card) :
    W f marks<∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks :=
  abstract_load (regular f) (finiteOnes f marks) (three f) Az (all_three_fits d)
    many

theorem order_at (k r t b l : ℕ) (hk : k≤3)
    (eq : resultantOrder (7000+r+t+b) k 6200≤l+2*r) :
    (2*7000:ℤ)+2*t+2*b+6200*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

open B6407BetaMarked (charge_identity)

theorem order_sum {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} {f : Model u₀ u₁ q}
    {Az : Finset I} (forced : three f⊆Az) (cap : ∀ i,f.k i≤3)
    (L : I→ℕ) (low : ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap≤
      L i+(if i∈regular f then 2*regularDepth else 0)) :
    (2*base:ℤ)*Az.card+2*regularDepth*(three f).card+
      2*finiteDepth*(Az∩finiteOnes f marks).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1))≤
      ∑ i∈Az,(L i:ℤ) := by
  classical
  have site (i : I) :
      (2*base:ℤ)+(if i∈three f then (2*regularDepth:ℤ) else 0)+
        (if i∈finiteOnes f marks then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤L i := by
    have h := order_at (f.k i) (if i∈regular f then regularDepth else 0)
      (if i∈three f then regularDepth else 0) (if i∈finiteOnes f marks then finiteDepth else 0) (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
    push_cast at h
    norm_num [base,slopeCap,regularDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
    exact h
  have h := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  rw [←Finset.sum_filter,←Finset.sum_filter] at h
  rw [Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
    ←Finset.mul_sum] at h
  simpa only [nsmul_eq_mul,mul_comm] using h

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- Exact native dimension test at the true stabilized denominator (`finiteDepth = 0`). -/
def SurplusAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X])
    (s J T H : ℕ) (marks : Bool := true) : Prop :=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 9500 s 2500 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
    Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4))

def NativeSurplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (marks : Bool := true) : Prop :=
  SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks

private theorem enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card→J, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem regular_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈regular f) : f.k i=2 ∧
      evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primary f i marks=9500 ∧ missed f i marks=2500 := by
  have h := (Finset.mem_filter.mp hit).2
  have hn : i∉three f := fun m => (by decide : (2:ℕ)≠3)
    (h.1.symm.trans (Finset.mem_filter.mp m).2)
  have hf : i∉finiteOnes f marks := fun m => (by decide : (2:ℕ)≠1)
    (h.1.symm.trans (finiteOnes_spec m).1)
  exact ⟨h.1,h.2,by simp [primary,base,regularDepth,hit,hn,hf],by simp [missed,hit,hf]⟩

private theorem finite_site {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (i : I) (hit : i∈finiteOnes f marks) : f.k i=1 ∧ exceptional f i ∧ missed f i marks=0 := by
  have h := finiteOnes_spec hit
  have hr : i∉regular f := fun m => (by decide : (1:ℕ)≠2)
    (h.1.symm.trans (Finset.mem_filter.mp m).2.1)
  exact ⟨h.1,h.2,by simp [missed,hit,hr]⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=9500) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 2500 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 9500 s 2500 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem finite_tail {u₀ u₁ : I→K} {q H : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (i : I) (hi : i∈finiteOnes f marks) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 4 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^1*L := by
  obtain ⟨k,ex,_⟩ := finite_site f i hi
  obtain ⟨L,n,b,e⟩ := exceptional_fibre f height i ex
  rw [k] at b e
  exact ⟨L,n,b,e⟩

theorem model_capture {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (s J T H : ℕ) (hs : 1≤s) (hH : H≤T) (room : 4≤J+s)
    (height : mixed q f.F≤H) (wf : wY-1≤f.WF) (surplus : SurplusAt f d s J T H marks) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤(regular f).card*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q wY+2*regularDepth*(regular f).card≤W f marks+s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary f i marks) (f.k i) s≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+
        (if i∈regular f then 2*regularDepth else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨r,rmem,ronto⟩ := enum (regular f)
  obtain ⟨e,emem,eonto⟩ := enum (finiteOnes f marks)
  choose L Ln Lb Lf using fun i => finite_tail f height (e i) (emem i)
  have budget :
      (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
        (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 2500 J (T+s*H)))+
        Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
        Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d))+
        (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
        Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4)) := by
    rw [tests_const _ s J _ (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ j, r j=i ∧ (2500:ℕ)=regularDepth := by
    obtain ⟨j,hj⟩ := ronto i hi
    exact ⟨j,hj,rfl⟩
  have mark (i : I) (non : missed f i marks≠0) :
      (∃ j,r j=i ∧ 2500=missed f i marks) ∨ (∃ j,e j=i ∧ 0=missed f i marks) := by
    by_cases hr : i∈regular f
    · obtain ⟨j,hj⟩ := ronto i hr
      exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
    by_cases hf : i∈finiteOnes f marks
    · obtain ⟨j,hj⟩ := eonto i hf
      exact Or.inr ⟨j,hj,(finite_site f i hf).2.2.symm⟩
    · simp [missed,hr,hf] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩ := interpolate_cleared
    (J:=J) (JB:=J+s) (by decide : 1<wY) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k (fun i => primary f i marks) (fun i => missed f i marks)
    (fun _ => 2500) (fun _ => 0) (fun _ => 1) cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun i => (regular_site (marks:=marks) f _ (rmem i)).1) (fun i => (regular_site (marks:=marks) f _ (rmem i)).2.1)
    L (fun _ => 4) (fun _ => room) Ln (fun _ => by decide) Lb Lf budget
  rw [Fintype.card_fin] at loss
  exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402PrimarySystem B6402MixedDegree
open B6407MixedTotal (regular)
open B6407MixedGradedShear B6407GradedShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def marginAtWith {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau h J T : ℕ) (marks : Bool := true) : ℤ :=
  let s := slopeCap
  let H := mixed q f.F
  let lhs :=
    (∑ i,Fintype.card (Seeds (primary f i marks) s q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 9500 s 2500 J (T+s*H))+
    Fintype.card (ExceptionalRows (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0))+
    gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
  let rhs := gradedCount wY (W f marks) s q T J tau h+
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns (Fin (finiteOnes f marks).card) s (J+s) T H (fun _ => 0) (fun _ => 4))
  (rhs:ℤ)-lhs

theorem surplus_at_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (d : K[X][X]) (J T : ℕ) :
    SurplusAt f d slopeCap J T (mixed q f.F) marks ↔
      0<marginAtWith f d.natDegree (seedDegree d) J T marks := by
  unfold SurplusAt marginAtWith
  simp only [sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1<wY)]

theorem surplus_iff_positive {u₀ u₁ : I→K} {q : ℕ} {marks : Bool}
    (f : Model u₀ u₁ q) (d : K[X][X]) :
    NativeSurplus f d marks ↔
      0<marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks :=
  surplus_at_iff_positive f d ordinateCap (auxSeed q)

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6402FilteredJets B6402ExceptionalSystem
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count)
open B6407TotalDegree (seeds_exact feeRows)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def primaryCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 6200 : ℤ)*(T+1)-q*localMoment m 6200-
    ((rankKerD (m-k) 6199:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 6199)

def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin : ℕ) : ℤ :=
  let c := primaryCost q T H 7000 2
  let a := primaryCost q T H 7000 1
  2097152*c+(n₀:ℤ)*(primaryCost q T H 7000 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 9500 3-c)+nReg*(primaryCost q T H 9500 2-c)+
    nFin*(primaryCost q T H 7000 1-a)

theorem primary_grouped {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (f : Model u₀ u₁ q) (T H : ℕ)
    (cap : ∀ i,f.k i≤3) :
    (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  classical
  let c := primaryCost q T H 7000 2
  let a := primaryCost q T H 7000 1
  have term (i : I) :
      primaryCost q T H (primary f i marks) (f.k i) =
      c+(if f.k i=0 then primaryCost q T H 7000 0-c else 0)+
        (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 9500 3-c else 0)+
        (if i∈regular f then primaryCost q T H 9500 2-c else 0)+
        (if i∈finiteOnes f marks then primaryCost q T H 7000 1-a else 0) := by
    have hi := cap i
    interval_cases k : f.k i <;>
      simp [primary,regular,three,finiteOnes,k,c,a,base,regularDepth,finiteDepth] <;>
      split_ifs <;> simp_all [Finset.mem_filter,c,a]
  simp only [term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedPrimary]
  rfl

private theorem seed_delta (q T H m k : ℕ) (height : H≤T)
    (p : q*(6200+2*m)≤T+1) (c : q*(6199+2*(m-k))≤T-H+1) :
    (Fintype.card (Seeds m 6200 q T):ℤ)-Fintype.card (Seeds (m-k) 6199 q (T-H))=
      primaryCost q T H m k := by
  have a := seeds_exact m 6200 q T p
  have b := seeds_exact (m-k) 6199 q (T-H) c
  unfold primaryCost
  zify [height] at a b
  omega

theorem primary_rows_exact_at {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (T H : ℕ) (wide : 31000*q≤T)
    (height : H≤108*q) (cap : ∀ i,f.k i≤3) :
    ((∑ i,Fintype.card (Seeds (primary f i marks) 6200 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 6199 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card := by
  have room (m k : ℕ) (hm : m≤12000) :
      H≤T ∧ q*(6200+2*m)≤T+1 ∧ q*(6199+2*(m-k))≤T-H+1 := by
    have sub := Nat.sub_le m k
    rcases hq with rfl|rfl <;> omega
  have eq (i : I) : (Fintype.card (Seeds (primary f i marks) 6200 q T):ℤ)-
      Fintype.card (Seeds (primary f i marks-f.k i) 6199 q (T-H))=primaryCost q T H (primary f i marks) (f.k i) := by
    have upper : primary f i marks≤12000 := by unfold primary; split_ifs <;> decide
    obtain ⟨h,p,c⟩ := room (primary f i marks) (f.k i) upper
    exact seed_delta q T H _ _ h p c
  rw [←primary_grouped (marks:=marks) f T H cap]
  simp only [Nat.cast_sum,←Finset.sum_sub_distrib,eq]

theorem primary_rows_exact {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (H : ℕ) (height : H≤108*q) (cap : ∀ i,f.k i≤3) :
    let T := auxSeed q
    ((∑ i,Fintype.card (Seeds (primary f i marks) 6200 q T):ℕ):ℤ)-
      ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 6199 q (T-H)):ℕ):ℤ)=
      groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
        (regular f).card (finiteOnes f marks).card :=
  primary_rows_exact_at hq f (auxSeed q) H (Nat.mul_le_mul_right q (by decide)) height cap

theorem tail_debt (n T H : ℕ) (_ht : H≤T) :
    (Fintype.card (ExceptionalRows (Fin n) 6200 27700 T H (fun _ => 0)):ℤ)-
      Fintype.card (ExceptionalColumns (Fin n) 6200 27700 T H (fun _ => 0) (fun _ => 4))≤
      n*(0*((T:ℤ)+1)+0*H) := by
  simp [ExceptionalRows,ExceptionalColumns,Fintype.card_sigma]

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open B6407GradedShear B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

def affineWeight (n₀ n₁ E f : ℤ) : ℤ := 31234151999-5000*(n₀+n₁+E)+0*f

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 580000000*q
  (W+1)*((T+1)*133316951-q*1846406446350-h*39730945400)-
    (T+1)*1936095226232228150+q*32647746696530359677300+h*1024867789425315056150-
    tau*((T+1)*39730945400-q*977391196785400-h*123175870685400)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 580000000*q
  (W-WF+2)*((T-H+1)*133270652-q*1845432040144-h*39711725400)-
    (T-H+1)*1935073488454922352+q*32624585066957746574044+h*1024184622408840119250-
    tau*((T-H+1)*39711725400-q*976739677213000-h*123096428014600)

def affineDebt (q H : ℕ) (n₀ n₁ n₃ nReg f : ℤ) : ℤ :=
  let T : ℕ := 580000000*q
  let c := primaryCost q T H 7000 2
  let a := primaryCost q T H 7000 1
  2097152*c+n₀*(primaryCost q T H 7000 0-c)+n₁*(a-c)+
    n₃*(primaryCost q T H 9500 3-c)+nReg*(primaryCost q T H 9500 2-c)+
    f*(primaryCost q T H 7000 1-a)+
    nReg*28000000*((T:ℤ)+6200*H+1)+f*(0*((T:ℤ)+1)+0*H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E f
  sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau-
    2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f

/-- Both spatial rooms and the three height-triangle vertex budgets. -/
def AffinePass (q : ℕ) (t n₀ n₁ n₃ E f tau : ℤ) : Prop :=
  (1048575*(21500+6200)+6200*tau≤affineWeight n₀ n₁ E f) ∧
  (1048575*(21500+6200-5)+6199*tau≤affineWeight n₀ n₁ E f-(t+5242874)) ∧
  0<rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (108*q) 0 t n₀ n₁ n₃ E f tau ∧
  0<rawMargin q (108*q) (103*q) t n₀ n₁ n₃ E f tau

theorem raw_margin_positive (q H h : ℕ) (hq : q=1 ∨ q=2)
    (lo : 5*q≤H) (hi : H≤108*q) (seed : h+5*q≤H)
    (t n₀ n₁ n₃ E f tau : ℤ) (positive : AffinePass q t n₀ n₁ n₃ E f tau) :
    0<rawMargin q H h t n₀ n₁ n₃ E f tau := by
  obtain ⟨_,_,p₀,p₁,p₂⟩ := positive
  have eq : 103*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f tau =
      (108*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau+
      ((H:ℤ)-5*q-h)*rawMargin q (108*q) 0 t n₀ n₁ n₃ E f tau+
      h*rawMargin q (108*q) (103*q) t n₀ n₁ n₃ E f tau := by
    unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
    push_cast
    ring
  have qp : 0<q := by omega
  have a : 0≤108*(q:ℤ)-H := by omega
  have b : 0≤(H:ℤ)-5*q-h := by omega
  have c : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤103*(q:ℤ)) bad
  rcases (show 0<108*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have ap := mul_pos e p₀
    have bp := mul_nonneg b p₁.le
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_pos e p₁
    have cp := mul_nonneg c p₂.le
    omega
  · have ap := mul_nonneg a p₀.le
    have bp := mul_nonneg b p₁.le
    have cp := mul_pos e p₂
    omega

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407NativeLabelAssembly B6407GradedShear B6407MixedGradedShear
open B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407BetaMarked (charge_identity)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def AffinePassFor {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (tau : ℕ) (marks : Bool := true) : Prop :=
  AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) (finiteOnes f marks).card tau

private theorem weight_affine (r n₀ n₁ n₃ E f : ℕ) (part : n₀+n₁+n₃+r+E=2097152) :
    (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ E f := by
  have nz : 1≤2*(base*1482028+regularDepth*(r+n₃)+finiteDepth*f) :=
    (by decide : 1≤2*(base*1482028)).trans
      (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  unfold sourceWeight affineWeight
  push_cast [Nat.cast_sub nz]
  norm_num [base,regularDepth,finiteDepth]
  omega

private theorem widths_from_affine (q W WF tau : ℕ) (n₀ n₁ n₃ E f : ℤ)
    (w : (W:ℤ)=affineWeight n₀ n₁ E f)
    (pass : AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f tau) :
    1048575*27700+6200*tau≤W ∧ 1048575*27695+6199*tau≤W-WF := by
  obtain ⟨roomS,roomC,_⟩ := pass
  rw [← w] at roomS roomC
  omega

private theorem seed_room (q H h : ℕ) (hq : q=1 ∨ q=2) (height : H≤108*q) (bound : h+5*q≤H) :
    q*27700+h*6200≤auxSeed q+1 ∧
    q*27695+h*6199≤auxSeed q-H+1 ∧ H≤auxSeed q := by
  rcases hq with rfl|rfl <;> simp only [auxSeed] <;> omega

private theorem source_linear (q h W tau : ℕ) :
    rectangleDimension 1048575 W 6200 q (auxSeed q) 21500 tau h 1=sourcePart q h W tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [source_moments]
  norm_num [sourcePart,auxSeed]

private theorem cofactor_linear (q H h W WF tau : ℕ) (hWF : WF≤W) (hH : H≤auxSeed q) :
    rectangleDimension 1048575 (W-WF) 6199 q (auxSeed q-H) 21496 tau h 2=
      cofactorPart q H h W WF tau := by
  rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
  rw [cofactor_moments]
  norm_num [cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]

private theorem profile_partition {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    (cap : ∀ i,f.k i≤3) :
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 := by
  classical
  have regs : (regular f).card≤count f.k 2 := by
    unfold regular count
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hu,hok⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
  have part := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k cap (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
  unfold exceptionalCount
  omega

private theorem total_linear (W WF : ℤ) (q H h : ℕ)
    (t n₀ n₁ n₃ nReg E f tau : ℤ) (part : n₀+n₁+n₃+nReg+E=2097152)
    (ww : W=affineWeight n₀ n₁ E f) (tw : WF=t+5242874) :
    sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f=
      rawMargin q H h t n₀ n₁ n₃ E f tau := by
  unfold rawMargin
  have rr : nReg=2097152-n₀-n₁-n₃-E := by omega
  rw [ww,tw,rr]

theorem surplus_of_affine {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (wfLo : 5242874≤f.WF) (height : mixed q f.F≤108*q)
    (cap : ∀ i,f.k i≤3)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass : AffinePassFor f d.natDegree marks) : NativeSurplus f d marks := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := auxSeed q
  let tau := d.natDegree
  let t : ℤ := (f.WF:ℤ)-5242874
  let n₀ := count f.k 0
  let n₁ := count f.k 1
  let n₃ := count f.k 3
  let nR := (regular f).card
  let nF := (finiteOnes f marks).card
  let nE := exceptionalCount f
  let wt := W f marks
  have part : n₀+n₁+n₃+nR+nE=2097152 := profile_partition cap
  have intPart : (n₀:ℤ)+n₁+n₃+nR+nE=2097152 := by exact_mod_cast part
  have weight : (wt:ℤ)=affineWeight n₀ n₁ nE nF :=
    weight_affine nR n₀ n₁ n₃ nE nF part
  obtain ⟨sr,cr⟩ := widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF weight pass
  have hW : f.WF≤wt := by omega
  have seed := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have Hhi : H≤108*q := height
  obtain ⟨sT,cT,hT⟩ := seed_room q H h hq Hhi seed
  have src := (rectangle_bounds 1048575 wt 6200 q T 21500 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
  have cof := (rectangle_bounds 1048575 (wt-f.WF) 6199 q (T-H) 21496 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
  rw [source_linear] at src
  rw [cofactor_linear _ _ _ _ _ _ hW hT] at cof
  have p := primary_rows_exact (marks:=marks) hq f H Hhi cap
  have ex := tail_debt nF T H hT
  have rr : (Fintype.card (B6402RegularSystem.Tests 9500 6200 2500 21500 (T+6200*H)):ℤ)
      =28000000*((T:ℤ)+6200*H+1) := by
    rw [B6402RegularSystem.card_tests 9500 6200 2500 21500 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, Nat.cast_mul, Nat.cast_add]
  have zt : 0≤t := by
    have wl := wfLo
    dsimp [t]
    omega
  have positive := raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF tau
    pass
  rw [←total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF tau intPart weight
    (by dsimp [t]; ring)] at positive
  apply (surplus_iff_positive f d).mpr
  unfold marginAtWith
  simp only [slopeCap,ordinateCap,show wY=1048575 from rfl,
    show 6200-1=6199 by decide,show 21500-4=21496 by decide,
    show 21500+6200=27700 by decide,Nat.cast_add,Nat.cast_mul]
  unfold affineDebt at positive
  unfold groupedPrimary at p
  dsimp only [T,H,h,tau,n₀,n₁,n₃,nR,nF,nE,wt,auxSeed] at src cof p ex rr positive ⊢
  rw [rr]
  linarith only [src,cof,p,ex,positive]

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
open B6401ContactKerD B6402LocalMoments
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

private theorem localRows6998_6199 :
    rankKerD 6998 6199=208867572099 ∧ localMoment 6998 6199=1478047198365852 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows6999_6199 :
    rankKerD 6999 6199=208935135800 ∧ localMoment 6999 6199=1478654508228550 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows7000_6199 :
    rankKerD 7000 6199=209002711900 ∧ localMoment 7000 6199=1479261991652450 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows7000_6200 :
    rankKerD 7000 6200=209027535800 ∧ localMoment 7000 6200=1479530403829850 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows9497_6199 :
    rankKerD 9497 6199=416409652047 ∧ localMoment 9497 6199=3601865871684558 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows9498_6199 :
    rankKerD 9498 6199=416508200849 ∧ localMoment 9498 6199=3602984311773352 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem localRows9500_6200 :
    rankKerD 9500 6200=416755912050 ∧ localMoment 9500 6200=3605833242912350 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Coefficients of the exact finite LP margin at each of the height vertices. -/
def encodedCorner (q : ℕ) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) : ℤ :=
  if q=1 then
    ![
      -9666866851084091728495+38647566097438624*t+78381179855987948*n₀+39187649609716248*n₁-40916318297715998*n₃+1310609833750*E+0*f-5573573529137300*tau,
      -9679652735231980979161+38647559234000046*t+78386116528459695*n₀+39192593242526295*n₁-40898427347189392*n₃+6261201705000*E+0*f-5575618682995400*tau,
      -9686108616501160050111+38645514080141946*t+78391065678459695*n₀+39197542392526295*n₁-40898427347189392*n₃+11210351705000*E+0*f-5571527385449200*tau] corner
  else
    ![
      -19333733685506551460137+77295132128241922*t+156762359576836095*n₀+78375299151868795*n₁-81832636524883194*n₃+2621219667500*E+0*f-11147147048664600*tau,
      -19359305453802329961469+77295118401364766*t+156772232921779589*n₀+78385186417488889*n₁-81796854623829982*n₃+12522403410000*E+0*f-11151237356380800*tau,
      -19372217216340688103369+77291028093648566*t+156782131221779589*n₀+78395084717488889*n₁-81796854623829982*n₃+22420703410000*E+0*f-11143054761288400*tau] corner

def cornerScale (q : ℕ) (corner : Fin 3) : ℤ :=
  if q=1 then ![2,2,2] corner else ![2,2,2] corner

attribute [local irreducible] rankKerD localMoment in
theorem raw_margin_eq_corner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) (t n₀ n₁ n₃ E f tau : ℤ) :
    rawMargin q (![5*q,108*q,108*q] corner) (![0,0,103*q] corner) t n₀ n₁ n₃ E f tau=
      cornerScale q corner*encodedCorner q corner t n₀ n₁ n₃ E f tau := by
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    norm_num [rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,
      cornerScale,encodedCorner,
      localRows6998_6199.1, localRows6998_6199.2, localRows6999_6199.1, localRows6999_6199.2,
      localRows7000_6199.1, localRows7000_6199.2, localRows7000_6200.1, localRows7000_6200.2,
      localRows9497_6199.1, localRows9497_6199.2, localRows9498_6199.1, localRows9498_6199.2,
      localRows9500_6200.1, localRows9500_6200.2] <;> ring

theorem corner_scale_pos (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3) :
    0<cornerScale q corner := by
  rcases hq with rfl|rfl <;> fin_cases corner <;> decide +kernel

/-- Integer failure conditions in the same order as the two room
and three margin tests. -/
theorem affine_failure (q : ℕ) (hq : q=1 ∨ q=2) (t n₀ n₁ n₃ E f tau : ℤ) :
    ¬AffinePass q t n₀ n₁ n₃ E f tau ↔
      affineWeight n₀ n₁ E f < 29045527500+6200*tau ∨
      affineWeight n₀ n₁ E f-(t+5242874) < 29040284625+6199*tau ∨
      encodedCorner q 0 t n₀ n₁ n₃ E f tau≤0 ∨
      encodedCorner q 1 t n₀ n₁ n₃ E f tau≤0 ∨
      encodedCorner q 2 t n₀ n₁ n₃ E f tau≤0 := by
  have zero := raw_margin_eq_corner q hq 0 t n₀ n₁ n₃ E f tau
  have one := raw_margin_eq_corner q hq 1 t n₀ n₁ n₃ E f tau
  have two := raw_margin_eq_corner q hq 2 t n₀ n₁ n₃ E f tau
  change rawMargin q (5*q) 0 t n₀ n₁ n₃ E f tau=_ at zero
  change rawMargin q (108*q) 0 t n₀ n₁ n₃ E f tau=_ at one
  change rawMargin q (108*q) (103*q) t n₀ n₁ n₃ E f tau=_ at two
  have hmul : ∀ {a b : ℤ}, 0 < a → (a * b ≤ 0 ↔ b ≤ 0) := fun ha =>
    ⟨fun h => le_of_not_gt fun hb => not_lt_of_ge h (mul_pos ha hb), fun hb => mul_nonpos_of_nonneg_of_nonpos ha.le hb⟩
  simp only [AffinePass,not_and_or,not_le,not_lt,zero,one,two,
    hmul (corner_scale_pos q hq 0),
    hmul (corner_scale_pos q hq 1),
    hmul (corner_scale_pos q hq 2),
    show (1048575:ℤ)*(21500+6200)=29045527500 by decide,
    show (1048575:ℤ)*(21500+6200-5)=29040284625 by decide]

/-- All 6 `(q, corner)` margin failures imply the single conservative integer failure row
`betamarked_row_1e6` used across `PureRegular`, `J0`, and `PM0..PM3`! -/
theorem conservative_of_encodedCorner (q : ℕ) (hq : q=1 ∨ q=2) (corner : Fin 3)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (htau : 0≤tau)
    (hfail : encodedCorner q corner t n₀ n₁ n₃ E f tau≤0) :
    -250639921530+1000000*t+2028101*n₀+1013974*n₁-1058704*n₃+33*E-144269*tau≤0 := by
  have step : ∀ {c : ℤ}, 0 < c →
      c * (-250639921530+1000000*t+2028101*n₀+1013974*n₁-1058704*n₃+33*E-144269*tau) ≤ 0 →
      -250639921530+1000000*t+2028101*n₀+1013974*n₁-1058704*n₃+33*E-144269*tau ≤ 0 := fun hc h =>
    le_of_not_gt fun hpos => not_lt_of_ge h (mul_pos hc hpos)
  rcases hq with rfl|rfl <;> fin_cases corner <;>
    (norm_num [encodedCorner] at hfail; first
      | exact step (c := 38647566097438624) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 38647559234000046) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 38645514080141946) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 77295132128241922) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 77295118401364766) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau])
      | exact step (c := 77291028093648566) (by decide) (by linarith only [hfail, hn0, hn1, hn3, hE, htau]))

/-- In the J0 / PM0..PM3 polytope, both spatial rooms hold automatically, so any
`¬AffinePass` directly yields the single conservative integer failure row. -/
theorem conservative_of_failure_polytope (q : ℕ) (hq : q=1 ∨ q=2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : 0≤t) (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (hf : 0≤f) (htau : 0≤tau)
    (htan : 6*n₀+3*(n₁-f)≤31829)
    (halp : f+2*E+6*n₃≤89241)
    (hder : 3*t+4*(n₀+n₁)≤1048575)
    (htax : 27*tau≤ -3964362+25*t+42*n₀+16*n₁-16*n₃+16*E+16*f)
    (hfail : ¬AffinePass q t n₀ n₁ n₃ E f tau) :
    -250639921530+1000000*t+2028101*n₀+1013974*n₁-1058704*n₃+33*E-144269*tau≤0 := by
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · unfold affineWeight at hS; omega
  · unfold affineWeight at hC; omega
  · exact conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau h0
  · exact conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau h1
  · exact conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau h2

/-- In the PureRegular polytope (`tau ≤ t`, `E + 3*n₃ ≤ 44620`, `3*t + 4*(n₀+n₁) ≤ 1048575`,
`t ≤ 277696 + 2*n₃`), both spatial rooms hold automatically, so any `¬AffinePass`
directly yields the single conservative integer failure row. -/
theorem conservative_of_failure_pure (q : ℕ) (hq : q=1 ∨ q=2)
    {t n₀ n₁ n₃ E f tau : ℤ}
    (ht : 0≤t) (hn0 : 0≤n₀) (hn1 : 0≤n₁) (hn3 : 0≤n₃) (hE : 0≤E) (htau : 0≤tau)
    (hch : E+3*n₃≤44620)
    (hder : 3*t+4*(n₀+n₁)≤1048575)
    (hwcap : t≤277696+2*n₃)
    (htau_le : tau≤t)
    (hfail : ¬AffinePass q t n₀ n₁ n₃ E f tau) :
    affineWeight n₀ n₁ E f < 29045527500+6200*tau ∨
    affineWeight n₀ n₁ E f-(t+5242874) < 29040284625+6199*tau ∨
    -250639921530+1000000*t+2028101*n₀+1013974*n₁-1058704*n₃+33*E-144269*tau≤0 := by
  rw [affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · exact Or.inl hS
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (conservative_of_encodedCorner q hq 0 hn0 hn1 hn3 hE htau h0))
  · exact Or.inr (Or.inr (conservative_of_encodedCorner q hq 1 hn0 hn1 hn3 hE htau h1))
  · exact Or.inr (Or.inr (conservative_of_encodedCorner q hq 2 hn0 hn1 hn3 hE htau h2))

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long
