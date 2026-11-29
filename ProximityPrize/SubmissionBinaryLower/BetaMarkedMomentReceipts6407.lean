import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open B6407GradedShear
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6000

private theorem moments_add (w s J a b : ℕ) :
    affineMoments w s J (a+b)=affineMoments w s J a+
      ∑ d∈Finset.range b,affineMomentAt w s J (a+d) := by
  unfold affineMoments
  rw [Finset.sum_range_add]

private theorem chunk_4953_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_4953_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_4953_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem chunk_4953_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem chunk_4953_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem chunk_4953_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem chunk_4953_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem chunk_4953_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem chunk_4953_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem chunk_4953_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem chunk_4953_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel

private theorem chunk_4953_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel

private theorem chunk_4953_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel

private theorem chunk_4953_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel

private theorem chunk_4953_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel

private theorem chunk_4953_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel

private theorem chunk_4953_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel

private theorem chunk_4953_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel

private theorem chunk_4953_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4608+d)) = ![1212544,5743400192,0,6022382984626304,28532880490799947712,0,0,0] := by decide +kernel

private theorem chunk_4953_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4864+d)) = ![1264136,6310324308,0,6616845190634748,33037241019806209410,0,0,0] := by decide +kernel

private theorem chunk_4953_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5120+d)) = ![1268096,6654333824,0,6977564949378048,36622034214078693888,0,0,0] := by decide +kernel

private theorem chunk_4953_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5376+d)) = ![1268096,6978966400,0,7317966552757248,40281691082496754176,0,0,0] := by decide +kernel

private theorem chunk_4953_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5632+d)) = ![1268096,7303598976,0,7658368156136448,44115633571844964864,0,0,0] := by decide +kernel

private theorem chunk_4953_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5888+d)) = ![1268096,7628231552,0,7998769759515648,48123861682123325952,0,0,0] := by decide +kernel

private theorem chunk_4953_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6144+d)) = ![1268096,7952864128,0,8339171362894848,52306375413331837440,0,0,0] := by decide +kernel

private theorem chunk_4953_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6400+d)) = ![1268096,8277496704,0,8679572966274048,56663174765470499328,0,0,0] := by decide +kernel

private theorem chunk_4953_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6656+d)) = ![1268096,8602129280,0,9019974569653248,61194259738539311616,0,0,0] := by decide +kernel

private theorem chunk_4953_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6912+d)) = ![1268096,8926761856,0,9360376173032448,65899630332538274304,0,0,0] := by decide +kernel

private theorem chunk_4953_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7168+d)) = ![1268096,9251394432,0,9700777776411648,70779286547467387392,0,0,0] := by decide +kernel

private theorem chunk_4953_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7424+d)) = ![1268096,9576027008,0,10041179379790848,75833228383326650880,0,0,0] := by decide +kernel

private theorem chunk_4953_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7680+d)) = ![1268096,9900659584,0,10381580983170048,81061455840116064768,0,0,0] := by decide +kernel

private theorem chunk_4953_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7936+d)) = ![1268096,10225292160,0,10721982586549248,86463968917835629056,0,0,0] := by decide +kernel

private theorem chunk_4953_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8192+d)) = ![1268096,10549924736,0,11062384189928448,92040767616485343744,0,0,0] := by decide +kernel

private theorem chunk_4953_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8448+d)) = ![1268096,10874557312,0,11402785793307648,97791851936065208832,0,0,0] := by decide +kernel

private theorem chunk_4953_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8704+d)) = ![1268096,11199189888,0,11743187396686848,103717221876575224320,0,0,0] := by decide +kernel

private theorem chunk_4953_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8960+d)) = ![1268096,11523822464,0,12083589000066048,109816877438015390208,0,0,0] := by decide +kernel

private theorem chunk_4953_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9216+d)) = ![1268096,11848455040,0,12423990603445248,116090818620385706496,0,0,0] := by decide +kernel

private theorem chunk_4953_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9472+d)) = ![1268096,12173087616,0,12764392206824448,122539045423686173184,0,0,0] := by decide +kernel

private theorem chunk_4953_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9728+d)) = ![1268096,12497720192,0,13104793810203648,129161557847916790272,0,0,0] := by decide +kernel

private theorem chunk_4953_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9984+d)) = ![1268096,12822352768,0,13445195413582848,135958355893077557760,0,0,0] := by decide +kernel

private theorem chunk_4953_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (10240+d)) = ![1268096,13146985344,0,13785597016962048,142929439559168475648,0,0,0] := by decide +kernel

private theorem chunk_4953_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (10496+d)) = ![1268096,13471617920,0,14125998620341248,150074808846189543936,0,0,0] := by decide +kernel

private theorem chunk_4953_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (10752+d)) = ![1268096,13796250496,0,14466400223720448,157394463754140762624,0,0,0] := by decide +kernel

private theorem chunk_4953_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11008+d)) = ![1268096,14120883072,0,14806801827099648,164888404283022131712,0,0,0] := by decide +kernel

private theorem chunk_4953_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11264+d)) = ![1268096,14445515648,0,15147203430478848,172556630432833651200,0,0,0] := by decide +kernel

private theorem chunk_4953_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11520+d)) = ![1268096,14770148224,0,15487605033858048,180399142203575321088,0,0,0] := by decide +kernel

private theorem chunk_4953_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11776+d)) = ![1268096,15094780800,0,15828006637237248,188415939595247141376,0,0,0] := by decide +kernel

private theorem chunk_4953_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12032+d)) = ![1268096,15419413376,0,16168408240616448,196607022607849112064,0,0,0] := by decide +kernel

private theorem chunk_4953_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12288+d)) = ![1268096,15744045952,0,16508809843995648,204972391241381233152,0,0,0] := by decide +kernel

private theorem chunk_4953_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12544+d)) = ![1268096,16068678528,0,16849211447374848,213512045495843504640,0,0,0] := by decide +kernel

private theorem chunk_4953_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12800+d)) = ![1268096,16393311104,0,17189613050754048,222225985371235926528,0,0,0] := by decide +kernel

private theorem chunk_4953_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13056+d)) = ![1268096,16717943680,0,17530014654133248,231114210867558498816,0,0,0] := by decide +kernel

private theorem chunk_4953_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13312+d)) = ![1268096,17042576256,0,17870416257512448,240176721984811221504,0,0,0] := by decide +kernel

private theorem chunk_4953_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13568+d)) = ![1268096,17367208832,0,18210817860891648,249413518722994094592,0,0,0] := by decide +kernel

private theorem chunk_4953_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13824+d)) = ![1268096,17691841408,0,18551219464270848,258824601082107118080,0,0,0] := by decide +kernel

private theorem chunk_4953_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14080+d)) = ![1268096,18016473984,0,18891621067650048,268409969062150291968,0,0,0] := by decide +kernel

private theorem chunk_4953_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14336+d)) = ![1268096,18341106560,0,19232022671029248,278169622663123616256,0,0,0] := by decide +kernel

private theorem chunk_4953_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14592+d)) = ![1268096,18665739136,0,19572424274408448,288103561885027090944,0,0,0] := by decide +kernel

private theorem chunk_4953_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14848+d)) = ![1268096,18990371712,0,19912825877787648,298211786727860716032,0,0,0] := by decide +kernel

private theorem chunk_4953_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15104+d)) = ![1268096,19315004288,0,20253227481166848,308494297191624491520,0,0,0] := by decide +kernel

private theorem chunk_4953_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15360+d)) = ![1268096,19639636864,0,20593629084546048,318951093276318417408,0,0,0] := by decide +kernel

private theorem chunk_4953_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15616+d)) = ![1268096,19964269440,0,20934030687925248,329582174981942493696,0,0,0] := by decide +kernel

private theorem chunk_4953_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15872+d)) = ![1268096,20288902016,0,21274432291304448,340387542308496720384,0,0,0] := by decide +kernel

private theorem chunk_4953_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16128+d)) = ![1268096,20613534592,0,21614833894683648,351367195255981097472,0,0,0] := by decide +kernel

private theorem chunk_4953_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16384+d)) = ![1268096,20938167168,0,21955235498062848,362521133824395624960,0,0,0] := by decide +kernel

private theorem chunk_4953_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16640+d)) = ![1268096,21262799744,0,22295637101442048,373849358013740302848,0,0,0] := by decide +kernel

private theorem chunk_4953_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16896+d)) = ![1268096,21587432320,0,22636038704821248,385351867824015131136,0,0,0] := by decide +kernel

private theorem chunk_4953_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17152+d)) = ![1268096,21912064896,0,22976440308200448,397028663255220109824,0,0,0] := by decide +kernel

private theorem chunk_4953_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17408+d)) = ![1268096,22236697472,0,23316841911579648,408879744307355238912,0,0,0] := by decide +kernel

private theorem chunk_4953_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17664+d)) = ![1268096,22561330048,0,23657243514958848,420905110980420518400,0,0,0] := by decide +kernel

private theorem chunk_4953_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17920+d)) = ![1268096,22885962624,0,23997645118338048,433104763274415948288,0,0,0] := by decide +kernel

private theorem chunk_4953_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18176+d)) = ![1268096,23210595200,0,24338046721717248,445478701189341528576,0,0,0] := by decide +kernel

private theorem chunk_4953_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18432+d)) = ![1268096,23535227776,0,24678448325096448,458026924725197259264,0,0,0] := by decide +kernel

private theorem chunk_4953_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18688+d)) = ![1268096,23859860352,0,25018849928475648,470749433881983140352,0,0,0] := by decide +kernel

private theorem chunk_4953_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18944+d)) = ![1268096,24184492928,0,25359251531854848,483646228659699171840,0,0,0] := by decide +kernel

private theorem chunk_4953_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19200+d)) = ![1268096,24509125504,0,25699653135234048,496717309058345353728,0,0,0] := by decide +kernel

private theorem chunk_4953_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19456+d)) = ![1268096,24833758080,0,26040054738613248,509962675077921686016,0,0,0] := by decide +kernel

private theorem chunk_4953_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19712+d)) = ![1265818,25112955946,11181580,26332814641004314,522432112387890700191,233849013204348635,223016037140,502595140] := by decide +kernel

private theorem chunk_4953_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19968+d)) = ![1218048,24475885568,236730368,25664798574909056,515724476462691233856,4994984822001019456,4763593862656,52659539456] := by decide +kernel

private theorem chunk_4953_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20224+d)) = ![1152512,23453949952,518961152,24593222457529984,500485732974796697664,11080606069950016064,10567300836864,239973912064] := by decide +kernel

private theorem chunk_4953_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20480+d)) = ![1086976,22398459904,767637504,23486462018393728,483973281604192907328,16592687438157720128,15824037015040,548050685440] := by decide +kernel

private theorem chunk_4953_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20736+d)) = ![1021440,21309415424,982759424,22344517257500288,466160100791770345536,21504207367514614336,20508032593408,951120055808] := by decide +kernel

private theorem chunk_4953_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20992+d)) = ![955904,20186816512,1164326912,21167388174849664,447019168978419494976,25788144298911181376,24593517768192,1423412219392] := by decide +kernel

private theorem chunk_4953_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (21248+d)) = ![890368,19030663168,1312339968,19955074770441856,426523464605030838336,29417476673237903936,28054722735616,1939157372416] := by decide +kernel

private theorem chunk_4953_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (21504+d)) = ![824832,17840955392,1426798592,18707577044276864,404645966112494858304,32365182931385264704,30865877691904,2472585711104] := by decide +kernel

private theorem chunk_4953_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (21760+d)) = ![759296,16617693184,1507702784,17424894996354688,381359651941702037568,34604241514243746368,33001212833280,2997927431680] := by decide +kernel

private theorem chunk_4953_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22016+d)) = ![693760,15360876544,1555052544,16107028626675328,356637500533542858816,36107630862703831616,34434958355968,3489412730368] := by decide +kernel

private theorem chunk_4953_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22272+d)) = ![628224,14070505472,1568847872,14753977935238784,330452490328907804736,36848329417656003136,35141344456192,3921271803392] := by decide +kernel

private theorem chunk_4953_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22528+d)) = ![562688,12746579968,1549088768,13365742922045056,302777599768687358016,36799315619990743616,35094601330176,4267734846976] := by decide +kernel

private theorem chunk_4953_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22784+d)) = ![497152,11389100032,1495775232,11942323587094144,273585807293772001344,35933567910598535744,34268959174144,4503032057344] := by decide +kernel

private theorem chunk_4953_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23040+d)) = ![431616,9998065664,1408907264,10483719930386048,242850091345052217408,34224064730369862208,32638648184320,4601393630720] := by decide +kernel

private theorem chunk_4953_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23296+d)) = ![366080,8573476864,1288484864,8989931951920768,210543430363418488896,31643784520195205696,30177898556928,4537049763328] := by decide +kernel

private theorem chunk_4953_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23552+d)) = ![300544,7115333632,1134508032,7460959651698304,176638802789761298496,28165705720965048896,26860940488192,4284230651392] := by decide +kernel

private theorem chunk_4953_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23808+d)) = ![235008,5623635968,946976768,5896803029718656,141109187064971128896,23762806773569874496,22662004174336,3817166491136] := by decide +kernel

private theorem chunk_4953_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (24064+d)) = ![169472,4098383872,725891072,4297462085981824,103927561629938462784,18408066118900165184,17555319811584,3110087478784] := by decide +kernel

private theorem chunk_4953_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (24320+d)) = ![103936,2539577344,471250944,2662936820487808,65066904925553782848,12074462197846403648,11515117596160,2137223810560] := by decide +kernel

private theorem chunk_4953_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (24576+d)) = ![38400,947216384,183056384,993227233236608,24500195392707571776,4734973451299072576,4515627724288,872805682688] := by decide +kernel

private theorem chunk_4953_24832 :
    (∑ d∈Finset.range 22,affineMomentAt 1048575 4953 19900 (24832+d)) = ![242,6011005,1195205,6302988371020,156559075507553037,31129606924255037,29687540553,5902961053] := by decide +kernel

private theorem prefix_4953_256 : affineMoments 1048575 4953 19900 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by

  simpa only [zero_add,affineMoments] using chunk_4953_0

private theorem prefix_4953_512 : affineMoments 1048575 4953 19900 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (256+d) :=
      moments_add _ _ _ 256 256
    _ = _ := by rw [prefix_4953_256,chunk_4953_256]; decide +kernel

private theorem prefix_4953_768 : affineMoments 1048575 4953 19900 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (512+d) :=
      moments_add _ _ _ 512 256
    _ = _ := by rw [prefix_4953_512,chunk_4953_512]; decide +kernel

private theorem prefix_4953_1024 : affineMoments 1048575 4953 19900 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (768+d) :=
      moments_add _ _ _ 768 256
    _ = _ := by rw [prefix_4953_768,chunk_4953_768]; decide +kernel

private theorem prefix_4953_1280 : affineMoments 1048575 4953 19900 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1024+d) :=
      moments_add _ _ _ 1024 256
    _ = _ := by rw [prefix_4953_1024,chunk_4953_1024]; decide +kernel

private theorem prefix_4953_1536 : affineMoments 1048575 4953 19900 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1280+d) :=
      moments_add _ _ _ 1280 256
    _ = _ := by rw [prefix_4953_1280,chunk_4953_1280]; decide +kernel

private theorem prefix_4953_1792 : affineMoments 1048575 4953 19900 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1536+d) :=
      moments_add _ _ _ 1536 256
    _ = _ := by rw [prefix_4953_1536,chunk_4953_1536]; decide +kernel

private theorem prefix_4953_2048 : affineMoments 1048575 4953 19900 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (1792+d) :=
      moments_add _ _ _ 1792 256
    _ = _ := by rw [prefix_4953_1792,chunk_4953_1792]; decide +kernel

private theorem prefix_4953_2304 : affineMoments 1048575 4953 19900 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2048+d) :=
      moments_add _ _ _ 2048 256
    _ = _ := by rw [prefix_4953_2048,chunk_4953_2048]; decide +kernel

private theorem prefix_4953_2560 : affineMoments 1048575 4953 19900 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2304+d) :=
      moments_add _ _ _ 2304 256
    _ = _ := by rw [prefix_4953_2304,chunk_4953_2304]; decide +kernel

private theorem prefix_4953_2816 : affineMoments 1048575 4953 19900 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2560+d) :=
      moments_add _ _ _ 2560 256
    _ = _ := by rw [prefix_4953_2560,chunk_4953_2560]; decide +kernel

private theorem prefix_4953_3072 : affineMoments 1048575 4953 19900 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (2816+d) :=
      moments_add _ _ _ 2816 256
    _ = _ := by rw [prefix_4953_2816,chunk_4953_2816]; decide +kernel

private theorem prefix_4953_3328 : affineMoments 1048575 4953 19900 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3072+d) :=
      moments_add _ _ _ 3072 256
    _ = _ := by rw [prefix_4953_3072,chunk_4953_3072]; decide +kernel

private theorem prefix_4953_3584 : affineMoments 1048575 4953 19900 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3328+d) :=
      moments_add _ _ _ 3328 256
    _ = _ := by rw [prefix_4953_3328,chunk_4953_3328]; decide +kernel

private theorem prefix_4953_3840 : affineMoments 1048575 4953 19900 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3584+d) :=
      moments_add _ _ _ 3584 256
    _ = _ := by rw [prefix_4953_3584,chunk_4953_3584]; decide +kernel

private theorem prefix_4953_4096 : affineMoments 1048575 4953 19900 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (3840+d) :=
      moments_add _ _ _ 3840 256
    _ = _ := by rw [prefix_4953_3840,chunk_4953_3840]; decide +kernel

private theorem prefix_4953_4352 : affineMoments 1048575 4953 19900 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4096+d) :=
      moments_add _ _ _ 4096 256
    _ = _ := by rw [prefix_4953_4096,chunk_4953_4096]; decide +kernel

private theorem prefix_4953_4608 : affineMoments 1048575 4953 19900 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4352+d) :=
      moments_add _ _ _ 4352 256
    _ = _ := by rw [prefix_4953_4352,chunk_4953_4352]; decide +kernel

private theorem prefix_4953_4864 : affineMoments 1048575 4953 19900 4864 = ![11831680,38358306560,0,40221542121998720,146708074889990331200,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4608+d) :=
      moments_add _ _ _ 4608 256
    _ = _ := by rw [prefix_4953_4608,chunk_4953_4608]; decide +kernel

private theorem prefix_4953_5120 : affineMoments 1048575 4953 19900 5120 = ![13095816,44668630868,0,46838387312633468,179745315909796540610,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (4864+d) :=
      moments_add _ _ _ 4864 256
    _ = _ := by rw [prefix_4953_4864,chunk_4953_4864]; decide +kernel

private theorem prefix_4953_5376 : affineMoments 1048575 4953 19900 5376 = ![14363912,51322964692,0,53815952262011516,216367350123875234498,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5120+d) :=
      moments_add _ _ _ 5120 256
    _ = _ := by rw [prefix_4953_5120,chunk_4953_5120]; decide +kernel

private theorem prefix_4953_5632 : affineMoments 1048575 4953 19900 5632 = ![15632008,58301931092,0,61133918814768764,256649041206371988674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5376+d) :=
      moments_add _ _ _ 5376 256
    _ = _ := by rw [prefix_4953_5376,chunk_4953_5376]; decide +kernel

private theorem prefix_4953_5888 : affineMoments 1048575 4953 19900 5888 = ![16900104,65605530068,0,68792286970905212,300764674778216953538,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5632+d) :=
      moments_add _ _ _ 5632 256
    _ = _ := by rw [prefix_4953_5632,chunk_4953_5632]; decide +kernel

private theorem prefix_4953_6144 : affineMoments 1048575 4953 19900 6144 = ![18168200,73233761620,0,76791056730420860,348888536460340279490,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (5888+d) :=
      moments_add _ _ _ 5888 256
    _ = _ := by rw [prefix_4953_5888,chunk_4953_5888]; decide +kernel

private theorem prefix_4953_6400 : affineMoments 1048575 4953 19900 6400 = ![19436296,81186625748,0,85130228093315708,401194911873672116930,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6144+d) :=
      moments_add _ _ _ 6144 256
    _ = _ := by rw [prefix_4953_6144,chunk_4953_6144]; decide +kernel

private theorem prefix_4953_6656 : affineMoments 1048575 4953 19900 6656 = ![20704392,89464122452,0,93809801059589756,457858086639142616258,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6400+d) :=
      moments_add _ _ _ 6400 256
    _ = _ := by rw [prefix_4953_6400,chunk_4953_6400]; decide +kernel

private theorem prefix_4953_6912 : affineMoments 1048575 4953 19900 6912 = ![21972488,98066251732,0,102829775629243004,519052346377681927874,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6656+d) :=
      moments_add _ _ _ 6656 256
    _ = _ := by rw [prefix_4953_6656,chunk_4953_6656]; decide +kernel

private theorem prefix_4953_7168 : affineMoments 1048575 4953 19900 7168 = ![23240584,106993013588,0,112190151802275452,584951976710220202178,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (6912+d) :=
      moments_add _ _ _ 6912 256
    _ = _ := by rw [prefix_4953_6912,chunk_4953_6912]; decide +kernel

private theorem prefix_4953_7424 : affineMoments 1048575 4953 19900 7424 = ![24508680,116244408020,0,121890929578687100,655731263257687589570,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7168+d) :=
      moments_add _ _ _ 7168 256
    _ = _ := by rw [prefix_4953_7168,chunk_4953_7168]; decide +kernel

private theorem prefix_4953_7680 : affineMoments 1048575 4953 19900 7680 = ![25776776,125820435028,0,131932108958477948,731564491641014240450,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7424+d) :=
      moments_add _ _ _ 7424 256
    _ = _ := by rw [prefix_4953_7424,chunk_4953_7424]; decide +kernel

private theorem prefix_4953_7936 : affineMoments 1048575 4953 19900 7936 = ![27044872,135721094612,0,142313689941647996,812625947481130305218,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7680+d) :=
      moments_add _ _ _ 7680 256
    _ = _ := by rw [prefix_4953_7680,chunk_4953_7680]; decide +kernel

private theorem prefix_4953_8192 : affineMoments 1048575 4953 19900 8192 = ![28312968,145946386772,0,153035672528197244,899089916398965934274,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (7936+d) :=
      moments_add _ _ _ 7936 256
    _ = _ := by rw [prefix_4953_7936,chunk_4953_7936]; decide +kernel

private theorem prefix_4953_8448 : affineMoments 1048575 4953 19900 8448 = ![29581064,156496311508,0,164098056718125692,991130684015451278018,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8192+d) :=
      moments_add _ _ _ 8192 256
    _ = _ := by rw [prefix_4953_8192,chunk_4953_8192]; decide +kernel

private theorem prefix_4953_8704 : affineMoments 1048575 4953 19900 8704 = ![30849160,167370868820,0,175500842511433340,1088922535951516486850,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8448+d) :=
      moments_add _ _ _ 8448 256
    _ = _ := by rw [prefix_4953_8448,chunk_4953_8448]; decide +kernel

private theorem prefix_4953_8960 : affineMoments 1048575 4953 19900 8960 = ![32117256,178570058708,0,187244029908120188,1192639757828091711170,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8704+d) :=
      moments_add _ _ _ 8704 256
    _ = _ := by rw [prefix_4953_8704,chunk_4953_8704]; decide +kernel

private theorem prefix_4953_9216 : affineMoments 1048575 4953 19900 9216 = ![33385352,190093881172,0,199327618908186236,1302456635266107101378,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (8960+d) :=
      moments_add _ _ _ 8960 256
    _ = _ := by rw [prefix_4953_8960,chunk_4953_8960]; decide +kernel

private theorem prefix_4953_9472 : affineMoments 1048575 4953 19900 9472 = ![34653448,201942336212,0,211751609511631484,1418547453886492807874,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9216+d) :=
      moments_add _ _ _ 9216 256
    _ = _ := by rw [prefix_4953_9216,chunk_4953_9216]; decide +kernel

private theorem prefix_4953_9728 : affineMoments 1048575 4953 19900 9728 = ![35921544,214115423828,0,224516001718455932,1541086499310178981058,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9472+d) :=
      moments_add _ _ _ 9472 256
    _ = _ := by rw [prefix_4953_9472,chunk_4953_9472]; decide +kernel

private theorem prefix_4953_9984 : affineMoments 1048575 4953 19900 9984 = ![37189640,226613144020,0,237620795528659580,1670248057158095771330,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9728+d) :=
      moments_add _ _ _ 9728 256
    _ = _ := by rw [prefix_4953_9728,chunk_4953_9728]; decide +kernel

private theorem prefix_4953_10240 : affineMoments 1048575 4953 19900 10240 = ![38457736,239435496788,0,251065990942242428,1806206413051173329090,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (9984+d) :=
      moments_add _ _ _ 9984 256
    _ = _ := by rw [prefix_4953_9984,chunk_4953_9984]; decide +kernel

private theorem prefix_4953_10496 : affineMoments 1048575 4953 19900 10496 = ![39725832,252582482132,0,264851587959204476,1949135852610341804738,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (10240+d) :=
      moments_add _ _ _ 10240 256
    _ = _ := by rw [prefix_4953_10240,chunk_4953_10240]; decide +kernel

private theorem prefix_4953_10752 : affineMoments 1048575 4953 19900 10752 = ![40993928,266054100052,0,278977586579545724,2099210661456531348674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (10496+d) :=
      moments_add _ _ _ 10496 256
    _ = _ := by rw [prefix_4953_10496,chunk_4953_10496]; decide +kernel

private theorem prefix_4953_11008 : affineMoments 1048575 4953 19900 11008 = ![42262024,279850350548,0,293443986803266172,2256605125210672111298,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (10752+d) :=
      moments_add _ _ _ 10752 256
    _ = _ := by rw [prefix_4953_10752,chunk_4953_10752]; decide +kernel

private theorem prefix_4953_11264 : affineMoments 1048575 4953 19900 11264 = ![43530120,293971233620,0,308250788630365820,2421493529493694243010,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11008+d) :=
      moments_add _ _ _ 11008 256
    _ = _ := by rw [prefix_4953_11008,chunk_4953_11008]; decide +kernel

private theorem prefix_4953_11520 : affineMoments 1048575 4953 19900 11520 = ![44798216,308416749268,0,323397992060844668,2594050159926527894210,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11264+d) :=
      moments_add _ _ _ 11264 256
    _ = _ := by rw [prefix_4953_11264,chunk_4953_11264]; decide +kernel

private theorem prefix_4953_11776 : affineMoments 1048575 4953 19900 11776 = ![46066312,323186897492,0,338885597094702716,2774449302130103215298,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11520+d) :=
      moments_add _ _ _ 11520 256
    _ = _ := by rw [prefix_4953_11520,chunk_4953_11520]; decide +kernel

private theorem prefix_4953_12032 : affineMoments 1048575 4953 19900 12032 = ![47334408,338281678292,0,354713603731939964,2962865241725350356674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (11776+d) :=
      moments_add _ _ _ 11776 256
    _ = _ := by rw [prefix_4953_11776,chunk_4953_11776]; decide +kernel

private theorem prefix_4953_12288 : affineMoments 1048575 4953 19900 12288 = ![48602504,353701091668,0,370882011972556412,3159472264333199468738,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12032+d) :=
      moments_add _ _ _ 12032 256
    _ = _ := by rw [prefix_4953_12032,chunk_4953_12032]; decide +kernel

private theorem prefix_4953_12544 : affineMoments 1048575 4953 19900 12544 = ![49870600,369445137620,0,387390821816552060,3364444655574580701890,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12288+d) :=
      moments_add _ _ _ 12288 256
    _ = _ := by rw [prefix_4953_12288,chunk_4953_12288]; decide +kernel

private theorem prefix_4953_12800 : affineMoments 1048575 4953 19900 12800 = ![51138696,385513816148,0,404240033263926908,3577956701070424206530,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12544+d) :=
      moments_add _ _ _ 12544 256
    _ = _ := by rw [prefix_4953_12544,chunk_4953_12544]; decide +kernel

private theorem prefix_4953_13056 : affineMoments 1048575 4953 19900 13056 = ![52406792,401907127252,0,421429646314680956,3800182686441660133058,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (12800+d) :=
      moments_add _ _ _ 12800 256
    _ = _ := by rw [prefix_4953_12800,chunk_4953_12800]; decide +kernel

private theorem prefix_4953_13312 : affineMoments 1048575 4953 19900 13312 = ![53674888,418625070932,0,438959660968814204,4031296897309218631874,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13056+d) :=
      moments_add _ _ _ 13056 256
    _ = _ := by rw [prefix_4953_13056,chunk_4953_13056]; decide +kernel

private theorem prefix_4953_13568 : affineMoments 1048575 4953 19900 13568 = ![54942984,435667647188,0,456830077226326652,4271473619294029853378,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13312+d) :=
      moments_add _ _ _ 13312 256
    _ = _ := by rw [prefix_4953_13312,chunk_4953_13312]; decide +kernel

private theorem prefix_4953_13824 : affineMoments 1048575 4953 19900 13824 = ![56211080,453034856020,0,475040895087218300,4520887138017023947970,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13568+d) :=
      moments_add _ _ _ 13568 256
    _ = _ := by rw [prefix_4953_13568,chunk_4953_13568]; decide +kernel

private theorem prefix_4953_14080 : affineMoments 1048575 4953 19900 14080 = ![57479176,470726697428,0,493592114551489148,4779711739099131066050,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (13824+d) :=
      moments_add _ _ _ 13824 256
    _ = _ := by rw [prefix_4953_13824,chunk_4953_13824]; decide +kernel

private theorem prefix_4953_14336 : affineMoments 1048575 4953 19900 14336 = ![58747272,488743171412,0,512483735619139196,5048121708161281358018,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14080+d) :=
      moments_add _ _ _ 14080 256
    _ = _ := by rw [prefix_4953_14080,chunk_4953_14080]; decide +kernel

private theorem prefix_4953_14592 : affineMoments 1048575 4953 19900 14592 = ![60015368,507084277972,0,531715758290168444,5326291330824404974274,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14336+d) :=
      moments_add _ _ _ 14336 256
    _ = _ := by rw [prefix_4953_14336,chunk_4953_14336]; decide +kernel

private theorem prefix_4953_14848 : affineMoments 1048575 4953 19900 14848 = ![61283464,525750017108,0,551288182564576892,5614394892709432065218,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14592+d) :=
      moments_add _ _ _ 14592 256
    _ = _ := by rw [prefix_4953_14592,chunk_4953_14592]; decide +kernel

private theorem prefix_4953_15104 : affineMoments 1048575 4953 19900 15104 = ![62551560,544740388820,0,571201008442364540,5912606679437292781250,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (14848+d) :=
      moments_add _ _ _ 14848 256
    _ = _ := by rw [prefix_4953_14848,chunk_4953_14848]; decide +kernel

private theorem prefix_4953_15360 : affineMoments 1048575 4953 19900 15360 = ![63819656,564055393108,0,591454235923531388,6221100976628917272770,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15104+d) :=
      moments_add _ _ _ 15104 256
    _ = _ := by rw [prefix_4953_15104,chunk_4953_15104]; decide +kernel

private theorem prefix_4953_15616 : affineMoments 1048575 4953 19900 15616 = ![65087752,583695029972,0,612047865008077436,6540052069905235690178,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15360+d) :=
      moments_add _ _ _ 15360 256
    _ = _ := by rw [prefix_4953_15360,chunk_4953_15360]; decide +kernel

private theorem prefix_4953_15872 : affineMoments 1048575 4953 19900 15872 = ![66355848,603659299412,0,632981895696002684,6869634244887178183874,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15616+d) :=
      moments_add _ _ _ 15616 256
    _ = _ := by rw [prefix_4953_15616,chunk_4953_15616]; decide +kernel

private theorem prefix_4953_16128 : affineMoments 1048575 4953 19900 16128 = ![67623944,623948201428,0,654256327987307132,7210021787195674904258,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (15872+d) :=
      moments_add _ _ _ 15872 256
    _ = _ := by rw [prefix_4953_15872,chunk_4953_15872]; decide +kernel

private theorem prefix_4953_16384 : affineMoments 1048575 4953 19900 16384 = ![68892040,644561736020,0,675871161881990780,7561388982451656001730,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16128+d) :=
      moments_add _ _ _ 16128 256
    _ = _ := by rw [prefix_4953_16128,chunk_4953_16128]; decide +kernel

private theorem prefix_4953_16640 : affineMoments 1048575 4953 19900 16640 = ![70160136,665499903188,0,697826397380053628,7923910116276051626690,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16384+d) :=
      moments_add _ _ _ 16384 256
    _ = _ := by rw [prefix_4953_16384,chunk_4953_16384]; decide +kernel

private theorem prefix_4953_16896 : affineMoments 1048575 4953 19900 16896 = ![71428232,686762702932,0,720122034481495676,8297759474289791929538,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16640+d) :=
      moments_add _ _ _ 16640 256
    _ = _ := by rw [prefix_4953_16640,chunk_4953_16640]; decide +kernel

private theorem prefix_4953_17152 : affineMoments 1048575 4953 19900 17152 = ![72696328,708350135252,0,742758073186316924,8683111342113807060674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (16896+d) :=
      moments_add _ _ _ 16896 256
    _ = _ := by rw [prefix_4953_16896,chunk_4953_16896]; decide +kernel

private theorem prefix_4953_17408 : affineMoments 1048575 4953 19900 17408 = ![73964424,730262200148,0,765734513494517372,9080140005369027170498,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17152+d) :=
      moments_add _ _ _ 17152 256
    _ = _ := by rw [prefix_4953_17152,chunk_4953_17152]; decide +kernel

private theorem prefix_4953_17664 : affineMoments 1048575 4953 19900 17664 = ![75232520,752498897620,0,789051355406097020,9489019749676382409410,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17408+d) :=
      moments_add _ _ _ 17408 256
    _ = _ := by rw [prefix_4953_17408,chunk_4953_17408]; decide +kernel

private theorem prefix_4953_17920 : affineMoments 1048575 4953 19900 17920 = ![76500616,775060227668,0,812708598921055868,9909924860656802927810,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17664+d) :=
      moments_add _ _ _ 17664 256
    _ = _ := by rw [prefix_4953_17664,chunk_4953_17664]; decide +kernel

private theorem prefix_4953_18176 : affineMoments 1048575 4953 19900 18176 = ![77768712,797946190292,0,836706244039393916,10343029623931218876098,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (17920+d) :=
      moments_add _ _ _ 17920 256
    _ = _ := by rw [prefix_4953_17920,chunk_4953_17920]; decide +kernel

private theorem prefix_4953_18432 : affineMoments 1048575 4953 19900 18432 = ![79036808,821156785492,0,861044290761111164,10788508325120560404674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18176+d) :=
      moments_add _ _ _ 18176 256
    _ = _ := by rw [prefix_4953_18176,chunk_4953_18176]; decide +kernel

private theorem prefix_4953_18688 : affineMoments 1048575 4953 19900 18688 = ![80304904,844692013268,0,885722739086207612,11246535249845757663938,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18432+d) :=
      moments_add _ _ _ 18432 256
    _ = _ := by rw [prefix_4953_18432,chunk_4953_18432]; decide +kernel

private theorem prefix_4953_18944 : affineMoments 1048575 4953 19900 18944 = ![81573000,868551873620,0,910741589014683260,11717284683727740804290,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18688+d) :=
      moments_add _ _ _ 18688 256
    _ = _ := by rw [prefix_4953_18688,chunk_4953_18688]; decide +kernel

private theorem prefix_4953_19200 : affineMoments 1048575 4953 19900 19200 = ![82841096,892736366548,0,936100840546538108,12200930912387439976130,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (18944+d) :=
      moments_add _ _ _ 18944 256
    _ = _ := by rw [prefix_4953_18944,chunk_4953_18944]; decide +kernel

private theorem prefix_4953_19456 : affineMoments 1048575 4953 19900 19456 = ![84109192,917245492052,0,961800493681772156,12697648221445785329858,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19200+d) :=
      moments_add _ _ _ 19200 256
    _ = _ := by rw [prefix_4953_19200,chunk_4953_19200]; decide +kernel

private theorem prefix_4953_19712 : affineMoments 1048575 4953 19900 19712 = ![85377288,942079250132,0,987840548420385404,13207610896523707015874,0,0,0] := by

  calc
    _ = affineMoments 1048575 4953 19900 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19456+d) :=
      moments_add _ _ _ 19456 256
    _ = _ := by rw [prefix_4953_19456,chunk_4953_19456]; decide +kernel

private theorem prefix_4953_19968 : affineMoments 1048575 4953 19900 19968 = ![86643106,967192206078,11181580,1014173363061389718,13730043008911597716065,233849013204348635,223016037140,502595140] := by

  calc
    _ = affineMoments 1048575 4953 19900 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19712+d) :=
      moments_add _ _ _ 19712 256
    _ = _ := by rw [prefix_4953_19712,chunk_4953_19712]; decide +kernel

private theorem prefix_4953_20224 : affineMoments 1048575 4953 19900 20224 = ![87861154,991668091646,247911948,1039838161636298774,14245767485374288949921,5228833835205368091,4986609899796,53162134596] := by

  calc
    _ = affineMoments 1048575 4953 19900 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (19968+d) :=
      moments_add _ _ _ 19968 256
    _ = _ := by rw [prefix_4953_19968,chunk_4953_19968]; decide +kernel

private theorem prefix_4953_20480 : affineMoments 1048575 4953 19900 20480 = ![89013666,1015122041598,766873100,1064431384093828758,14746253218349085647585,16309439905155384155,15553910736660,293136046660] := by

  calc
    _ = affineMoments 1048575 4953 19900 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20224+d) :=
      moments_add _ _ _ 20224 256
    _ = _ := by rw [prefix_4953_20224,chunk_4953_20224]; decide +kernel

private theorem prefix_4953_20736 : affineMoments 1048575 4953 19900 20736 = ![90100642,1037520501502,1534510604,1087917846112222486,15230226499953278554913,32902127343313104283,31377947751700,841186732100] := by

  calc
    _ = affineMoments 1048575 4953 19900 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20480+d) :=
      moments_add _ _ _ 20480 256
    _ = _ := by rw [prefix_4953_20480,chunk_4953_20480]; decide +kernel

private theorem prefix_4953_20992 : affineMoments 1048575 4953 19900 20992 = ![91122082,1058829916926,2517270028,1110262363369722774,15696386600745048900449,54406334710827718619,51885980345108,1792306787908] := by

  calc
    _ = affineMoments 1048575 4953 19900 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20736+d) :=
      moments_add _ _ _ 20736 256
    _ = _ := by rw [prefix_4953_20736,chunk_4953_20736]; decide +kernel

private theorem prefix_4953_21248 : affineMoments 1048575 4953 19900 21248 = ![92077986,1079016733438,3681596940,1131429751544572438,16143405769723468395425,80194479009738899995,76479498113300,3215719007300] := by

  calc
    _ = affineMoments 1048575 4953 19900 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (20992+d) :=
      moments_add _ _ _ 20992 256
    _ = _ := by rw [prefix_4953_20992,chunk_4953_20992]; decide +kernel

private theorem prefix_4953_21504 : affineMoments 1048575 4953 19900 21504 = ![92968354,1098047396606,4993936908,1151384826315014294,16569929234328499233761,109611955682976803931,104534220848916,5154876379716] := by

  calc
    _ = affineMoments 1048575 4953 19900 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (21248+d) :=
      moments_add _ _ _ 21248 256
    _ = _ := by rw [prefix_4953_21248,chunk_4953_21248]; decide +kernel

private theorem prefix_4953_21760 : affineMoments 1048575 4953 19900 21760 = ![93793186,1115888351998,6420735500,1170092403359291158,16974575200440994092065,141977138614362068635,135400098540820,7627462090820] := by

  calc
    _ = affineMoments 1048575 4953 19900 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (21504+d) :=
      moments_add _ _ _ 21504 256
    _ = _ := by rw [prefix_4953_21504,chunk_4953_21504]; decide +kernel

private theorem prefix_4953_22016 : affineMoments 1048575 4953 19900 22016 = ![94552482,1132506045182,7928438284,1187517298355645846,17355934852382696129633,176581380128605815003,168401311374100,10625389522500] := by

  calc
    _ = affineMoments 1048575 4953 19900 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (21760+d) :=
      moments_add _ _ _ 21760 256
    _ = _ := by rw [prefix_4953_21760,chunk_4953_21760]; decide +kernel

private theorem prefix_4953_22272 : affineMoments 1048575 4953 19900 22272 = ![95246242,1147866921726,9483490828,1203624326982321174,17712572352916238988449,212689010991309646619,202836269730068,14114802252868] := by

  calc
    _ = affineMoments 1048575 4953 19900 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22016+d) :=
      moments_add _ _ _ 22016 256
    _ = _ := by rw [prefix_4953_22016,chunk_4953_22016]; decide +kernel

private theorem prefix_4953_22528 : affineMoments 1048575 4953 19900 22528 = ![95874466,1161937427198,11052338700,1218378304917559958,18043024843245146793185,249537340408965649755,237977614186260,18036074056260] := by

  calc
    _ = affineMoments 1048575 4953 19900 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22272+d) :=
      moments_add _ _ _ 22272 256
    _ = _ := by rw [prefix_4953_22272,chunk_4953_22272]; decide +kernel

private theorem prefix_4953_22784 : affineMoments 1048575 4953 19900 22784 = ![96437154,1174684007166,12601427468,1231744047839605014,18345802443013834151201,286336656028956393371,273072215516436,22303808903236] := by

  calc
    _ = affineMoments 1048575 4953 19900 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22528+d) :=
      moments_add _ _ _ 22528 256
    _ = _ := by rw [prefix_4953_22528,chunk_4953_22528]; decide +kernel

private theorem prefix_4953_23040 : affineMoments 1048575 4953 19900 23040 = ![96934306,1186073107198,14097202700,1243686371426699158,18619388250307606152545,322270223939554929115,307341174690580,26806840960580] := by

  calc
    _ = affineMoments 1048575 4953 19900 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (22784+d) :=
      moments_add _ _ _ 22784 256
    _ = _ := by rw [prefix_4953_22784,chunk_4953_22784]; decide +kernel

private theorem prefix_4953_23296 : affineMoments 1048575 4953 19900 23296 = ![97365922,1196071172862,15506109964,1254170091357085206,18862238341652658369953,356494288669924791323,339979822874900,31408234591300] := by

  calc
    _ = affineMoments 1048575 4953 19900 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23040+d) :=
      moments_add _ _ _ 23040 256
    _ = _ := by rw [prefix_4953_23040,chunk_4953_23040]; decide +kernel

private theorem prefix_4953_23552 : affineMoments 1048575 4953 19900 23552 = ![97732002,1204644649726,16794594828,1263160023309005974,19072781772016076858849,388138073190119997019,370157721431828,35945284354628] := by

  calc
    _ = affineMoments 1048575 4953 19900 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23296+d) :=
      moments_add _ _ _ 23296 256
    _ = _ := by rw [prefix_4953_23296,chunk_4953_23296]; decide +kernel

private theorem prefix_4953_23808 : affineMoments 1048575 4953 19900 23808 = ![98032546,1211759983358,17929102860,1270620982960704278,19249420574805838157345,416303778911085045915,397018661920020,40229515006020] := by

  calc
    _ = affineMoments 1048575 4953 19900 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23552+d) :=
      moments_add _ _ _ 23552 256
    _ = _ := by rw [prefix_4953_23552,chunk_4953_23552]; decide +kernel

private theorem prefix_4953_24064 : affineMoments 1048575 4953 19900 24064 = ![98267554,1217383619326,18876079628,1276517785990422934,19390529761870809286241,440066585684654920411,419680666094356,44046681497156] := by

  calc
    _ = affineMoments 1048575 4953 19900 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (23808+d) :=
      moments_add _ _ _ 23808 256
    _ = _ := by rw [prefix_4953_23808,chunk_4953_23808]; decide +kernel

private theorem prefix_4953_24320 : affineMoments 1048575 4953 19900 24320 = ![98437026,1221482003198,19601970700,1280815248076404758,19494457323500747749025,458474651803555085595,437235985905940,47156768975940] := by

  calc
    _ = affineMoments 1048575 4953 19900 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (24064+d) :=
      moments_add _ _ _ 24064 256
    _ = _ := by rw [prefix_4953_24064,chunk_4953_24064]; decide +kernel

private theorem prefix_4953_24576 : affineMoments 1048575 4953 19900 24576 = ![98540962,1224021580542,20073221644,1283478184896892566,19559524228426301531873,470549114001401489243,448751103502100,49293992786500] := by

  calc
    _ = affineMoments 1048575 4953 19900 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (24320+d) :=
      moments_add _ _ _ 24320 256
    _ = _ := by rw [prefix_4953_24320,chunk_4953_24320]; decide +kernel

private theorem prefix_4953_24832 : affineMoments 1048575 4953 19900 24832 = ![98579362,1224968796926,20256278028,1284471412130129174,19584024423819009103649,475284087452700561819,453266731226388,50166798469188] := by

  calc
    _ = affineMoments 1048575 4953 19900 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4953 19900 (24576+d) :=
      moments_add _ _ _ 24576 256
    _ = _ := by rw [prefix_4953_24576,chunk_4953_24576]; decide +kernel

theorem source_moments : affineMoments 1048575 4953 19900 24854 = ![98579604,1224974807931,20257473233,1284477715118500194,19584180982894516656686,475315217059624816856,453296418766941,50172701430241] := by

  calc
    _ = affineMoments 1048575 4953 19900 24832 + ∑ d∈Finset.range 22,affineMomentAt 1048575 4953 19900 (24832+d) :=
      moments_add _ _ _ 24832 22
    _ = _ := by rw [prefix_4953_24832,chunk_4953_24832]; decide +kernel

private theorem chunk_4952_0 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (0+d)) = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by decide +kernel

private theorem chunk_4952_256 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (256+d)) = ![98432,39146752,0,41048285905024,16867898760961984,0,0,0] := by decide +kernel

private theorem chunk_4952_512 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (512+d)) = ![163968,106255616,0,111416929419392,73127594891009984,0,0,0] := by decide +kernel

private theorem chunk_4952_768 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (768+d)) = ![229504,206918912,0,216969894690944,196923596633972672,0,0,0] := by decide +kernel

private theorem chunk_4952_1024 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1024+d)) = ![295040,341136640,0,357707181719680,415277463099367360,0,0,0] := by decide +kernel

private theorem chunk_4952_1280 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1280+d)) = ![360576,508908800,0,533628790505600,755210753396711360,0,0,0] := by decide +kernel

private theorem chunk_4952_1536 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1536+d)) = ![426112,710235392,0,744734721048704,1243745026635521984,0,0,0] := by decide +kernel

private theorem chunk_4952_1792 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1792+d)) = ![491648,945116416,0,991024973348992,1907901841925316544,0,0,0] := by decide +kernel

private theorem chunk_4952_2048 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2048+d)) = ![557184,1213551872,0,1272499547406464,2774702758375612352,0,0,0] := by decide +kernel

private theorem chunk_4952_2304 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2304+d)) = ![622720,1515541760,0,1589158443221120,3871169335095926720,0,0,0] := by decide +kernel

private theorem chunk_4952_2560 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2560+d)) = ![688256,1851086080,0,1941001660792960,5224323131195776960,0,0,0] := by decide +kernel

private theorem chunk_4952_2816 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2816+d)) = ![753792,2220184832,0,2328029200121984,6861185705784680384,0,0,0] := by decide +kernel

private theorem chunk_4952_3072 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3072+d)) = ![819328,2622838016,0,2750241061208192,8808778617972154304,0,0,0] := by decide +kernel

private theorem chunk_4952_3328 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3328+d)) = ![884864,3059045632,0,3207637244051584,11094123426867716032,0,0,0] := by decide +kernel

private theorem chunk_4952_3584 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3584+d)) = ![950400,3528807680,0,3700217748652160,13744241691580882880,0,0,0] := by decide +kernel

private theorem chunk_4952_3840 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3840+d)) = ![1015936,4032124160,0,4227982575009920,16786154971221172160,0,0,0] := by decide +kernel

private theorem chunk_4952_4096 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4096+d)) = ![1081472,4568995072,0,4790931723124864,20246884824898101184,0,0,0] := by decide +kernel

private theorem chunk_4952_4352 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4352+d)) = ![1147008,5139420416,0,5389065192996992,24153452811721187264,0,0,0] := by decide +kernel

private theorem chunk_4952_4608 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4608+d)) = ![1212544,5743400192,0,6022382984626304,28532880490799947712,0,0,0] := by decide +kernel

private theorem chunk_4952_4864 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4864+d)) = ![1263968,6309478260,0,6615958046685168,33032772948605113530,0,0,0] := by decide +kernel

private theorem chunk_4952_5120 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5120+d)) = ![1267840,6652990336,0,6976156202716288,36614639645673150208,0,0,0] := by decide +kernel

private theorem chunk_4952_5376 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5376+d)) = ![1267840,6977557376,0,7316489086684288,40273557643306555136,0,0,0] := by decide +kernel

private theorem chunk_4952_5632 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5632+d)) = ![1267840,7302124416,0,7656821970652288,44106726077531576064,0,0,0] := by decide +kernel

private theorem chunk_4952_5888 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5888+d)) = ![1267840,7626691456,0,7997154854620288,48114144948348212992,0,0,0] := by decide +kernel

private theorem chunk_4952_6144 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6144+d)) = ![1267840,7951258496,0,8337487738588288,52295814255756465920,0,0,0] := by decide +kernel

private theorem chunk_4952_6400 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6400+d)) = ![1267840,8275825536,0,8677820622556288,56651733999756334848,0,0,0] := by decide +kernel

private theorem chunk_4952_6656 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6656+d)) = ![1267840,8600392576,0,9018153506524288,61181904180347819776,0,0,0] := by decide +kernel

private theorem chunk_4952_6912 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6912+d)) = ![1267840,8924959616,0,9358486390492288,65886324797530920704,0,0,0] := by decide +kernel

private theorem chunk_4952_7168 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7168+d)) = ![1267840,9249526656,0,9698819274460288,70764995851305637632,0,0,0] := by decide +kernel

private theorem chunk_4952_7424 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7424+d)) = ![1267840,9574093696,0,10039152158428288,75817917341671970560,0,0,0] := by decide +kernel

private theorem chunk_4952_7680 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7680+d)) = ![1267840,9898660736,0,10379485042396288,81045089268629919488,0,0,0] := by decide +kernel

private theorem chunk_4952_7936 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7936+d)) = ![1267840,10223227776,0,10719817926364288,86446511632179484416,0,0,0] := by decide +kernel

private theorem chunk_4952_8192 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8192+d)) = ![1267840,10547794816,0,11060150810332288,92022184432320665344,0,0,0] := by decide +kernel

private theorem chunk_4952_8448 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8448+d)) = ![1267840,10872361856,0,11400483694300288,97772107669053462272,0,0,0] := by decide +kernel

private theorem chunk_4952_8704 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8704+d)) = ![1267840,11196928896,0,11740816578268288,103696281342377875200,0,0,0] := by decide +kernel

private theorem chunk_4952_8960 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8960+d)) = ![1267840,11521495936,0,12081149462236288,109794705452293904128,0,0,0] := by decide +kernel

private theorem chunk_4952_9216 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9216+d)) = ![1267840,11846062976,0,12421482346204288,116067379998801549056,0,0,0] := by decide +kernel

private theorem chunk_4952_9472 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9472+d)) = ![1267840,12170630016,0,12761815230172288,122514304981900809984,0,0,0] := by decide +kernel

private theorem chunk_4952_9728 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9728+d)) = ![1267840,12495197056,0,13102148114140288,129135480401591686912,0,0,0] := by decide +kernel

private theorem chunk_4952_9984 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9984+d)) = ![1267840,12819764096,0,13442480998108288,135930906257874179840,0,0,0] := by decide +kernel

private theorem chunk_4952_10240 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (10240+d)) = ![1267840,13144331136,0,13782813882076288,142900582550748288768,0,0,0] := by decide +kernel

private theorem chunk_4952_10496 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (10496+d)) = ![1267840,13468898176,0,14123146766044288,150044509280214013696,0,0,0] := by decide +kernel

private theorem chunk_4952_10752 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (10752+d)) = ![1267840,13793465216,0,14463479650012288,157362686446271354624,0,0,0] := by decide +kernel

private theorem chunk_4952_11008 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11008+d)) = ![1267840,14118032256,0,14803812533980288,164855114048920311552,0,0,0] := by decide +kernel

private theorem chunk_4952_11264 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11264+d)) = ![1267840,14442599296,0,15144145417948288,172521792088160884480,0,0,0] := by decide +kernel

private theorem chunk_4952_11520 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11520+d)) = ![1267840,14767166336,0,15484478301916288,180362720563993073408,0,0,0] := by decide +kernel

private theorem chunk_4952_11776 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11776+d)) = ![1267840,15091733376,0,15824811185884288,188377899476416878336,0,0,0] := by decide +kernel

private theorem chunk_4952_12032 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12032+d)) = ![1267840,15416300416,0,16165144069852288,196567328825432299264,0,0,0] := by decide +kernel

private theorem chunk_4952_12288 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12288+d)) = ![1267840,15740867456,0,16505476953820288,204931008611039336192,0,0,0] := by decide +kernel

private theorem chunk_4952_12544 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12544+d)) = ![1267840,16065434496,0,16845809837788288,213468938833237989120,0,0,0] := by decide +kernel

private theorem chunk_4952_12800 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12800+d)) = ![1267840,16390001536,0,17186142721756288,222181119492028258048,0,0,0] := by decide +kernel

private theorem chunk_4952_13056 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13056+d)) = ![1267840,16714568576,0,17526475605724288,231067550587410142976,0,0,0] := by decide +kernel

private theorem chunk_4952_13312 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13312+d)) = ![1267840,17039135616,0,17866808489692288,240128232119383643904,0,0,0] := by decide +kernel

private theorem chunk_4952_13568 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13568+d)) = ![1267840,17363702656,0,18207141373660288,249363164087948760832,0,0,0] := by decide +kernel

private theorem chunk_4952_13824 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13824+d)) = ![1267840,17688269696,0,18547474257628288,258772346493105493760,0,0,0] := by decide +kernel

private theorem chunk_4952_14080 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14080+d)) = ![1267840,18012836736,0,18887807141596288,268355779334853842688,0,0,0] := by decide +kernel

private theorem chunk_4952_14336 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14336+d)) = ![1267840,18337403776,0,19228140025564288,278113462613193807616,0,0,0] := by decide +kernel

private theorem chunk_4952_14592 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14592+d)) = ![1267840,18661970816,0,19568472909532288,288045396328125388544,0,0,0] := by decide +kernel

private theorem chunk_4952_14848 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14848+d)) = ![1267840,18986537856,0,19908805793500288,298151580479648585472,0,0,0] := by decide +kernel

private theorem chunk_4952_15104 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15104+d)) = ![1267840,19311104896,0,20249138677468288,308432015067763398400,0,0,0] := by decide +kernel

private theorem chunk_4952_15360 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15360+d)) = ![1267840,19635671936,0,20589471561436288,318886700092469827328,0,0,0] := by decide +kernel

private theorem chunk_4952_15616 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15616+d)) = ![1267840,19960238976,0,20929804445404288,329515635553767872256,0,0,0] := by decide +kernel

private theorem chunk_4952_15872 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15872+d)) = ![1267840,20284806016,0,21270137329372288,340318821451657533184,0,0,0] := by decide +kernel

private theorem chunk_4952_16128 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16128+d)) = ![1267840,20609373056,0,21610470213340288,351296257786138810112,0,0,0] := by decide +kernel

private theorem chunk_4952_16384 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16384+d)) = ![1267840,20933940096,0,21950803097308288,362447944557211703040,0,0,0] := by decide +kernel

private theorem chunk_4952_16640 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16640+d)) = ![1267840,21258507136,0,22291135981276288,373773881764876211968,0,0,0] := by decide +kernel

private theorem chunk_4952_16896 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16896+d)) = ![1267840,21583074176,0,22631468865244288,385274069409132336896,0,0,0] := by decide +kernel

private theorem chunk_4952_17152 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17152+d)) = ![1267840,21907641216,0,22971801749212288,396948507489980077824,0,0,0] := by decide +kernel

private theorem chunk_4952_17408 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17408+d)) = ![1267840,22232208256,0,23312134633180288,408797196007419434752,0,0,0] := by decide +kernel

private theorem chunk_4952_17664 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17664+d)) = ![1267840,22556775296,0,23652467517148288,420820134961450407680,0,0,0] := by decide +kernel

private theorem chunk_4952_17920 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17920+d)) = ![1267840,22881342336,0,23992800401116288,433017324352072996608,0,0,0] := by decide +kernel

private theorem chunk_4952_18176 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18176+d)) = ![1267840,23205909376,0,24333133285084288,445388764179287201536,0,0,0] := by decide +kernel

private theorem chunk_4952_18432 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18432+d)) = ![1267840,23530476416,0,24673466169052288,457934454443093022464,0,0,0] := by decide +kernel

private theorem chunk_4952_18688 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18688+d)) = ![1267840,23855043456,0,25013799053020288,470654395143490459392,0,0,0] := by decide +kernel

private theorem chunk_4952_18944 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18944+d)) = ![1267840,24179610496,0,25354131936988288,483548586280479512320,0,0,0] := by decide +kernel

private theorem chunk_4952_19200 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19200+d)) = ![1267840,24504177536,0,25694464820956288,496617027854060181248,0,0,0] := by decide +kernel

private theorem chunk_4952_19456 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19456+d)) = ![1267840,24828744576,0,26034797704924288,509859719864232466176,0,0,0] := by decide +kernel

private theorem chunk_4952_19712 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19712+d)) = ![1265284,25102335604,12536736,26321678417169028,522210629254671615394,262172824832479674,250027757832,596858376] := by decide +kernel

private theorem chunk_4952_19968 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19968+d)) = ![1216768,24450163200,241347072,25637826744353024,515182454014630258240,5092253108982492736,4856356229888,54514885376] := by decide +kernel

private theorem chunk_4952_20224 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20224+d)) = ![1151232,23427899904,522988032,24565907030180096,499929812993603511872,11166526721140321856,10649241244416,243871359744] := by decide +kernel

private theorem chunk_4952_20480 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20480+d)) = ![1085696,22372082176,771074560,23458802994249984,483403288168309057088,16666943794711375424,15894853473024,553554027264] := by decide +kernel

private theorem chunk_4952_20736 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20736+d)) = ![1020160,21282710016,985606656,22316514636562688,465575857979637376576,21566482770586136128,20567423111936,957793084160] := by decide +kernel

private theorem chunk_4952_20992 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20992+d)) = ![954624,20159783424,1166584320,21139041957118208,446420500868478953024,25838122089655086656,24641180357376,1430818726656] := by decide +kernel

private theorem chunk_4952_21248 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (21248+d)) = ![889088,19003302400,1314007552,19926384955916544,425910195275724269120,29454840192808709696,28090355405568,1946861150976] := by decide +kernel

private theorem chunk_4952_21504 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (21504+d)) = ![823552,17813266944,1427876352,18678543632957696,404017919642263807552,32389615520937487936,30889178452736,2480150553344] := by decide +kernel

private theorem chunk_4952_21760 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (21760+d)) = ![758016,16589677056,1508190720,17395517988241664,380716652408988051008,34615426514931904064,33011879695104,3004917129984] := by decide +kernel

private theorem chunk_4952_22016 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22016+d)) = ![692480,15332532736,1554950656,16077308021768448,355979372016787482176,36105251615682440768,34432689328896,3495391077120] := by decide +kernel

private theorem chunk_4952_22272 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22272+d)) = ![626944,14041833984,1568156160,14723913733538048,329779056906552583744,36832069264079580736,35125837550336,3925802590976] := by decide +kernel

private theorem chunk_4952_22528 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22528+d)) = ![561408,12717580800,1547807232,13335335123550464,302088685519173838400,36768857901013806656,35065554555648,4270381867776] := by decide +kernel

private theorem chunk_4952_22784 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22784+d)) = ![495872,11359773184,1493903872,11911572191805696,272881236295541728832,35888595967375601216,34226070541056,4503359103744] := by decide +kernel

private theorem chunk_4952_23040 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23040+d)) = ![430336,9968411136,1406446080,10452624938303744,242129687676546737728,34164261904055447104,32581615702784,4598964495104] := by decide +kernel

private theorem chunk_4952_23296 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23296+d)) = ![364800,8543494656,1285433856,8958493363044608,209807018103079347776,31568834151943827008,30106420237056,4531428238080] := by decide +kernel

private theorem chunk_4952_23552 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23552+d)) = ![299264,7085023744,1130867200,7429177466028288,175886206016030041664,28075291151931223616,26774714340096,4274980528896] := by decide +kernel

private theorem chunk_4952_23808 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23808+d)) = ![233728,5592998400,942746112,5864677247254784,140340229856289302080,23656611344908119616,22560728208128,3803851563776] := by decide +kernel

private theorem chunk_4952_24064 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (24064+d)) = ![168192,4067418624,721070592,4264992706724096,103142068064747611712,18285773171764997696,17438692037376,3092271538944] := by decide +kernel

private theorem chunk_4952_24320 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (24320+d)) = ![102656,2508284416,465840640,2630123844436224,64264699082295453248,11935755073392340544,11382836024064,2114470650624] := by decide +kernel

private theorem chunk_4952_24576 :
    (∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (24576+d)) = ![37120,915595776,177056256,960070660391168,23681101349823309376,4579535490680630848,4367390364416,844679095040] := by decide +kernel

private theorem chunk_4952_24832 :
    (∑ d∈Finset.range 17,affineMomentAt 1048575 4952 19896 (24832+d)) = ![145,3601392,716472,3776328899176,93793386517731588,18659546739725892,17795150832,3540223920] := by decide +kernel

private theorem prefix_4952_256 : affineMoments 1048575 4952 19896 256 = ![32896,5592320,0,5863964147840,1122949134311360,0,0,0] := by

  simpa only [zero_add,affineMoments] using chunk_4952_0

private theorem prefix_4952_512 : affineMoments 1048575 4952 19896 512 = ![131328,44739072,0,46912250052864,17990847895273344,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 256 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (256+d) :=
      moments_add _ _ _ 256 256
    _ = _ := by rw [prefix_4952_256,chunk_4952_256]; decide +kernel

private theorem prefix_4952_768 : affineMoments 1048575 4952 19896 768 = ![295296,150994688,0,158329179472256,91118442786283328,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 512 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (512+d) :=
      moments_add _ _ _ 512 256
    _ = _ := by rw [prefix_4952_512,chunk_4952_512]; decide +kernel

private theorem prefix_4952_1024 : affineMoments 1048575 4952 19896 1024 = ![524800,357913600,0,375299074163200,288042039420256000,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 768 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (768+d) :=
      moments_add _ _ _ 768 256
    _ = _ := by rw [prefix_4952_768,chunk_4952_768]; decide +kernel

private theorem prefix_4952_1280 : affineMoments 1048575 4952 19896 1280 = ![819840,699050240,0,733006255882880,703319502519623360,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 1024 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1024+d) :=
      moments_add _ _ _ 1024 256
    _ = _ := by rw [prefix_4952_1024,chunk_4952_1024]; decide +kernel

private theorem prefix_4952_1536 : affineMoments 1048575 4952 19896 1536 = ![1180416,1207959040,0,1266635046388480,1458530255916334720,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 1280 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1280+d) :=
      moments_add _ _ _ 1280 256
    _ = _ := by rw [prefix_4952_1280,chunk_4952_1280]; decide +kernel

private theorem prefix_4952_1792 : affineMoments 1048575 4952 19896 1792 = ![1606528,1918194432,0,2011369767437184,2702275282551856704,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 1536 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1536+d) :=
      moments_add _ _ _ 1536 256
    _ = _ := by rw [prefix_4952_1536,chunk_4952_1536]; decide +kernel

private theorem prefix_4952_2048 : affineMoments 1048575 4952 19896 2048 = ![2098176,2863310848,0,3002394740786176,4610177124477173248,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 1792 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (1792+d) :=
      moments_add _ _ _ 1792 256
    _ = _ := by rw [prefix_4952_1792,chunk_4952_1792]; decide +kernel

private theorem prefix_4952_2304 : affineMoments 1048575 4952 19896 2304 = ![2655360,4076862720,0,4274894288192640,7384879882852785600,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 2048 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2048+d) :=
      moments_add _ _ _ 2048 256
    _ = _ := by rw [prefix_4952_2048,chunk_4952_2048]; decide +kernel

private theorem prefix_4952_2560 : affineMoments 1048575 4952 19896 2560 = ![3278080,5592404480,0,5864052731413760,11256049217948712320,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 2304 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2304+d) :=
      moments_add _ _ _ 2304 256
    _ = _ := by rw [prefix_4952_2304,chunk_4952_2304]; decide +kernel

private theorem prefix_4952_2816 : affineMoments 1048575 4952 19896 2816 = ![3966336,7443490560,0,7805054392206720,16480372349144489280,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 2560 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2560+d) :=
      moments_add _ _ _ 2560 256
    _ = _ := by rw [prefix_4952_2560,chunk_4952_2560]; decide +kernel

private theorem prefix_4952_3072 : affineMoments 1048575 4952 19896 3072 = ![4720128,9663675392,0,10133083592328704,23341558054929169664,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 2816 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (2816+d) :=
      moments_add _ _ _ 2816 256
    _ = _ := by rw [prefix_4952_2816,chunk_4952_2816]; decide +kernel

private theorem prefix_4952_3328 : affineMoments 1048575 4952 19896 3328 = ![5539456,12286513408,0,12883324653536896,32150336672901323968,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 3072 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3072+d) :=
      moments_add _ _ _ 3072 256
    _ = _ := by rw [prefix_4952_3072,chunk_4952_3072]; decide +kernel

private theorem prefix_4952_3584 : affineMoments 1048575 4952 19896 3584 = ![6424320,15345559040,0,16090961897588480,43244460099769040000,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 3328 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3328+d) :=
      moments_add _ _ _ 3328 256
    _ = _ := by rw [prefix_4952_3328,chunk_4952_3328]; decide +kernel

private theorem prefix_4952_3840 : affineMoments 1048575 4952 19896 3840 = ![7374720,18874366720,0,19791179646240640,56988701791349922880,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 3584 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3584+d) :=
      moments_add _ _ _ 3584 256
    _ = _ := by rw [prefix_4952_3584,chunk_4952_3584]; decide +kernel

private theorem prefix_4952_4096 : affineMoments 1048575 4952 19896 4096 = ![8390656,22906490880,0,24019162221250560,73774856762571095040,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 3840 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (3840+d) :=
      moments_add _ _ _ 3840 256
    _ = _ := by rw [prefix_4952_3840,chunk_4952_3840]; decide +kernel

private theorem prefix_4952_4352 : affineMoments 1048575 4952 19896 4352 = ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 4096 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4096+d) :=
      moments_add _ _ _ 4096 256
    _ = _ := by rw [prefix_4952_4096,chunk_4952_4096]; decide +kernel

private theorem prefix_4952_4608 : affineMoments 1048575 4952 19896 4608 = ![10619136,32614906368,0,34199159137372416,118175194399190383488,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 4352 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4352+d) :=
      moments_add _ _ _ 4352 256
    _ = _ := by rw [prefix_4952_4352,chunk_4952_4352]; decide +kernel

private theorem prefix_4952_4864 : affineMoments 1048575 4952 19896 4864 = ![11831680,38358306560,0,40221542121998720,146708074889990331200,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 4608 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4608+d) :=
      moments_add _ _ _ 4608 256
    _ = _ := by rw [prefix_4952_4608,chunk_4952_4608]; decide +kernel

private theorem prefix_4952_5120 : affineMoments 1048575 4952 19896 5120 = ![13095648,44667784820,0,46837500168683888,179740847838595444730,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 4864 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (4864+d) :=
      moments_add _ _ _ 4864 256
    _ = _ := by rw [prefix_4952_4864,chunk_4952_4864]; decide +kernel

private theorem prefix_4952_5376 : affineMoments 1048575 4952 19896 5376 = ![14363488,51320775156,0,53813656371400176,216355487484268594938,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 5120 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5120+d) :=
      moments_add _ _ _ 5120 256
    _ = _ := by rw [prefix_4952_5120,chunk_4952_5120]; decide +kernel

private theorem prefix_4952_5632 : affineMoments 1048575 4952 19896 5632 = ![15631328,58298332532,0,61130145458084464,256629045127575150074,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 5376 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5376+d) :=
      moments_add _ _ _ 5376 256
    _ = _ := by rw [prefix_4952_5376,chunk_4952_5376]; decide +kernel

private theorem prefix_4952_5888 : affineMoments 1048575 4952 19896 5888 = ![16899168,65600456948,0,68786967428736752,300735771205106726138,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 5632 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5632+d) :=
      moments_add _ _ _ 5632 256
    _ = _ := by rw [prefix_4952_5632,chunk_4952_5632]; decide +kernel

private theorem prefix_4952_6144 : affineMoments 1048575 4952 19896 6144 = ![18167008,73227148404,0,76784122283357040,348849916153454939130,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 5888 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (5888+d) :=
      moments_add _ _ _ 5888 256
    _ = _ := by rw [prefix_4952_5888,chunk_4952_5888]; decide +kernel

private theorem prefix_4952_6400 : affineMoments 1048575 4952 19896 6400 = ![19434848,81178406900,0,85121610021945328,401145730409211405050,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 6144 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6144+d) :=
      moments_add _ _ _ 6144 256
    _ = _ := by rw [prefix_4952_6144,chunk_4952_6144]; decide +kernel

private theorem prefix_4952_6656 : affineMoments 1048575 4952 19896 6656 = ![20702688,89454232436,0,93799430644501616,457797464408967739898,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 6400 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6400+d) :=
      moments_add _ _ _ 6400 256
    _ = _ := by rw [prefix_4952_6400,chunk_4952_6400]; decide +kernel

private theorem prefix_4952_6912 : affineMoments 1048575 4952 19896 6912 = ![21970528,98054625012,0,102817584151025904,518979368589315559674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 6656 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6656+d) :=
      moments_add _ _ _ 6656 256
    _ = _ := by rw [prefix_4952_6656,chunk_4952_6656]; decide +kernel

private theorem prefix_4952_7168 : affineMoments 1048575 4952 19896 7168 = ![23238368,106979584628,0,112176070541518192,584865693386846480378,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 6912 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (6912+d) :=
      moments_add _ _ _ 6912 256
    _ = _ := by rw [prefix_4952_6912,chunk_4952_6912]; decide +kernel

private theorem prefix_4952_7424 : affineMoments 1048575 4952 19896 7424 = ![24506208,116229111284,0,121874889815978480,655630689238152118010,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 7168 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7168+d) :=
      moments_add _ _ _ 7168 256
    _ = _ := by rw [prefix_4952_7168,chunk_4952_7168]; decide +kernel

private theorem prefix_4952_7680 : affineMoments 1048575 4952 19896 7680 = ![25774048,125803204980,0,131914041974406768,731448606579824088570,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 7424 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7424+d) :=
      moments_add _ _ _ 7424 256
    _ = _ := by rw [prefix_4952_7424,chunk_4952_7424]; decide +kernel

private theorem prefix_4952_7936 : affineMoments 1048575 4952 19896 7936 = ![27041888,135701865716,0,142293527016803056,812493695848454008058,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 7680 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7680+d) :=
      moments_add _ _ _ 7680 256
    _ = _ := by rw [prefix_4952_7680,chunk_4952_7680]; decide +kernel

private theorem prefix_4952_8192 : affineMoments 1048575 4952 19896 8192 = ![28309728,145925093492,0,153013344943167344,898940207480633492474,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 7936 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (7936+d) :=
      moments_add _ _ _ 7936 256
    _ = _ := by rw [prefix_4952_7936,chunk_4952_7936]; decide +kernel

private theorem prefix_4952_8448 : affineMoments 1048575 4952 19896 8448 = ![29577568,156472888308,0,164073495753499632,990962391912954157818,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 8192 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8192+d) :=
      moments_add _ _ _ 8192 256
    _ = _ := by rw [prefix_4952_8192,chunk_4952_8192]; decide +kernel

private theorem prefix_4952_8704 : affineMoments 1048575 4952 19896 8704 = ![30845408,167345250164,0,175473979447799920,1088734499582007620090,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 8448 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8448+d) :=
      moments_add _ _ _ 8448 256
    _ = _ := by rw [prefix_4952_8448,chunk_4952_8448]; decide +kernel

private theorem prefix_4952_8960 : affineMoments 1048575 4952 19896 8960 = ![32113248,178542179060,0,187214796026068208,1192430780924385495290,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 8704 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8704+d) :=
      moments_add _ _ _ 8704 256
    _ = _ := by rw [prefix_4952_8704,chunk_4952_8704]; decide +kernel

private theorem prefix_4952_9216 : affineMoments 1048575 4952 19896 9216 = ![33381088,190063674996,0,199295945488304496,1302225486376679399418,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 8960 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (8960+d) :=
      moments_add _ _ _ 8960 256
    _ = _ := by rw [prefix_4952_8960,chunk_4952_8960]; decide +kernel

private theorem prefix_4952_9472 : affineMoments 1048575 4952 19896 9472 = ![34648928,201909737972,0,211717427834508784,1418292866375480948474,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 9216 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9216+d) :=
      moments_add _ _ _ 9216 256
    _ = _ := by rw [prefix_4952_9216,chunk_4952_9216]; decide +kernel

private theorem prefix_4952_9728 : affineMoments 1048575 4952 19896 9728 = ![35916768,214080367988,0,224479243064681072,1540807171357381758458,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 9472 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9472+d) :=
      moments_add _ _ _ 9472 256
    _ = _ := by rw [prefix_4952_9472,chunk_4952_9472]; decide +kernel

private theorem prefix_4952_9984 : affineMoments 1048575 4952 19896 9984 = ![37184608,226575565044,0,237581391178821360,1669942651758973445370,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 9728 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9728+d) :=
      moments_add _ _ _ 9728 256
    _ = _ := by rw [prefix_4952_9728,chunk_4952_9728]; decide +kernel

private theorem prefix_4952_10240 : affineMoments 1048575 4952 19896 10240 = ![38452448,239395329140,0,251023872176929648,1805873558016847625210,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 9984 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (9984+d) :=
      moments_add _ _ _ 9984 256
    _ = _ := by rw [prefix_4952_9984,chunk_4952_9984]; decide +kernel

private theorem prefix_4952_10496 : affineMoments 1048575 4952 19896 10496 = ![39720288,252539660276,0,264806686059005936,1948774140567595913978,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 10240 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (10240+d) :=
      moments_add _ _ _ 10240 256
    _ = _ := by rw [prefix_4952_10240,chunk_4952_10240]; decide +kernel

private theorem prefix_4952_10752 : affineMoments 1048575 4952 19896 10752 = ![40988128,266008558452,0,278929832825050224,2098818649847809927674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 10496 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (10496+d) :=
      moments_add _ _ _ 10496 256
    _ = _ := by rw [prefix_4952_10496,chunk_4952_10496]; decide +kernel

private theorem prefix_4952_11008 : affineMoments 1048575 4952 19896 11008 = ![42255968,279802023668,0,293393312475062512,2256181336294081282298,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 10752 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (10752+d) :=
      moments_add _ _ _ 10752 256
    _ = _ := by rw [prefix_4952_10752,chunk_4952_10752]; decide +kernel

private theorem prefix_4952_11264 : affineMoments 1048575 4952 19896 11264 = ![43523808,293920055924,0,308197125009042800,2421036450343001593850,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 11008 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11008+d) :=
      moments_add _ _ _ 11008 256
    _ = _ := by rw [prefix_4952_11008,chunk_4952_11008]; decide +kernel

private theorem prefix_4952_11520 : affineMoments 1048575 4952 19896 11520 = ![44791648,308362655220,0,323341270426991088,2593558242431162478330,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 11264 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11264+d) :=
      moments_add _ _ _ 11264 256
    _ = _ := by rw [prefix_4952_11264,chunk_4952_11264]; decide +kernel

private theorem prefix_4952_11776 : affineMoments 1048575 4952 19896 11776 = ![46059488,323129821556,0,338825748728907376,2773920962995155551738,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 11520 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11520+d) :=
      moments_add _ _ _ 11520 256
    _ = _ := by rw [prefix_4952_11520,chunk_4952_11520]; decide +kernel

private theorem prefix_4952_12032 : affineMoments 1048575 4952 19896 12032 = ![47327328,338221554932,0,354650559914791664,2962298862471572430074,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 11776 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (11776+d) :=
      moments_add _ _ _ 11776 256
    _ = _ := by rw [prefix_4952_11776,chunk_4952_11776]; decide +kernel

private theorem prefix_4952_12288 : affineMoments 1048575 4952 19896 12288 = ![48595168,353637855348,0,370815703984643952,3158866191297004729338,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 12032 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12032+d) :=
      moments_add _ _ _ 12032 256
    _ = _ := by rw [prefix_4952_12032,chunk_4952_12032]; decide +kernel

private theorem prefix_4952_12544 : affineMoments 1048575 4952 19896 12544 = ![49863008,369378722804,0,387321180938464240,3363797199908044065530,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 12288 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12288+d) :=
      moments_add _ _ _ 12288 256
    _ = _ := by rw [prefix_4952_12288,chunk_4952_12288]; decide +kernel

private theorem prefix_4952_12800 : affineMoments 1048575 4952 19896 12800 = ![51130848,385444157300,0,404166990776252528,3577266138741282054650,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 12544 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12544+d) :=
      moments_add _ _ _ 12544 256
    _ = _ := by rw [prefix_4952_12544,chunk_4952_12544]; decide +kernel

private theorem prefix_4952_13056 : affineMoments 1048575 4952 19896 13056 = ![52398688,401834158836,0,421353133498008816,3799447258233310312698,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 12800 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (12800+d) :=
      moments_add _ _ _ 12800 256
    _ = _ := by rw [prefix_4952_12800,chunk_4952_12800]; decide +kernel

private theorem prefix_4952_13312 : affineMoments 1048575 4952 19896 13312 = ![53666528,418548727412,0,438879609103733104,4030514808820720455674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 13056 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13056+d) :=
      moments_add _ _ _ 13056 256
    _ = _ := by rw [prefix_4952_13056,chunk_4952_13056]; decide +kernel

private theorem prefix_4952_13568 : affineMoments 1048575 4952 19896 13568 = ![54934368,435587863028,0,456746417593425392,4270643040940104099578,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 13312 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13312+d) :=
      moments_add _ _ _ 13312 256
    _ = _ := by rw [prefix_4952_13312,chunk_4952_13312]; decide +kernel

private theorem prefix_4952_13824 : affineMoments 1048575 4952 19896 13824 = ![56202208,452951565684,0,474953558967085680,4520006205028052860410,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 13568 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13568+d) :=
      moments_add _ _ _ 13568 256
    _ = _ := by rw [prefix_4952_13568,chunk_4952_13568]; decide +kernel

private theorem prefix_4952_14080 : affineMoments 1048575 4952 19896 14080 = ![57470048,470639835380,0,493501033224713968,4778778551521158354170,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 13824 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (13824+d) :=
      moments_add _ _ _ 13824 256
    _ = _ := by rw [prefix_4952_13824,chunk_4952_13824]; decide +kernel

private theorem prefix_4952_14336 : affineMoments 1048575 4952 19896 14336 = ![58737888,488652672116,0,512388840366310256,5047134330856012196858,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 14080 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14080+d) :=
      moments_add _ _ _ 14080 256
    _ = _ := by rw [prefix_4952_14080,chunk_4952_14080]; decide +kernel

private theorem prefix_4952_14592 : affineMoments 1048575 4952 19896 14592 = ![60005728,506990075892,0,531616980391874544,5325247793469206004474,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 14336 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14336+d) :=
      moments_add _ _ _ 14336 256
    _ = _ := by rw [prefix_4952_14336,chunk_4952_14336]; decide +kernel

private theorem prefix_4952_14848 : affineMoments 1048575 4952 19896 14848 = ![61273568,525652046708,0,551185453301406832,5613293189797331393018,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 14592 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14592+d) :=
      moments_add _ _ _ 14592 256
    _ = _ := by rw [prefix_4952_14592,chunk_4952_14592]; decide +kernel

private theorem prefix_4952_15104 : affineMoments 1048575 4952 19896 15104 = ![62541408,544638584564,0,571094259094907120,5911444770276979978490,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 14848 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (14848+d) :=
      moments_add _ _ _ 14848 256
    _ = _ := by rw [prefix_4952_14848,chunk_4952_14848]; decide +kernel

private theorem prefix_4952_15360 : affineMoments 1048575 4952 19896 15360 = ![63809248,563949689460,0,591343397772375408,6219876785344743376890,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 15104 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15104+d) :=
      moments_add _ _ _ 15104 256
    _ = _ := by rw [prefix_4952_15104,chunk_4952_15104]; decide +kernel

private theorem prefix_4952_15616 : affineMoments 1048575 4952 19896 15616 = ![65077088,583585361396,0,611932869333811696,6538763485437213204218,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 15360 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15360+d) :=
      moments_add _ _ _ 15360 256
    _ = _ := by rw [prefix_4952_15360,chunk_4952_15360]; decide +kernel

private theorem prefix_4952_15872 : affineMoments 1048575 4952 19896 15872 = ![66344928,603545600372,0,632862673779215984,6868279120990981076474,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 15616 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15616+d) :=
      moments_add _ _ _ 15616 256
    _ = _ := by rw [prefix_4952_15616,chunk_4952_15616]; decide +kernel

private theorem prefix_4952_16128 : affineMoments 1048575 4952 19896 16128 = ![67612768,623830406388,0,654132811108588272,7208597942442638609658,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 15872 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (15872+d) :=
      moments_add _ _ _ 15872 256
    _ = _ := by rw [prefix_4952_15872,chunk_4952_15872]; decide +kernel

private theorem prefix_4952_16384 : affineMoments 1048575 4952 19896 16384 = ![68880608,644439779444,0,675743281321928560,7559894200228777419770,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 16128 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16128+d) :=
      moments_add _ _ _ 16128 256
    _ = _ := by rw [prefix_4952_16128,chunk_4952_16128]; decide +kernel

private theorem prefix_4952_16640 : affineMoments 1048575 4952 19896 16640 = ![70148448,665373719540,0,697694084419236848,7922342144785989122810,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 16384 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16384+d) :=
      moments_add _ _ _ 16384 256
    _ = _ := by rw [prefix_4952_16384,chunk_4952_16384]; decide +kernel

private theorem prefix_4952_16896 : affineMoments 1048575 4952 19896 16896 = ![71416288,686632226676,0,719985220400513136,8296116026550865334778,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 16640 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16640+d) :=
      moments_add _ _ _ 16640 256
    _ = _ := by rw [prefix_4952_16640,chunk_4952_16640]; decide +kernel

private theorem prefix_4952_17152 : affineMoments 1048575 4952 19896 17152 = ![72684128,708215300852,0,742616689265757424,8681390095959997671674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 16896 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (16896+d) :=
      moments_add _ _ _ 16896 256
    _ = _ := by rw [prefix_4952_16896,chunk_4952_16896]; decide +kernel

private theorem prefix_4952_17408 : affineMoments 1048575 4952 19896 17408 = ![73951968,730122942068,0,765588491014969712,9078338603449977749498,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 17152 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17152+d) :=
      moments_add _ _ _ 17152 256
    _ = _ := by rw [prefix_4952_17152,chunk_4952_17152]; decide +kernel

private theorem prefix_4952_17664 : affineMoments 1048575 4952 19896 17664 = ![75219808,752355150324,0,788900625648150000,9487135799457397184250,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 17408 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17408+d) :=
      moments_add _ _ _ 17408 256
    _ = _ := by rw [prefix_4952_17408,chunk_4952_17408]; decide +kernel

private theorem prefix_4952_17920 : affineMoments 1048575 4952 19896 17920 = ![76487648,774911925620,0,812553093165298288,9907955934418847591930,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 17664 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17664+d) :=
      moments_add _ _ _ 17664 256
    _ = _ := by rw [prefix_4952_17664,chunk_4952_17664]; decide +kernel

private theorem prefix_4952_18176 : affineMoments 1048575 4952 19896 18176 = ![77755488,797793267956,0,836545893566414576,10340973258770920588538,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 17920 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (17920+d) :=
      moments_add _ _ _ 17920 256
    _ = _ := by rw [prefix_4952_17920,chunk_4952_17920]; decide +kernel

private theorem prefix_4952_18432 : affineMoments 1048575 4952 19896 18432 = ![79023328,820999177332,0,860879026851498864,10786362022950207790074,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 18176 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18176+d) :=
      moments_add _ _ _ 18176 256
    _ = _ := by rw [prefix_4952_18176,chunk_4952_18176]; decide +kernel

private theorem prefix_4952_18688 : affineMoments 1048575 4952 19896 18688 = ![80291168,844529653748,0,885552493020551152,11244296477393300812538,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 18432 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18432+d) :=
      moments_add _ _ _ 18432 256
    _ = _ := by rw [prefix_4952_18432,chunk_4952_18432]; decide +kernel

private theorem prefix_4952_18944 : affineMoments 1048575 4952 19896 18944 = ![81559008,868384697204,0,910566292073571440,11714950872536791271930,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 18688 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18688+d) :=
      moments_add _ _ _ 18688 256
    _ = _ := by rw [prefix_4952_18688,chunk_4952_18688]; decide +kernel

private theorem prefix_4952_19200 : affineMoments 1048575 4952 19896 19200 = ![82826848,892564307700,0,935920424010559728,12198499458817270784250,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 18944 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (18944+d) :=
      moments_add _ _ _ 18944 256
    _ = _ := by rw [prefix_4952_18944,chunk_4952_18944]; decide +kernel

private theorem prefix_4952_19456 : affineMoments 1048575 4952 19896 19456 = ![84094688,917068485236,0,961614888831516016,12695116486671330965498,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 19200 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19200+d) :=
      moments_add _ _ _ 19200 256
    _ = _ := by rw [prefix_4952_19200,chunk_4952_19200]; decide +kernel

private theorem prefix_4952_19712 : affineMoments 1048575 4952 19896 19712 = ![85362528,941897229812,0,987649686536440304,13204976206535563431674,0,0,0] := by

  calc
    _ = affineMoments 1048575 4952 19896 19456 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19456+d) :=
      moments_add _ _ _ 19456 256
    _ = _ := by rw [prefix_4952_19456,chunk_4952_19456]; decide +kernel

private theorem prefix_4952_19968 : affineMoments 1048575 4952 19896 19968 = ![86627812,966999565416,12536736,1013971364953609332,13727186835790235047068,262172824832479674,250027757832,596858376] := by

  calc
    _ = affineMoments 1048575 4952 19896 19712 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19712+d) :=
      moments_add _ _ _ 19712 256
    _ = _ := by rw [prefix_4952_19712,chunk_4952_19712]; decide +kernel

private theorem prefix_4952_20224 : affineMoments 1048575 4952 19896 20224 = ![87844580,991449728616,253883808,1039609191697962356,14242369289804865305308,5354425933814972410,5106383987720,55111743752] := by

  calc
    _ = affineMoments 1048575 4952 19896 19968 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (19968+d) :=
      moments_add _ _ _ 19968 256
    _ = _ := by rw [prefix_4952_19968,chunk_4952_19968]; decide +kernel

private theorem prefix_4952_20480 : affineMoments 1048575 4952 19896 20480 = ![88995812,1014877628520,776871840,1064175098728142452,14742299102798468817180,16520952654955294266,15755625232136,298983103496] := by

  calc
    _ = affineMoments 1048575 4952 19896 20224 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20224+d) :=
      moments_add _ _ _ 20224 256
    _ = _ := by rw [prefix_4952_20224,chunk_4952_20224]; decide +kernel

private theorem prefix_4952_20736 : affineMoments 1048575 4952 19896 20736 = ![90081508,1037249710696,1547946400,1087633901722392436,15225702390966777874268,33187896449666669690,31650478705160,852537130760] := by

  calc
    _ = affineMoments 1048575 4952 19896 20480 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20480+d) :=
      moments_add _ _ _ 20480 256
    _ = _ := by rw [prefix_4952_20480,chunk_4952_20480]; decide +kernel

private theorem prefix_4952_20992 : affineMoments 1048575 4952 19896 20992 = ![91101668,1058532420712,2533553056,1109950416358955124,15691278248946415250844,54754379220252805818,52217901817096,1810330214920] := by

  calc
    _ = affineMoments 1048575 4952 19896 20736 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20736+d) :=
      moments_add _ _ _ 20736 256
    _ = _ := by rw [prefix_4952_20736,chunk_4952_20736]; decide +kernel

private theorem prefix_4952_21248 : affineMoments 1048575 4952 19896 21248 = ![92056292,1078692204136,3700137376,1131089458316073332,16137698749814894203868,80592501309907892474,76859082174472,3241148941576] := by

  calc
    _ = affineMoments 1048575 4952 19896 20992 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (20992+d) :=
      moments_add _ _ _ 20992 256
    _ = _ := by rw [prefix_4952_20992,chunk_4952_20992]; decide +kernel

private theorem prefix_4952_21504 : affineMoments 1048575 4952 19896 21504 = ![92945380,1097695506536,5014144928,1151015843271989876,16563608945090618472988,110047341502716602170,104949437580040,5188010092552] := by

  calc
    _ = affineMoments 1048575 4952 19896 21248 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (21248+d) :=
      moments_add _ _ _ 21248 256
    _ = _ := by rw [prefix_4952_21248,chunk_4952_21248]; decide +kernel

private theorem prefix_4952_21760 : affineMoments 1048575 4952 19896 21760 = ![93768932,1115508773480,6442021280,1169694386904947572,16967626864732882280540,142436957023654090106,135838616032776,7668160645896] := by

  calc
    _ = affineMoments 1048575 4952 19896 21504 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (21504+d) :=
      moments_add _ _ _ 21504 256
    _ = _ := by rw [prefix_4952_21504,chunk_4952_21504]; decide +kernel

private theorem prefix_4952_22016 : affineMoments 1048575 4952 19896 22016 = ![94526948,1132098450536,7950212000,1187089904893189236,17348343517141870331548,177052383538585994170,168850495727880,10673077775880] := by

  calc
    _ = affineMoments 1048575 4952 19896 21760 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (21760+d) :=
      moments_add _ _ _ 21760 256
    _ = _ := by rw [prefix_4952_21760,chunk_4952_21760]; decide +kernel

private theorem prefix_4952_22272 : affineMoments 1048575 4952 19896 22272 = ![95219428,1147430983272,9505162656,1203167212914957684,17704322889158657813724,213157635154268434938,203283185056776,14168468853000] := by

  calc
    _ = affineMoments 1048575 4952 19896 22016 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22016+d) :=
      moments_add _ _ _ 22016 256
    _ = _ := by rw [prefix_4952_22016,chunk_4952_22016]; decide +kernel

private theorem prefix_4952_22528 : affineMoments 1048575 4952 19896 22528 = ![95846372,1161472817256,11073318816,1217891126648495732,18034101946065210397468,249989704418348015674,238409022607112,18094271443976] := by

  calc
    _ = affineMoments 1048575 4952 19896 22272 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22272+d) :=
      moments_add _ _ _ 22272 256
    _ = _ := by rw [prefix_4952_22272,chunk_4952_22272]; decide +kernel

private theorem prefix_4952_22784 : affineMoments 1048575 4952 19896 22784 = ![96407780,1174190398056,12621126048,1231226461772046196,18336190631584384235868,286758562319361822330,273474577162760,22364653311752] := by

  calc
    _ = affineMoments 1048575 4952 19896 22528 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22528+d) :=
      moments_add _ _ _ 22528 256
    _ = _ := by rw [prefix_4952_22528,chunk_4952_22528]; decide +kernel

private theorem prefix_4952_23040 : affineMoments 1048575 4952 19896 23040 = ![96903652,1185550171240,14115029920,1243138033963851892,18609071867879925964700,322647158286737423546,307700647703816,26868012415496] := by

  calc
    _ = affineMoments 1048575 4952 19896 22784 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (22784+d) :=
      moments_add _ _ _ 22784 256
    _ = _ := by rw [prefix_4952_22784,chunk_4952_22784]; decide +kernel

private theorem prefix_4952_23296 : affineMoments 1048575 4952 19896 23296 = ![97333988,1195518582376,15521476000,1253590658902155636,18851201555556472702428,356811420190792870650,340282263406600,31466976910600] := by

  calc
    _ = affineMoments 1048575 4952 19896 23040 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23040+d) :=
      moments_add _ _ _ 23040 256
    _ = _ := by rw [prefix_4952_23040,chunk_4952_23040]; decide +kernel

private theorem prefix_4952_23552 : affineMoments 1048575 4952 19896 23552 = ![97698788,1204062077032,16806909856,1262549152265200244,19061008573659552050204,388380254342736697658,370388683643656,35998405148680] := by

  calc
    _ = affineMoments 1048575 4952 19896 23296 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23296+d) :=
      moments_add _ _ _ 23296 256
    _ = _ := by rw [prefix_4952_23296,chunk_4952_23296]; decide +kernel

private theorem prefix_4952_23808 : affineMoments 1048575 4952 19896 23808 = ![97998052,1211147100776,17937777056,1269978329731228532,19236894779675582091868,416455545494667921274,397163397983752,40273385677576] := by

  calc
    _ = affineMoments 1048575 4952 19896 23552 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23552+d) :=
      moments_add _ _ _ 23552 256
    _ = _ := by rw [prefix_4952_23552,chunk_4952_23552]; decide +kernel

private theorem prefix_4952_24064 : affineMoments 1048575 4952 19896 24064 = ![98231780,1216740099176,18880523168,1275843006978483316,19377235009531871393948,440112156839576040890,419724126191880,44077237241352] := by

  calc
    _ = affineMoments 1048575 4952 19896 23808 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (23808+d) :=
      moments_add _ _ _ 23808 256
    _ = _ := by rw [prefix_4952_23808,chunk_4952_23808]; decide +kernel

private theorem prefix_4952_24320 : affineMoments 1048575 4952 19896 24320 = ![98399972,1220807517800,19601593760,1280107999685207412,19480377077596619005660,458397930011341038586,437162818229256,47169508780296] := by

  calc
    _ = affineMoments 1048575 4952 19896 24064 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (24064+d) :=
      moments_add _ _ _ 24064 256
    _ = _ := by rw [prefix_4952_24064,chunk_4952_24064]; decide +kernel

private theorem prefix_4952_24576 : affineMoments 1048575 4952 19896 24576 = ![98502628,1223315802216,20067434400,1282738123529643636,19544641776678914458908,470333685084733379130,448545654253320,49283979430920] := by

  calc
    _ = affineMoments 1048575 4952 19896 24320 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (24320+d) :=
      moments_add _ _ _ 24320 256
    _ = _ := by rw [prefix_4952_24320,chunk_4952_24320]; decide +kernel

private theorem prefix_4952_24832 : affineMoments 1048575 4952 19896 24832 = ![98539748,1224231397992,20244490656,1283698194190034804,19568322878028737768284,474913220575414009978,452913044617736,50128658525960] := by

  calc
    _ = affineMoments 1048575 4952 19896 24576 + ∑ d∈Finset.range 256,affineMomentAt 1048575 4952 19896 (24576+d) :=
      moments_add _ _ _ 24576 256
    _ = _ := by rw [prefix_4952_24576,chunk_4952_24576]; decide +kernel

theorem cofactor_moments : affineMoments 1048575 4952 19896 24849 = ![98539893,1224234999384,20245207128,1283701970518933980,19568416671415255499872,474931880122153735870,452930839768568,50132198749880] := by

  calc
    _ = affineMoments 1048575 4952 19896 24832 + ∑ d∈Finset.range 17,affineMomentAt 1048575 4952 19896 (24832+d) :=
      moments_add _ _ _ 24832 17
    _ = _ := by rw [prefix_4952_24832,chunk_4952_24832]; decide +kernel

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
