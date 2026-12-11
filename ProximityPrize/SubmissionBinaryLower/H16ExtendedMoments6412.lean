import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412H16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
private theorem madd (w s a b : ℕ) : moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by unfold moments; rw [Finset.sum_range_add]
private theorem block_source_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem source_512 : moments 1048575 3410 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_source_0
private theorem block_source_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem source_1024 : moments 1048575 3410 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3410 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (512+d) := madd _ _ 512 512
    _ = _ := by rw [source_512,block_source_512]; rfl
private theorem block_source_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem source_1536 : moments 1048575 3410 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3410 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [source_1024,block_source_1024]; rfl
private theorem block_source_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem source_2048 : moments 1048575 3410 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3410 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [source_1536,block_source_1536]; rfl
private theorem block_source_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem source_2560 : moments 1048575 3410 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3410 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [source_2048,block_source_2048]; rfl
private theorem block_source_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem source_3072 : moments 1048575 3410 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3410 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [source_2560,block_source_2560]; rfl
private theorem block_source_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (3072+d))=(1689054, 5628514600, 5901916908251731, 19705583336643249316) := by decide +kernel
private theorem source_3584 : moments 1048575 3410 3584=(6409182, 15292189992, 16035000500580435, 43047141391572418980) := by
  calc
    _ = moments 1048575 3410 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [source_3072,block_source_3072]; rfl
private theorem block_source_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (3584+d))=(1746176, 6704442624, 7030107947667200, 27032097526014324480) := by decide +kernel
private theorem source_4096 : moments 1048575 3410 4096=(8155358, 21996632616, 23065108448247635, 70079238917586743460) := by
  calc
    _ = moments 1048575 3410 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [source_3584,block_source_3584]; rfl
private theorem block_source_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (4096+d))=(1746176, 7598484736, 7967578155257600, 34710914334830145280) := by decide +kernel
private theorem source_4608 : moments 1048575 3410 4608=(9901534, 29595117352, 31032686603505235, 104790153252416888740) := by
  calc
    _ = moments 1048575 3410 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [source_4096,block_source_4096]; rfl
private theorem block_source_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (4608+d))=(1746176, 8492526848, 8905048362848000, 43349700636218535680) := by decide +kernel
private theorem source_5120 : moments 1048575 3410 5120=(11647710, 38087644200, 39937734966353235, 148139853888635424420) := by
  calc
    _ = moments 1048575 3410 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [source_4608,block_source_4608]; rfl
private theorem block_source_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (5120+d))=(1746176, 9386568960, 9842518570438400, 52948456430179495680) := by decide +kernel
private theorem source_5632 : moments 1048575 3410 5632=(13393886, 47474213160, 49780253536791635, 201088310318814920100) := by
  calc
    _ = moments 1048575 3410 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [source_5120,block_source_5120]; rfl
private theorem block_source_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (5632+d))=(1746176, 10280611072, 10779988778028800, 63507181716713025280) := by decide +kernel
private theorem source_6144 : moments 1048575 3410 6144=(15140062, 57754824232, 60560242314820435, 264595492035527945380) := by
  calc
    _ = moments 1048575 3410 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [source_5632,block_source_5632]; rfl
private theorem block_source_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (6144+d))=(1746176, 11174653184, 11717458985619200, 75025876495819124480) := by decide +kernel
private theorem source_6656 : moments 1048575 3410 6656=(16886238, 68929477416, 72277701300439635, 339621368531347069860) := by
  calc
    _ = moments 1048575 3410 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [source_6144,block_source_6144]; rfl
private theorem block_source_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (6656+d))=(1746176, 12068695296, 12654929193209600, 87504540767497793280) := by decide +kernel
private theorem source_7168 : moments 1048575 3410 7168=(18632414, 80998172712, 84932630493649235, 427125909298844863140) := by
  calc
    _ = moments 1048575 3410 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [source_6656,block_source_6656]; rfl
private theorem block_source_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (7168+d))=(1746176, 12962737408, 13592399400800000, 100943174531749031680) := by decide +kernel
private theorem source_7680 : moments 1048575 3410 7680=(20378590, 93960910120, 98525029894449235, 528069083830593894820) := by
  calc
    _ = moments 1048575 3410 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [source_7168,block_source_7168]; rfl
private theorem block_source_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (7680+d))=(1746176, 13856779520, 14529869608390400, 115341777788572839680) := by decide +kernel
private theorem source_8192 : moments 1048575 3410 8192=(22124766, 107817689640, 113054899502839635, 643410861619166734500) := by
  calc
    _ = moments 1048575 3410 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [source_7680,block_source_7680]; rfl
private theorem block_source_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (8192+d))=(1746176, 14750821632, 15467339815980800, 130700350537969217280) := by decide +kernel
private theorem source_8704 : moments 1048575 3410 8704=(23870942, 122568511272, 128522239318820435, 774111212157135951780) := by
  calc
    _ = moments 1048575 3410 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [source_8192,block_source_8192]; rfl
private theorem block_source_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (8704+d))=(1746176, 15644863744, 16404810023571200, 147018892779938164480) := by decide +kernel
private theorem source_9216 : moments 1048575 3410 9216=(25617118, 138213375016, 144927049342391635, 921130104937074116260) := by
  calc
    _ = moments 1048575 3410 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [source_8704,block_source_8704]; rfl
private theorem block_source_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (9216+d))=(1746176, 16538905856, 17342280231161600, 164297404514479681280) := by decide +kernel
private theorem source_9728 : moments 1048575 3410 9728=(27363294, 154752280872, 162269329573553235, 1085427509451553797540) := by
  calc
    _ = moments 1048575 3410 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [source_9216,block_source_9216]; rfl
private theorem block_source_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (9728+d))=(1746176, 17432947968, 18279750438752000, 182535885741593767680) := by decide +kernel
private theorem source_10240 : moments 1048575 3410 10240=(29109470, 172185228840, 180549080012305235, 1267963395193147565220) := by
  calc
    _ = moments 1048575 3410 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [source_9728,block_source_9728]; rfl
private theorem block_source_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (10240+d))=(1746176, 18326990080, 19217220646342400, 201734336461280423680) := by decide +kernel
private theorem source_10752 : moments 1048575 3410 10752=(30855646, 190512218920, 199766300658647635, 1469697731654427988900) := by
  calc
    _ = moments 1048575 3410 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [source_10240,block_source_10240]; rfl
private theorem block_source_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (10752+d))=(1746176, 19221032192, 20154690853932800, 221892756673539649280) := by decide +kernel
private theorem source_11264 : moments 1048575 3410 11264=(32601822, 209733251112, 219920991512580435, 1691590488327967638180) := by
  calc
    _ = moments 1048575 3410 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [source_10752,block_source_10752]; rfl
private theorem block_source_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (11264+d))=(1746176, 20115074304, 21092161061523200, 243011146378371444480) := by decide +kernel
private theorem source_11776 : moments 1048575 3410 11776=(34347998, 229848325416, 241013152574103635, 1934601634706339082660) := by
  calc
    _ = moments 1048575 3410 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [source_11264,block_source_11264]; rfl
private theorem block_source_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (11776+d))=(1746176, 21009116416, 22029631269113600, 265089505575775809280) := by decide +kernel
private theorem source_12288 : moments 1048575 3410 12288=(36094174, 250857441832, 263042783843217235, 2199691140282114891940) := by
  calc
    _ = moments 1048575 3410 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [source_11776,block_source_11776]; rfl
private theorem block_source_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (12288+d))=(1746176, 21903158528, 22967101476704000, 288127834265752743680) := by decide +kernel
private theorem source_12800 : moments 1048575 3410 12800=(37840350, 272760600360, 286009885319921235, 2487818974547867635620) := by
  calc
    _ = moments 1048575 3410 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [source_12288,block_source_12288]; rfl
private theorem block_source_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (12800+d))=(1746176, 22797200640, 23904571684294400, 312126132448302247680) := by decide +kernel
private theorem source_13312 : moments 1048575 3410 13312=(39586526, 295557801000, 309914457004215635, 2799945106996169883300) := by
  calc
    _ = moments 1048575 3410 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [source_12800,block_source_12800]; rfl
private theorem block_source_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (13312+d))=(1746176, 23691242752, 24842041891884800, 337084400123424321280) := by decide +kernel
private theorem source_13824 : moments 1048575 3410 13824=(41332702, 319249043752, 334756498896100435, 3137029507119594204580) := by
  calc
    _ = moments 1048575 3410 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [source_13312,block_source_13312]; rfl
private theorem block_source_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (13824+d))=(1746176, 24585284864, 25779512099475200, 363002637291118964480) := by decide +kernel
private theorem source_14336 : moments 1048575 3410 14336=(43078878, 343834328616, 360536010995575635, 3500032144410713169060) := by
  calc
    _ = moments 1048575 3410 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [source_13824,block_source_13824]; rfl
private theorem block_source_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (14336+d))=(1746176, 25479326976, 26716982307065600, 389880843951386177280) := by decide +kernel
private theorem source_14848 : moments 1048575 3410 14848=(44825054, 369313655592, 387252993302641235, 3889912988362099346340) := by
  calc
    _ = moments 1048575 3410 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [source_14336,block_source_14336]; rfl
private theorem block_source_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (14848+d))=(1746176, 26373369088, 27654452514656000, 417719020104225959680) := by decide +kernel
private theorem source_15360 : moments 1048575 3410 15360=(46571230, 395687024680, 414907445817297235, 4307632008466325306020) := by
  calc
    _ = moments 1048575 3410 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [source_14848,block_source_14848]; rfl
private theorem block_source_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (15360+d))=(1746176, 27267411200, 28591922722246400, 446517165749638311680) := by decide +kernel
private theorem source_15872 : moments 1048575 3410 15872=(48317406, 422954435880, 443499368539543635, 4754149174215963617700) := by
  calc
    _ = moments 1048575 3410 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [source_15360,block_source_15360]; rfl
private theorem block_source_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (15872+d))=(1746176, 28161453312, 29529392929836800, 476275280887623233280) := by decide +kernel
private theorem source_16384 : moments 1048575 3410 16384=(50063582, 451115889192, 473028761469380435, 5230424455103586850980) := by
  calc
    _ = moments 1048575 3410 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [source_15872,block_source_15872]; rfl
private theorem block_source_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (16384+d))=(1746176, 29055495424, 30466863137427200, 506993365518180724480) := by decide +kernel
private theorem source_16896 : moments 1048575 3410 16896=(51809758, 480171384616, 503495624606807635, 5737417820621767575460) := by
  calc
    _ = moments 1048575 3410 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [source_16384,block_source_16384]; rfl
private theorem block_source_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (16896+d))=(1746176, 29949537536, 31404333345017600, 538671419641310785280) := by decide +kernel
private theorem source_17408 : moments 1048575 3410 17408=(53555934, 510120922152, 534899957951825235, 6276089240263078360740) := by
  calc
    _ = moments 1048575 3410 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [source_16896,block_source_16896]; rfl
private theorem block_source_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (17408+d))=(1746176, 30843579648, 32341803552608000, 571309443257013415680) := by decide +kernel
private theorem source_17920 : moments 1048575 3410 17920=(55302110, 540964501800, 567241761504433235, 6847398683520091776420) := by
  calc
    _ = moments 1048575 3410 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [source_17408,block_source_17408]; rfl
private theorem block_source_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (17920+d))=(1746176, 31737621760, 33279273760198400, 604907436365288615680) := by decide +kernel
private theorem source_18432 : moments 1048575 3410 18432=(57048286, 572702123560, 600521035264631635, 7452306119885380392100) := by
  calc
    _ = moments 1048575 3410 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [source_17920,block_source_17920]; rfl
private theorem block_source_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (18432+d))=(1746176, 32631663872, 34216743967788800, 639465398966136385280) := by decide +kernel
private theorem source_18944 : moments 1048575 3410 18944=(58794462, 605333787432, 634737779232420435, 8091771518851516777380) := by
  calc
    _ = moments 1048575 3410 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [source_18432,block_source_18432]; rfl
private theorem block_source_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (18944+d))=(1746176, 33525705984, 35154214175379200, 674983331059556724480) := by decide +kernel
private theorem source_19456 : moments 1048575 3410 19456=(60540638, 638859493416, 669891993407799635, 8766754849911073501860) := by
  calc
    _ = moments 1048575 3410 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [source_18944,block_source_18944]; rfl
private theorem block_source_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (19456+d))=(1746176, 34419748096, 36091684382969600, 711461232645549633280) := by decide +kernel
private theorem source_19968 : moments 1048575 3410 19968=(62286814, 673279241512, 705983677790769235, 9478216082556623135140) := by
  calc
    _ = moments 1048575 3410 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [source_19456,block_source_19456]; rfl
private theorem block_source_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (19968+d))=(1746176, 35313790208, 37029154590560000, 748899103724115111680) := by decide +kernel
private theorem source_20480 : moments 1048575 3410 20480=(64032990, 708593031720, 743012832381329235, 10227115186280738246820) := by
  calc
    _ = moments 1048575 3410 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [source_19968,block_source_19968]; rfl
private theorem block_source_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (20480+d))=(1746176, 36207832320, 37966624798150400, 787296944295253159680) := by decide +kernel
private theorem source_20992 : moments 1048575 3410 20992=(65779166, 744800864040, 780979457179479635, 11014412130575991406500) := by
  calc
    _ = moments 1048575 3410 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [source_20480,block_source_20480]; rfl
private theorem block_source_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (20992+d))=(1746176, 37101874432, 38904095005740800, 826654754358963777280) := by decide +kernel
private theorem source_21504 : moments 1048575 3410 21504=(67525342, 781902738472, 819883552185220435, 11841066884934955183780) := by
  calc
    _ = moments 1048575 3410 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [source_20992,block_source_20992]; rfl
private theorem block_source_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (21504+d))=(1746176, 37995916544, 39841565213331200, 866972533915246964480) := by decide +kernel
private theorem source_22016 : moments 1048575 3410 22016=(69271518, 819898655016, 859725117398551635, 12708039418850202148260) := by
  calc
    _ = moments 1048575 3410 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [source_21504,block_source_21504]; rfl
private theorem block_source_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (22016+d))=(1746176, 38889958656, 40779035420921600, 908250282964102721280) := by decide +kernel
private theorem source_22528 : moments 1048575 3410 22528=(71017694, 858788613672, 900504152819473235, 13616289701814304869540) := by
  calc
    _ = moments 1048575 3410 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [source_22016,block_source_22016]; rfl
private theorem block_source_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (22528+d))=(1746176, 39784000768, 41716505628512000, 950488001505531047680) := by decide +kernel
private theorem source_23040 : moments 1048575 3410 23040=(72763870, 898572614440, 942220658447985235, 14566777703319835917220) := by
  calc
    _ = moments 1048575 3410 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [source_22528,block_source_22528]; rfl
private theorem block_source_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (23040+d))=(1746176, 40678042880, 42653975836102400, 993685689539531943680) := by decide +kernel
private theorem source_23552 : moments 1048575 3410 23552=(74510046, 939250657320, 984874634284087635, 15560463392859367860900) := by
  calc
    _ = moments 1048575 3410 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [source_23040,block_source_23040]; rfl
private theorem block_source_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (23552+d))=(1746176, 41572084992, 43591446043692800, 1037843347066105409280) := by decide +kernel
private theorem source_24064 : moments 1048575 3410 24064=(76256222, 980822742312, 1028466080327780435, 16598306739925473270180) := by
  calc
    _ = moments 1048575 3410 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [source_23552,block_source_23552]; rfl
private theorem block_source_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (24064+d))=(1746176, 42466127104, 44528916251283200, 1082960974085251444480) := by decide +kernel
private theorem source_24576 : moments 1048575 3410 24576=(78002398, 1023288869416, 1072994996579063635, 17681267714010724714660) := by
  calc
    _ = moments 1048575 3410 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [source_24064,block_source_24064]; rfl
private theorem block_source_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (24576+d))=(1746176, 43360169216, 45466386458873600, 1129038570596970049280) := by decide +kernel
private theorem source_25088 : moments 1048575 3410 25088=(79748574, 1066649038632, 1118461383037937235, 18810306284607694763940) := by
  calc
    _ = moments 1048575 3410 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [source_24576,block_source_24576]; rfl
private theorem block_source_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (25088+d))=(1746176, 44254211328, 46403856666464000, 1176076136601261223680) := by decide +kernel
private theorem source_25600 : moments 1048575 3410 25600=(81494750, 1110903249960, 1164865239704401235, 19986382421208955987620) := by
  calc
    _ = moments 1048575 3410 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [source_25088,block_source_25088]; rfl
private theorem block_source_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (25600+d))=(1746176, 45148253440, 47341326874054400, 1224073672098124967680) := by decide +kernel
private theorem source_26112 : moments 1048575 3410 26112=(83240926, 1156051503400, 1212206566578455635, 21210456093307080955300) := by
  calc
    _ = moments 1048575 3410 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [source_25600,block_source_25600]; rfl
private theorem block_source_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (26112+d))=(1746176, 46042295552, 48278797081644800, 1273031177087561281280) := by decide +kernel
private theorem source_26624 : moments 1048575 3410 26624=(84987102, 1202093798952, 1260485363660100435, 22483487270394642236580) := by
  calc
    _ = moments 1048575 3410 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [source_26112,block_source_26112]; rfl
private theorem block_source_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (26624+d))=(1746176, 46936337664, 49216267289235200, 1322948651569570164480) := by decide +kernel
private theorem source_27136 : moments 1048575 3410 27136=(86733278, 1249030136616, 1309701630949335635, 23806435921964212401060) := by
  calc
    _ = moments 1048575 3410 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [source_26624,block_source_26624]; rfl
private theorem block_source_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (27136+d))=(1746176, 47830379776, 50153737496825600, 1373826095544151617280) := by decide +kernel
private theorem source_27648 : moments 1048575 3410 27648=(88479454, 1296860516392, 1359855368446161235, 25180262017508364018340) := by
  calc
    _ = moments 1048575 3410 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [source_27136,block_source_27136]; rfl
private theorem block_source_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (27648+d))=(1746176, 48724421888, 51091207704416000, 1425663509011305639680) := by decide +kernel
private theorem source_28160 : moments 1048575 3410 28160=(90225630, 1345584938280, 1410946576150577235, 26605925526519669658020) := by
  calc
    _ = moments 1048575 3410 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [source_27648,block_source_27648]; rfl
private theorem block_source_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (28160+d))=(1746176, 49618464000, 52028677912006400, 1478460891971032231680) := by decide +kernel
private theorem source_28672 : moments 1048575 3410 28672=(91971806, 1395203402280, 1462975254062583635, 28084386418490701889700) := by
  calc
    _ = moments 1048575 3410 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [source_28160,block_source_28160]; rfl
private theorem block_source_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (28672+d))=(1746176, 50512506112, 52966148119596800, 1532218244423331393280) := by decide +kernel
private theorem source_29184 : moments 1048575 3410 29184=(93717982, 1445715908392, 1515941402182180435, 29616604662914033282980) := by
  calc
    _ = moments 1048575 3410 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [source_28672,block_source_28672]; rfl
private theorem block_source_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (29184+d))=(1746176, 51406548224, 53903618327187200, 1586935566368203124480) := by decide +kernel
private theorem source_29696 : moments 1048575 3410 29696=(95464158, 1497122456616, 1569845020509367635, 31203540229282236407460) := by
  calc
    _ = moments 1048575 3410 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [source_29184,block_source_29184]; rfl
private theorem block_source_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (29696+d))=(1746176, 52300590336, 54841088534777600, 1642612857805647425280) := by decide +kernel
private theorem source_30208 : moments 1048575 3410 30208=(97210334, 1549423046952, 1624686109044145235, 32846153087087883832740) := by
  calc
    _ = moments 1048575 3410 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [source_29696,block_source_29696]; rfl
private theorem block_source_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (30208+d))=(1746176, 53194632448, 55778558742368000, 1699250118735664295680) := by decide +kernel
private theorem source_30720 : moments 1048575 3410 30720=(98956510, 1602617679400, 1680464667786513235, 34545403205823548128420) := by
  calc
    _ = moments 1048575 3410 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [source_30208,block_source_30208]; rfl
private theorem block_source_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (30720+d))=(1746176, 54088674560, 56716028949958400, 1756847349158253735680) := by decide +kernel
private theorem source_31232 : moments 1048575 3410 31232=(100702686, 1656706353960, 1737180696736471635, 36302250554981801864100) := by
  calc
    _ = moments 1048575 3410 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [source_30720,block_source_30720]; rfl
private theorem block_source_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (31232+d))=(1746176, 54982716672, 57653499157548800, 1815404549073415745280) := by decide +kernel
private theorem source_31744 : moments 1048575 3410 31744=(102448862, 1711689070632, 1794834195894020435, 38117655104055217609380) := by
  calc
    _ = moments 1048575 3410 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [source_31232,block_source_31232]; rfl
private theorem block_source_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (31744+d))=(1746176, 55876758784, 58590969365139200, 1874921718481150324480) := by decide +kernel
private theorem source_32256 : moments 1048575 3410 32256=(104195038, 1767565829416, 1853425165259159635, 39992576822536367933860) := by
  calc
    _ = moments 1048575 3410 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [source_31744,block_source_31744]; rfl
private theorem block_source_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (32256+d))=(1746176, 56770800896, 59528439572729600, 1935398857381457473280) := by decide +kernel
private theorem source_32768 : moments 1048575 3410 32768=(105941214, 1824336630312, 1912953604831889235, 41927975679917825407140) := by
  calc
    _ = moments 1048575 3410 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [source_32256,block_source_32256]; rfl
private theorem block_source_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (32768+d))=(1746176, 57664843008, 60465909780320000, 1996835965774337191680) := by decide +kernel
private theorem source_33280 : moments 1048575 3410 33280=(107687390, 1882001473320, 1973419514612209235, 43924811645692162598820) := by
  calc
    _ = moments 1048575 3410 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [source_32768,block_source_32768]; rfl
private theorem block_source_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (33280+d))=(1746176, 58558885120, 61403379987910400, 2059233043659789479680) := by decide +kernel
private theorem source_33792 : moments 1048575 3410 33792=(109433566, 1940560358440, 2034822894600119635, 45984044689351952078500) := by
  calc
    _ = moments 1048575 3410 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [source_33280,block_source_33280]; rfl
private theorem block_source_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (33792+d))=(1746176, 59452927232, 62340850195500800, 2122590091037814337280) := by decide +kernel
private theorem source_34304 : moments 1048575 3410 34304=(111179742, 2000013285672, 2097163744795620435, 48106634780389766415780) := by
  calc
    _ = moments 1048575 3410 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [source_33792,block_source_33792]; rfl
private theorem block_source_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (34304+d))=(1746176, 60346969344, 63278320403091200, 2186907107908411764480) := by decide +kernel
private theorem source_34816 : moments 1048575 3410 34816=(112925918, 2060360255016, 2160442065198711635, 50293541888298178180260) := by
  calc
    _ = moments 1048575 3410 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [source_34304,block_source_34304]; rfl
private theorem block_source_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (34816+d))=(1746176, 61241011456, 64215790610681600, 2252184094271581761280) := by decide +kernel
private theorem source_35328 : moments 1048575 3410 35328=(114672094, 2121601266472, 2224657855809393235, 52545725982569759941540) := by
  calc
    _ = moments 1048575 3410 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [source_34816,block_source_34816]; rfl
private theorem block_source_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (35328+d))=(1746176, 62135053568, 65153260818272000, 2318421050127324327680) := by decide +kernel
private theorem source_35840 : moments 1048575 3410 35840=(116418270, 2183736320040, 2289811116627665235, 54864147032697084269220) := by
  calc
    _ = moments 1048575 3410 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [source_35328,block_source_35328]; rfl
private theorem block_source_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (35840+d))=(1746176, 63029095680, 66090731025862400, 2385617975475639463680) := by decide +kernel
private theorem source_36352 : moments 1048575 3410 36352=(118164446, 2246765415720, 2355901847653527635, 57249765008172723732900) := by
  calc
    _ = moments 1048575 3410 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [source_35840,block_source_35840]; rfl
private theorem block_source_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (36352+d))=(1746176, 63923137792, 67028201233452800, 2453774870316527169280) := by decide +kernel
private theorem source_36864 : moments 1048575 3410 36864=(119910622, 2310688553512, 2422930048886980435, 59703539878489250902180) := by
  calc
    _ = moments 1048575 3410 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [source_36352,block_source_36352]; rfl
private theorem block_source_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (36864+d))=(1746176, 64817179904, 67965671441043200, 2522891734649987444480) := by decide +kernel
private theorem source_37376 : moments 1048575 3410 37376=(121656798, 2375505733416, 2490895720328023635, 62226431613139238346660) := by
  calc
    _ = moments 1048575 3410 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [source_36864,block_source_36864]; rfl
private theorem block_source_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (37376+d))=(1746176, 65711222016, 68903141648633600, 2592968568476020289280) := by decide +kernel
private theorem source_37888 : moments 1048575 3410 37888=(123402974, 2441216955432, 2559798861976657235, 64819400181615258635940) := by
  calc
    _ = moments 1048575 3410 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [source_37376,block_source_37376]; rfl
private theorem block_source_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (37888+d))=(1746176, 66605264128, 69840611856224000, 2664005371794625703680) := by decide +kernel
private theorem source_38400 : moments 1048575 3410 38400=(125149150, 2507822219560, 2629639473832881235, 67483405553409884339620) := by
  calc
    _ = moments 1048575 3410 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [source_37888,block_source_37888]; rfl
private theorem block_source_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (38400+d))=(1746176, 67499306240, 70778082063814400, 2736002144605803687680) := by decide +kernel
private theorem source_38912 : moments 1048575 3410 38912=(126895326, 2575321525800, 2700417555896695635, 70219407698015688027300) := by
  calc
    _ = moments 1048575 3410 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [source_38400,block_source_38400]; rfl
private theorem block_source_38912 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (38912+d))=(1746176, 68393348352, 71715552271404800, 2808958886909554241280) := by decide +kernel
private theorem source_39424 : moments 1048575 3410 39424=(128641502, 2643714874152, 2772133108168100435, 73028366584925242268580) := by
  calc
    _ = moments 1048575 3410 38912 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (38912+d) := madd _ _ 38912 512
    _ = _ := by rw [source_38912,block_source_38912]; rfl
private theorem block_source_39424 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (39424+d))=(1746176, 69287390464, 72653022478995200, 2882875598705877364480) := by decide +kernel
private theorem source_39936 : moments 1048575 3410 39936=(130387678, 2713002264616, 2844786130647095635, 75911242183631119633060) := by
  calc
    _ = moments 1048575 3410 39424 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (39424+d) := madd _ _ 39424 512
    _ = _ := by rw [source_39424,block_source_39424]; rfl
private theorem block_source_39936 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (39936+d))=(1746176, 70181432576, 73590492686585600, 2957752279994773057280) := by decide +kernel
private theorem source_40448 : moments 1048575 3410 40448=(132133854, 2783183697192, 2918376623333681235, 78868994463625892690340) := by
  calc
    _ = moments 1048575 3410 39936 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (39936+d) := madd _ _ 39936 512
    _ = _ := by rw [source_39936,block_source_39936]; rfl
private theorem block_source_40448 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (40448+d))=(1746176, 71075474688, 74527962894176000, 3033588930776241319680) := by decide +kernel
private theorem source_40960 : moments 1048575 3410 40960=(133880030, 2854259171880, 2992904586227857235, 81902583394402134010020) := by
  calc
    _ = moments 1048575 3410 40448 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (40448+d) := madd _ _ 40448 512
    _ = _ := by rw [source_40448,block_source_40448]; rfl
private theorem block_source_40960 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (40960+d))=(1746176, 71969516800, 75465433101766400, 3110385551050282151680) := by decide +kernel
private theorem source_41472 : moments 1048575 3410 41472=(135626206, 2926228688680, 3068370019329623635, 85012968945452416161700) := by
  calc
    _ = moments 1048575 3410 40960 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (40960+d) := madd _ _ 40960 512
    _ = _ := by rw [source_40960,block_source_40960]; rfl
private theorem block_source_41472 : (∑ d∈Finset.range 512, momentsAt 1048575 3410 (41472+d))=(1746176, 72863558912, 76402903309356800, 3188142140816895553280) := by decide +kernel
private theorem source_41984 : moments 1048575 3410 41984=(137372382, 2999092247592, 3144772922638980435, 88201111086269311714980) := by
  calc
    _ = moments 1048575 3410 41472 + ∑ d∈Finset.range 512, momentsAt 1048575 3410 (41472+d) := madd _ _ 41472 512
    _ = _ := by rw [source_41472,block_source_41472]; rfl
private theorem block_source_41984 : (∑ d∈Finset.range 357, momentsAt 1048575 3410 (41984+d))=(1217549, 51334300938, 53827862530445795, 2269503899334041011290) := by decide +kernel
theorem source_moments : moments 1048575 3410 42341=(138589931, 3050426548530, 3198600785169426230, 90470614985603352726270) := by
  calc
    _ = moments 1048575 3410 41984 + ∑ d∈Finset.range 357, momentsAt 1048575 3410 (41984+d) := madd _ _ 41984 357
    _ = _ := by rw [source_41984,block_source_41984]; rfl
private theorem block_cofactor_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem cofactor_512 : moments 1048575 3409 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_cofactor_0
private theorem block_cofactor_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem cofactor_1024 : moments 1048575 3409 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3409 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (512+d) := madd _ _ 512 512
    _ = _ := by rw [cofactor_512,block_cofactor_512]; rfl
private theorem block_cofactor_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem cofactor_1536 : moments 1048575 3409 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3409 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [cofactor_1024,block_cofactor_1024]; rfl
private theorem block_cofactor_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem cofactor_2048 : moments 1048575 3409 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3409 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [cofactor_1536,block_cofactor_1536]; rfl
private theorem block_cofactor_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem cofactor_2560 : moments 1048575 3409 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3409 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [cofactor_2048,block_cofactor_2048]; rfl
private theorem block_cofactor_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem cofactor_3072 : moments 1048575 3409 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3409 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [cofactor_2560,block_cofactor_2560]; rfl
private theorem block_cofactor_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (3072+d))=(1688880, 5627906296, 5901279056478184, 19703352946577224204) := by decide +kernel
private theorem cofactor_3584 : moments 1048575 3409 3584=(6409008, 15291581688, 16034362648806888, 43044911001506393868) := by
  calc
    _ = moments 1048575 3409 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [cofactor_3072,block_cofactor_3072]; rfl
private theorem block_cofactor_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (3584+d))=(1745664, 6702477056, 7028046903947264, 27024173451239602176) := by decide +kernel
private theorem cofactor_4096 : moments 1048575 3409 4096=(8154672, 21994058744, 23062409552754152, 70069084452745996044) := by
  calc
    _ = moments 1048575 3409 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [cofactor_3584,block_cofactor_3584]; rfl
private theorem block_cofactor_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (4096+d))=(1745664, 7596257024, 7965242233892864, 34700739013038290944) := by decide +kernel
private theorem cofactor_4608 : moments 1048575 3409 4608=(9900336, 29590315768, 31027651786647016, 104769823465784286988) := by
  calc
    _ = moments 1048575 3409 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [cofactor_4096,block_cofactor_4096]; rfl
private theorem block_cofactor_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (4608+d))=(1745664, 8490036992, 8902437563838464, 43336992592701274112) := by decide +kernel
private theorem cofactor_5120 : moments 1048575 3409 5120=(11646000, 38080352760, 39930089350485480, 148106816058485561100) := by
  calc
    _ = moments 1048575 3409 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [cofactor_4608,block_cofactor_4608]; rfl
private theorem block_cofactor_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (5120+d))=(1745664, 9383816960, 9839632893784064, 52932934190228551680) := by decide +kernel
private theorem cofactor_5632 : moments 1048575 3409 5632=(13391664, 47464169720, 49769722244269544, 201039750248714112780) := by
  calc
    _ = moments 1048575 3409 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [cofactor_5120,block_cofactor_5120]; rfl
private theorem block_cofactor_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (5632+d))=(1745664, 10277596928, 10776828223729664, 63488563805620123648) := by decide +kernel
private theorem cofactor_6144 : moments 1048575 3409 6144=(15137328, 57741766648, 60546550467999208, 264528314054334236428) := by
  calc
    _ = moments 1048575 3409 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [cofactor_5632,block_cofactor_5632]; rfl
private theorem block_cofactor_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (6144+d))=(1745664, 11171376896, 11714023553675264, 75003881438875990016) := by decide +kernel
private theorem cofactor_6656 : moments 1048575 3409 6656=(16882992, 68913143544, 72260574021674472, 339532195493210226444) := by
  calc
    _ = moments 1048575 3409 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [cofactor_6144,block_cofactor_6144]; rfl
private theorem block_cofactor_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (6656+d))=(1745664, 12065156864, 12651218883620864, 87478887089996150784) := by decide +kernel
private theorem cofactor_7168 : moments 1048575 3409 7168=(18628656, 80978300408, 84911792905295336, 427011082583206377228) := by
  calc
    _ = moments 1048575 3409 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [cofactor_6656,block_cofactor_6656]; rfl
private theorem block_cofactor_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (7168+d))=(1745664, 12958936832, 13588414213566464, 100913580758980605952) := by decide +kernel
private theorem cofactor_7680 : moments 1048575 3409 7680=(20374320, 93937237240, 98500207118861800, 527924663342186983180) := by
  calc
    _ = moments 1048575 3409 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [cofactor_7168,block_cofactor_7168]; rfl
private theorem block_cofactor_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (7680+d))=(1745664, 13852716800, 14525609543512064, 115307962445829355520) := by decide +kernel
private theorem cofactor_8192 : moments 1048575 3409 8192=(22119984, 107789954040, 113025816662373864, 643232625788016338700) := by
  calc
    _ = moments 1048575 3409 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [cofactor_7680,block_cofactor_7680]; rfl
private theorem block_cofactor_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (8192+d))=(1745664, 14746496768, 15462804873457664, 130662032150542399488) := by decide +kernel
private theorem cofactor_8704 : moments 1048575 3409 8704=(23865648, 122536450808, 128488621535831528, 773894657938558738188) := by
  calc
    _ = moments 1048575 3409 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [cofactor_8192,block_cofactor_8192]; rfl
private theorem block_cofactor_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (8704+d))=(1745664, 15640276736, 16400000203403264, 146975789873119737856) := by decide +kernel
private theorem cofactor_9216 : moments 1048575 3409 9216=(25611312, 138176727544, 144888621739234792, 920870447811678476044) := by
  calc
    _ = moments 1048575 3409 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [cofactor_8704,block_cofactor_8704]; rfl
private theorem block_cofactor_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (9216+d))=(1745664, 16534056704, 17337195533348864, 164249235613561370624) := by decide +kernel
private theorem cofactor_9728 : moments 1048575 3409 9728=(27356976, 154710784248, 162225817272583656, 1085119683425239846668) := by
  calc
    _ = moments 1048575 3409 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [cofactor_9216,block_cofactor_9216]; rfl
private theorem block_cofactor_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (9728+d))=(1745664, 17427836672, 18274390863294464, 182482369371867297792) := by decide +kernel
private theorem cofactor_10240 : moments 1048575 3409 10240=(29102640, 172138620920, 180500208135878120, 1267602052797107144460) := by
  calc
    _ = moments 1048575 3409 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [cofactor_9728,block_cofactor_9728]; rfl
private theorem block_cofactor_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (10240+d))=(1745664, 18321616640, 19211586193240064, 201675191148037519360) := by decide +kernel
private theorem cofactor_10752 : moments 1048575 3409 10752=(30848304, 190460237560, 199711794329118184, 1469277243945144663820) := by
  calc
    _ = moments 1048575 3409 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [cofactor_10240,block_cofactor_10240]; rfl
private theorem block_cofactor_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (10752+d))=(1745664, 19215396608, 20148781523185664, 221827700942072035328) := by decide +kernel
private theorem cofactor_11264 : moments 1048575 3409 11264=(32593968, 209675634168, 219860575852303848, 1691104944887216699148) := by
  calc
    _ = moments 1048575 3409 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [cofactor_10752,block_cofactor_10752]; rfl
private theorem block_cofactor_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (11264+d))=(1745664, 20109176576, 21085976853131264, 242939898753970845696) := by decide +kernel
private theorem cofactor_11776 : moments 1048575 3409 11776=(34339632, 229784810744, 240946552705435112, 1934044843641187544844) := by
  calc
    _ = moments 1048575 3409 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [cofactor_11264,block_cofactor_11264]; rfl
private theorem block_cofactor_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (11776+d))=(1745664, 21002956544, 22023172183076864, 265011784583733950464) := by decide +kernel
private theorem cofactor_12288 : moments 1048575 3409 12288=(36085296, 250787767288, 262969724888511976, 2199056628224921495308) := by
  calc
    _ = moments 1048575 3409 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [cofactor_11776,block_cofactor_11776]; rfl
private theorem block_cofactor_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (12288+d))=(1745664, 21896736512, 22960367513022464, 288043358431361349632) := by decide +kernel
private theorem cofactor_12800 : moments 1048575 3409 12800=(37830960, 272684503800, 285930092401534440, 2487099986656282844940) := by
  calc
    _ = moments 1048575 3409 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [cofactor_12288,block_cofactor_12288]; rfl
private theorem block_cofactor_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (12800+d))=(1745664, 22790516480, 23897562842968064, 312034620296853043200) := by decide +kernel
private theorem cofactor_13312 : moments 1048575 3409 13312=(39576624, 295475020280, 309827655244502504, 2799134606953135888140) := by
  calc
    _ = moments 1048575 3409 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [cofactor_12800,block_cofactor_12800]; rfl
private theorem block_cofactor_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (13312+d))=(1745664, 23684296448, 24834758172913664, 336985570180209031168) := by decide +kernel
private theorem cofactor_13824 : moments 1048575 3409 13824=(41322288, 319159316728, 334662413417416168, 3136120177133344919308) := by
  calc
    _ = moments 1048575 3409 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [cofactor_13312,block_cofactor_13312]; rfl
private theorem block_cofactor_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (13824+d))=(1745664, 24578076416, 25771953502859264, 362896208081429313536) := by decide +kernel
private theorem cofactor_14336 : moments 1048575 3409 14336=(43067952, 343737393144, 360434366920275432, 3499016385214774232844) := by
  calc
    _ = moments 1048575 3409 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [cofactor_13824,block_cofactor_13824]; rfl
private theorem block_cofactor_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (14336+d))=(1745664, 25471856384, 26709148832804864, 389766534000513890304) := by decide +kernel
private theorem cofactor_14848 : moments 1048575 3409 14848=(44813616, 369209249528, 387143515753080296, 3888782919215288123148) := by
  calc
    _ = moments 1048575 3409 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [cofactor_14336,block_cofactor_14336]; rfl
private theorem block_cofactor_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (14848+d))=(1745664, 26365636352, 27646344162750464, 417596547937462761472) := by decide +kernel
private theorem cofactor_15360 : moments 1048575 3409 15360=(46559280, 395574885880, 414789859915830760, 4306379467152750884620) := by
  calc
    _ = moments 1048575 3409 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [cofactor_14848,block_cofactor_14848]; rfl
private theorem block_cofactor_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (15360+d))=(1745664, 27259416320, 28583539492696064, 446386249892275927040) := by decide +kernel
private theorem cofactor_15872 : moments 1048575 3409 15872=(48304944, 422834302200, 443373399408526824, 4752765717045026811660) := by
  calc
    _ = moments 1048575 3409 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [cofactor_15360,block_cofactor_15360]; rfl
private theorem block_cofactor_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (15872+d))=(1745664, 28153196288, 29520734822641664, 476135639864953387008) := by decide +kernel
private theorem cofactor_16384 : moments 1048575 3409 16384=(50050608, 450987498488, 472894134231168488, 5228901356909980198668) := by
  calc
    _ = moments 1048575 3409 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [cofactor_15872,block_cofactor_15872]; rfl
private theorem block_cofactor_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (16384+d))=(1745664, 29046976256, 30457930152587264, 506844717855495141376) := by decide +kernel
private theorem cofactor_16896 : moments 1048575 3409 16896=(51796272, 480034474744, 503352064383755752, 5735746074765475340044) := by
  calc
    _ = moments 1048575 3409 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [cofactor_16384,block_cofactor_16384]; rfl
private theorem block_cofactor_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (16896+d))=(1745664, 29940756224, 31395125482532864, 538513483863901190144) := by decide +kernel
private theorem cofactor_17408 : moments 1048575 3409 17408=(53541936, 509975230968, 534747189866288616, 6274259558629376530188) := by
  calc
    _ = moments 1048575 3409 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [cofactor_16896,block_cofactor_16896]; rfl
private theorem block_cofactor_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (17408+d))=(1745664, 30834536192, 32332320812478464, 571141937890171533312) := by decide +kernel
private theorem cofactor_17920 : moments 1048575 3409 17920=(55287600, 540809767160, 567079510678767080, 6845401496519548063500) := by
  calc
    _ = moments 1048575 3409 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [cofactor_17408,block_cofactor_17408]; rfl
private theorem block_cofactor_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (17920+d))=(1745664, 31728316160, 33269516142424064, 604730079934306170880) := by decide +kernel
private theorem cofactor_18432 : moments 1048575 3409 18432=(57033264, 572538083320, 600349026821191144, 7450131576453854234380) := by
  calc
    _ = moments 1048575 3409 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [cofactor_17920,block_cofactor_17920]; rfl
private theorem block_cofactor_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (18432+d))=(1745664, 32622096128, 34206711472369664, 639277909996305102848) := by decide +kernel
private theorem cofactor_18944 : moments 1048575 3409 18944=(58778928, 605160179448, 634555738293560808, 8089409486450159337228) := by
  calc
    _ = moments 1048575 3409 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [cofactor_18432,block_cofactor_18432]; rfl
private theorem block_cofactor_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (18944+d))=(1745664, 33515876096, 35143906802315264, 674785428076168329216) := by decide +kernel
private theorem cofactor_19456 : moments 1048575 3409 19456=(60524592, 638676055544, 669699645095876072, 8764194914526327666444) := by
  calc
    _ = moments 1048575 3409 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [cofactor_18944,block_cofactor_18944]; rfl
private theorem block_cofactor_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (19456+d))=(1745664, 34409656064, 36081102132260864, 711252634173895849984) := by decide +kernel
private theorem cofactor_19968 : moments 1048575 3409 19968=(62270256, 673085711608, 705780747228136936, 9475447548700223516428) := by
  calc
    _ = moments 1048575 3409 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [cofactor_19456,block_cofactor_19456]; rfl
private theorem block_cofactor_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (19968+d))=(1745664, 35303436032, 37018297462206464, 748679528289487665152) := by decide +kernel
private theorem cofactor_20480 : moments 1048575 3409 20480=(64015920, 708389147640, 742799044690343400, 10224127076989711181580) := by
  calc
    _ = moments 1048575 3409 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [cofactor_19968,block_cofactor_19968]; rfl
private theorem block_cofactor_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (20480+d))=(1745664, 36197216000, 37955492792152064, 787066110422943774720) := by decide +kernel
private theorem cofactor_20992 : moments 1048575 3409 20992=(65761584, 744586363640, 780754537482495464, 11011193187412654956300) := by
  calc
    _ = moments 1048575 3409 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [cofactor_20480,block_cofactor_20480]; rfl
private theorem block_cofactor_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (20992+d))=(1745664, 37090995968, 38892688122097664, 826412380574264178688) := by decide +kernel
private theorem cofactor_21504 : moments 1048575 3409 21504=(67507248, 781677359608, 819647225604593128, 11837605567986919134988) := by
  calc
    _ = moments 1048575 3409 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [cofactor_20992,block_cofactor_20992]; rfl
private theorem block_cofactor_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (21504+d))=(1745664, 37984775936, 39829883452043264, 866718338743448877056) := by decide +kernel
private theorem cofactor_22016 : moments 1048575 3409 22016=(69252912, 819662135544, 859477109056636392, 12704323906730368012044) := by
  calc
    _ = moments 1048575 3409 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [cofactor_21504,block_cofactor_21504]; rfl
private theorem block_cofactor_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (22016+d))=(1745664, 38878555904, 40767078781988864, 907983984930497869824) := by decide +kernel
private theorem cofactor_22528 : moments 1048575 3409 22528=(70998576, 858540691448, 900244187838625256, 13612307891660865881868) := by
  calc
    _ = moments 1048575 3409 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [cofactor_22016,block_cofactor_22016]; rfl
private theorem block_cofactor_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (22528+d))=(1745664, 39772335872, 41704274111934464, 950209319135411156992) := by decide +kernel
private theorem cofactor_23040 : moments 1048575 3409 23040=(72744240, 898313027320, 941948461950559720, 14562517210796277038860) := by
  calc
    _ = moments 1048575 3409 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [cofactor_22528,block_cofactor_22528]; rfl
private theorem block_cofactor_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (23040+d))=(1745664, 40666115840, 42641469441880064, 993394341358188738560) := by decide +kernel
private theorem cofactor_23552 : moments 1048575 3409 23552=(74489904, 938979143160, 984589931392439784, 15555911552154465777420) := by
  calc
    _ = moments 1048575 3409 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [cofactor_23040,block_cofactor_23040]; rfl
private theorem block_cofactor_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (23552+d))=(1745664, 41559895808, 43578664771825664, 1037539051598830614528) := by decide +kernel
private theorem cofactor_24064 : moments 1048575 3409 24064=(76235568, 980539038968, 1028168596164265448, 16593450603753296391948) := by
  calc
    _ = moments 1048575 3409 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [cofactor_23552,block_cofactor_23552]; rfl
private theorem block_cofactor_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (24064+d))=(1745664, 42453675776, 44515860101771264, 1082643449857336784896) := by decide +kernel
private theorem cofactor_24576 : moments 1048575 3409 24576=(77981232, 1022992714744, 1072684456266036712, 17676094053610633176844) := by
  calc
    _ = moments 1048575 3409 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [cofactor_24064,block_cofactor_24064]; rfl
private theorem block_cofactor_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (24576+d))=(1745664, 43347455744, 45453055431716864, 1128707536133707249664) := by decide +kernel
private theorem cofactor_25088 : moments 1048575 3409 25088=(79726896, 1066340170488, 1118137511697753576, 18804801589744340426508) := by
  calc
    _ = moments 1048575 3409 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [cofactor_24576,block_cofactor_24576]; rfl
private theorem block_cofactor_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (25088+d))=(1745664, 44241235712, 46390250761662464, 1175731310427942008832) := by decide +kernel
private theorem cofactor_25600 : moments 1048575 3409 25600=(81472560, 1110581406200, 1164527762459416040, 19980532900172282435340) := by
  calc
    _ = moments 1048575 3409 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [cofactor_25088,block_cofactor_25088]; rfl
private theorem block_cofactor_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (25600+d))=(1745664, 45135015680, 47327446091608064, 1223714772740041062400) := by decide +kernel
private theorem cofactor_26112 : moments 1048575 3409 26112=(83218224, 1155716421880, 1211855208551024104, 21204247672912323497740) := by
  calc
    _ = moments 1048575 3409 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [cofactor_25600,block_cofactor_25600]; rfl
private theorem block_cofactor_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (26112+d))=(1745664, 46028795648, 48264641421553664, 1272657923070004410368) := by decide +kernel
private theorem cofactor_26624 : moments 1048575 3409 26624=(84963888, 1201745217528, 1260119849972577768, 22476905595982327908108) := by
  calc
    _ = moments 1048575 3409 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [cofactor_26112,block_cofactor_26112]; rfl
private theorem block_cofactor_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (26624+d))=(1745664, 46922575616, 49201836751499264, 1322560761417832052736) := by decide +kernel
private theorem cofactor_27136 : moments 1048575 3409 27136=(86709552, 1248667793144, 1309321686724077032, 23799466357400159960844) := by
  calc
    _ = moments 1048575 3409 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [cofactor_26624,block_cofactor_26624]; rfl
private theorem block_cofactor_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (27136+d))=(1745664, 47816355584, 50139032081444864, 1373423287783523989504) := by decide +kernel
private theorem cofactor_27648 : moments 1048575 3409 27648=(88455216, 1296484148728, 1359460718805521896, 25172889645183683950348) := by
  calc
    _ = moments 1048575 3409 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [cofactor_27136,block_cofactor_27136]; rfl
private theorem block_cofactor_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (27648+d))=(1745664, 48710135552, 51076227411390464, 1425245502167080220672) := by decide +kernel
private theorem cofactor_28160 : moments 1048575 3409 28160=(90200880, 1345194284280, 1410536946216912360, 26598135147350764171020) := by
  calc
    _ = moments 1048575 3409 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [cofactor_27648,block_cofactor_27648]; rfl
private theorem block_cofactor_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (28160+d))=(1745664, 49603915520, 52013422741336064, 1478027404568500746240) := by decide +kernel
private theorem cofactor_28672 : moments 1048575 3409 28672=(91946544, 1394798199800, 1462550368958248424, 28076162551919264917260) := by
  calc
    _ = moments 1048575 3409 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [cofactor_28160,block_cofactor_28160]; rfl
private theorem block_cofactor_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (28672+d))=(1745664, 50497695488, 52950618071281664, 1531768994987785566208) := by decide +kernel
private theorem cofactor_29184 : moments 1048575 3409 29184=(93692208, 1445295895288, 1515500987029530088, 29607931546907050483468) := by
  calc
    _ = moments 1048575 3409 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [cofactor_28672,block_cofactor_28672]; rfl
private theorem block_cofactor_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (29184+d))=(1745664, 51391475456, 53887813401227264, 1586470273424934680576) := by decide +kernel
private theorem cofactor_29696 : moments 1048575 3409 29696=(95437872, 1496687370744, 1569388800430757352, 31194401820331985164044) := by
  calc
    _ = moments 1048575 3409 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [cofactor_29184,block_cofactor_29184]; rfl
private theorem block_cofactor_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (29696+d))=(1745664, 52285255424, 54825008731172864, 1642131239879948089344) := by decide +kernel
private theorem cofactor_30208 : moments 1048575 3409 30208=(97183536, 1548972626168, 1624213809161930216, 32836533060211933253388) := by
  calc
    _ = moments 1048575 3409 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [cofactor_29696,block_cofactor_29696]; rfl
private theorem block_cofactor_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (30208+d))=(1745664, 53179035392, 55762204061118464, 1698751894352825792512) := by decide +kernel
private theorem cofactor_30720 : moments 1048575 3409 30720=(98929200, 1602151661560, 1679976013223048680, 34535284954564759045900) := by
  calc
    _ = moments 1048575 3409 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [cofactor_30208,block_cofactor_30208]; rfl
private theorem block_cofactor_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (30720+d))=(1745664, 54072815360, 56699399391064064, 1756332236843567790080) := by decide +kernel
private theorem cofactor_31232 : moments 1048575 3409 31232=(100674864, 1656224476920, 1736675412614112744, 36291617191408326835980) := by
  calc
    _ = moments 1048575 3409 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [cofactor_30720,block_cofactor_30720]; rfl
private theorem block_cofactor_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (31232+d))=(1745664, 54966595328, 57636594721009664, 1814872267352174082048) := by decide +kernel
private theorem cofactor_31744 : moments 1048575 3409 31744=(102420528, 1711191072248, 1794312007335122408, 38106489458760500918028) := by
  calc
    _ = moments 1048575 3409 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [cofactor_31232,block_cofactor_31232]; rfl
private theorem block_cofactor_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (31744+d))=(1745664, 55860375296, 58573790050955264, 1874371985878644668416) := by decide +kernel
private theorem cofactor_32256 : moments 1048575 3409 32256=(104166192, 1767051447544, 1852885797386077672, 39980861444639145586444) := by
  calc
    _ = moments 1048575 3409 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [cofactor_31744,block_cofactor_31744]; rfl
private theorem block_cofactor_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (32256+d))=(1745664, 56754155264, 59510985380900864, 1934831392422979549184) := by decide +kernel
private theorem cofactor_32768 : moments 1048575 3409 32768=(105911856, 1823805602808, 1912396782766978536, 41915692837062125135628) := by
  calc
    _ = moments 1048575 3409 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [cofactor_32256,block_cofactor_32256]; rfl
private theorem block_cofactor_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (32768+d))=(1745664, 57647935232, 60448180710846464, 1996250486985178724352) := by decide +kernel
private theorem cofactor_33280 : moments 1048575 3409 33280=(107657520, 1881453538040, 1972844963477825000, 43911943324047303859980) := by
  calc
    _ = moments 1048575 3409 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [cofactor_32768,block_cofactor_32768]; rfl
private theorem block_cofactor_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (33280+d))=(1745664, 58541715200, 61385376040792064, 2058629269565242193920) := by decide +kernel
private theorem cofactor_33792 : moments 1048575 3409 33792=(109403184, 1939995253240, 2034230339518617064, 45970572593612546053900) := by
  calc
    _ = moments 1048575 3409 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [cofactor_33280,block_cofactor_33280]; rfl
private theorem block_cofactor_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (33792+d))=(1745664, 59435495168, 62322571370737664, 2121967740163169957888) := by decide +kernel
private theorem cofactor_34304 : moments 1048575 3409 34304=(111148848, 1999430748408, 2096552910889354728, 48092540333775716011788) := by
  calc
    _ = moments 1048575 3409 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [cofactor_33792,block_cofactor_33792]; rfl
private theorem block_cofactor_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (34304+d))=(1745664, 60329275136, 63259766700683264, 2186265898778962016256) := by decide +kernel
private theorem cofactor_34816 : moments 1048575 3409 34816=(112894512, 2059760023544, 2159812677590037992, 50278806232554678028044) := by
  calc
    _ = moments 1048575 3409 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [cofactor_34304,block_cofactor_34304]; rfl
private theorem block_cofactor_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (34816+d))=(1745664, 61223055104, 64196962030628864, 2251523745412618369024) := by decide +kernel
private theorem cofactor_35328 : moments 1048575 3409 35328=(114640176, 2120983078648, 2224009639620666856, 52530329977967296397068) := by
  calc
    _ = moments 1048575 3409 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [cofactor_34816,block_cofactor_34816]; rfl
private theorem block_cofactor_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (35328+d))=(1745664, 62116835072, 65134157360574464, 2317741280064139016192) := by decide +kernel
private theorem cofactor_35840 : moments 1048575 3409 35840=(116385840, 2183099913720, 2289143796981241320, 54848071258031435413260) := by
  calc
    _ = moments 1048575 3409 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [cofactor_35328,block_cofactor_35328]; rfl
private theorem block_cofactor_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (35840+d))=(1745664, 63010615040, 66071352690520064, 2384918502733523957760) := by decide +kernel
private theorem cofactor_36352 : moments 1048575 3409 36352=(118131504, 2246110528760, 2355215149671761384, 57232989760764959371020) := by
  calc
    _ = moments 1048575 3409 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [cofactor_35840,block_cofactor_35840]; rfl
private theorem block_cofactor_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (36352+d))=(1745664, 63904395008, 67008548020465664, 2453055413420773193728) := by decide +kernel
private theorem cofactor_36864 : moments 1048575 3409 36864=(119877168, 2310014923768, 2422223697692227048, 59686045174185732564748) := by
  calc
    _ = moments 1048575 3409 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [cofactor_36352,block_cofactor_36352]; rfl
private theorem block_cofactor_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (36864+d))=(1745664, 64798174976, 67945743350411264, 2522152012125886724096) := by decide +kernel
private theorem cofactor_37376 : moments 1048575 3409 37376=(121622832, 2374813098744, 2490169441042638312, 62208197186311619288844) := by
  calc
    _ = moments 1048575 3409 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [cofactor_36864,block_cofactor_36864]; rfl
private theorem block_cofactor_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (37376+d))=(1745664, 65691954944, 68882938680356864, 2592208298848864548864) := by decide +kernel
private theorem cofactor_37888 : moments 1048575 3409 37888=(123368496, 2440505053688, 2559052379722995176, 64800405485160483837708) := by
  calc
    _ = moments 1048575 3409 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [cofactor_37376,block_cofactor_37376]; rfl
private theorem block_cofactor_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (37888+d))=(1745664, 66585734912, 69820134010302464, 2663224273589706668032) := by decide +kernel
private theorem cofactor_38400 : moments 1048575 3409 38400=(125114160, 2507090788600, 2628872513733297640, 67463629758750190505740) := by
  calc
    _ = moments 1048575 3409 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [cofactor_37888,block_cofactor_37888]; rfl
private theorem block_cofactor_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (38400+d))=(1745664, 67479514880, 70757329340248064, 2735199936348413081600) := by decide +kernel
private theorem cofactor_38912 : moments 1048575 3409 38912=(126859824, 2574570303480, 2699629843073545704, 70198829695098603587340) := by
  calc
    _ = moments 1048575 3409 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [cofactor_38400,block_cofactor_38400]; rfl
private theorem block_cofactor_38912 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (38912+d))=(1745664, 68373294848, 71694524670193664, 2808135287124983789568) := by decide +kernel
private theorem cofactor_39424 : moments 1048575 3409 39424=(128605488, 2642943598328, 2771324367743739368, 73006964982223587376908) := by
  calc
    _ = moments 1048575 3409 38912 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (38912+d) := madd _ _ 38912 512
    _ = _ := by rw [cofactor_38912,block_cofactor_38912]; rfl
private theorem block_cofactor_39424 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (39424+d))=(1745664, 69267074816, 72631720000139264, 2882030325919418791936) := by decide +kernel
private theorem cofactor_39936 : moments 1048575 3409 39936=(130351152, 2712210673144, 2843956087743878632, 75888995308143006168844) := by
  calc
    _ = moments 1048575 3409 39424 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (39424+d) := madd _ _ 39424 512
    _ = _ := by rw [cofactor_39424,block_cofactor_39424]; rfl
private theorem block_cofactor_39936 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (39936+d))=(1745664, 70160854784, 73568915330084864, 2956885052731718088704) := by decide +kernel
private theorem cofactor_40448 : moments 1048575 3409 40448=(132096816, 2782371527928, 2917525003073963496, 78845880360874724257548) := by
  calc
    _ = moments 1048575 3409 39936 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (39936+d) := madd _ _ 39936 512
    _ = _ := by rw [cofactor_39936,block_cofactor_39936]; rfl
private theorem block_cofactor_40448 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (40448+d))=(1745664, 71054634752, 74506110660030464, 3032699467561881679872) := by decide +kernel
private theorem cofactor_40960 : moments 1048575 3409 40960=(133842480, 2853426162680, 2992031113733993960, 81878579828436605937420) := by
  calc
    _ = moments 1048575 3409 40448 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (40448+d) := madd _ _ 40448 512
    _ = _ := by rw [cofactor_40448,block_cofactor_40448]; rfl
private theorem block_cofactor_40960 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (40960+d))=(1745664, 71948414720, 75443305989976064, 3109473570409909565440) := by decide +kernel
private theorem cofactor_41472 : moments 1048575 3409 41472=(135588144, 2925374577400, 3067474419723970024, 84988053398846515502860) := by
  calc
    _ = moments 1048575 3409 40960 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (40960+d) := madd _ _ 40960 512
    _ = _ := by rw [cofactor_40960,block_cofactor_40960]; rfl
private theorem block_cofactor_41472 : (∑ d∈Finset.range 512, momentsAt 1048575 3409 (41472+d))=(1745664, 72842194688, 76380501319921664, 3187207361275801745408) := by decide +kernel
private theorem cofactor_41984 : moments 1048575 3409 41984=(137333808, 2998216772088, 3143854921043891688, 88175260760122317248268) := by
  calc
    _ = moments 1048575 3409 41472 + ∑ d∈Finset.range 512, momentsAt 1048575 3409 (41472+d) := madd _ _ 41472 512
    _ = _ := by rw [cofactor_41472,block_cofactor_41472]; rfl
private theorem block_cofactor_41984 : (∑ d∈Finset.range 352, momentsAt 1048575 3409 (41984+d))=(1200144, 50597471056, 53055241167199744, 2236795437596689864576) := by decide +kernel
theorem cofactor_moments : moments 1048575 3409 42336=(138533952, 3048814243144, 3196910162211091432, 90412056197719007112844) := by
  calc
    _ = moments 1048575 3409 41984 + ∑ d∈Finset.range 352, momentsAt 1048575 3409 (41984+d) := madd _ _ 41984 352
    _ = _ := by rw [cofactor_41984,block_cofactor_41984]; rfl
end ProximityPrize.SubmissionBinaryLower.B6412H16Moments
