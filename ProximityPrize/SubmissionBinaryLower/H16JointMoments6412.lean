import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Moments
open B6407TotalDegree (moments momentsAt)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
private theorem madd (w s n k : ℕ) : moments w s (n+k) = moments w s n + ∑ d∈Finset.range k, momentsAt w s (n+d) := by
  unfold moments; rw [Finset.sum_range_add]
private theorem source_0 : moments 1048575 3800 0=(0, 0, 0, 0) := rfl
private theorem block_source_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem source_512 : moments 1048575 3800 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 3800 0 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (0+d) := madd _ _ 0 512
    _ = _ := by rw [source_0,block_source_0]; rfl
private theorem block_source_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem source_1024 : moments 1048575 3800 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3800 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (512+d) := madd _ _ 512 512
    _ = _ := by rw [source_512,block_source_512]; rfl
private theorem block_source_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem source_1536 : moments 1048575 3800 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3800 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [source_1024,block_source_1024]; rfl
private theorem block_source_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem source_2048 : moments 1048575 3800 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3800 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [source_1536,block_source_1536]; rfl
private theorem block_source_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem source_2560 : moments 1048575 3800 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3800 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [source_2048,block_source_2048]; rfl
private theorem block_source_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem source_3072 : moments 1048575 3800 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3800 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [source_2560,block_source_2560]; rfl
private theorem block_source_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (3072+d))=(1704192, 5681883648, 5957878305259776, 19902902044839870336) := by decide +kernel
private theorem source_3584 : moments 1048575 3800 3584=(6424320, 15345559040, 16090961897588480, 43244460099769040000) := by
  calc
    _ = moments 1048575 3800 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [source_3072,block_source_3072]; rfl
private theorem block_source_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (3584+d))=(1922528, 7385838516, 7744602012241520, 29796361018152961050) := by decide +kernel
private theorem source_4096 : moments 1048575 3800 4096=(8346848, 22731397556, 23835563909830000, 73040821117922001050) := by
  calc
    _ = moments 1048575 3800 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [source_3584,block_source_3584]; rfl
private theorem block_source_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (4096+d))=(1945856, 8467392256, 8878692138195200, 38680200778144345600) := by decide +kernel
private theorem source_4608 : moments 1048575 3800 4608=(10292704, 31198789812, 32714256048025200, 111721021896066346650) := by
  calc
    _ = moments 1048575 3800 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [source_4096,block_source_4096]; rfl
private theorem block_source_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (4608+d))=(1945856, 9463670528, 9923364627257600, 48306855734735859200) := by decide +kernel
private theorem source_5120 : moments 1048575 3800 5120=(12238560, 40662460340, 42637620675282800, 160027877630802205850) := by
  calc
    _ = moments 1048575 3800 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [source_4608,block_source_4608]; rfl
private theorem block_source_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (5120+d))=(1945856, 10459948800, 10968037116320000, 59003255320127270400) := by decide +kernel
private theorem source_5632 : moments 1048575 3800 5632=(14184416, 51122409140, 53605657791602800, 219031132950929476250) := by
  calc
    _ = moments 1048575 3800 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [source_5120,block_source_5120]; rfl
private theorem block_source_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (5632+d))=(1945856, 11456227072, 12012709605382400, 70769399534318579200) := by decide +kernel
private theorem source_6144 : moments 1048575 3800 6144=(16130272, 62578636212, 65618367396985200, 289800532485248055450) := by
  calc
    _ = moments 1048575 3800 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [source_5632,block_source_5632]; rfl
private theorem block_source_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (6144+d))=(1945856, 12452505344, 13057382094444800, 83605288377309785600) := by decide +kernel
private theorem source_6656 : moments 1048575 3800 6656=(18076128, 75031141556, 78675749491430000, 373405820862557841050) := by
  calc
    _ = moments 1048575 3800 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [source_6144,block_source_6144]; rfl
private theorem block_source_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (6656+d))=(1945856, 13448783616, 14102054583507200, 97510921849100889600) := by decide +kernel
private theorem source_7168 : moments 1048575 3800 7168=(20021984, 88479925172, 92777804074937200, 470916742711658730650) := by
  calc
    _ = moments 1048575 3800 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [source_6656,block_source_6656]; rfl
private theorem block_source_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (7168+d))=(1945856, 14445061888, 15146727072569600, 112486299949691891200) := by decide +kernel
private theorem source_7680 : moments 1048575 3800 7680=(21967840, 102924987060, 107924531147506800, 583403042661350621850) := by
  calc
    _ = moments 1048575 3800 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [source_7168,block_source_7168]; rfl
private theorem block_source_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (7680+d))=(1945856, 15441340160, 16191399561632000, 128531422679082790400) := by decide +kernel
private theorem source_8192 : moments 1048575 3800 8192=(23913696, 118366327220, 124115930709138800, 711934465340433412250) := by
  calc
    _ = moments 1048575 3800 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [source_7680,block_source_7680]; rfl
private theorem block_source_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (8192+d))=(1945856, 16437618432, 17236072050694400, 145646290037273587200) := by decide +kernel
private theorem source_8704 : moments 1048575 3800 8704=(25859552, 134803945652, 141352002759833200, 857580755377706999450) := by
  calc
    _ = moments 1048575 3800 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [source_8192,block_source_8192]; rfl
private theorem block_source_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (8704+d))=(1945856, 17433896704, 18280744539756800, 163830902024264281600) := by decide +kernel
private theorem source_9216 : moments 1048575 3800 9216=(27805408, 152237842356, 159632747299590000, 1021411657401971281050) := by
  calc
    _ = moments 1048575 3800 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [source_8704,block_source_8704]; rfl
private theorem block_source_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (9216+d))=(1945856, 18430174976, 19325417028819200, 183085258640054873600) := by decide +kernel
private theorem source_9728 : moments 1048575 3800 9728=(29751264, 170668017332, 178958164328409200, 1204496916042026154650) := by
  calc
    _ = moments 1048575 3800 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [source_9216,block_source_9216]; rfl
private theorem block_source_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (9728+d))=(1945856, 19426453248, 20370089517881600, 203409359884645363200) := by decide +kernel
private theorem source_10240 : moments 1048575 3800 10240=(31697120, 190094470580, 199328253846290800, 1407906275926671517850) := by
  calc
    _ = moments 1048575 3800 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [source_9728,block_source_9728]; rfl
private theorem block_source_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (10240+d))=(1945856, 20422731520, 21414762006944000, 224803205758035750400) := by decide +kernel
private theorem source_10752 : moments 1048575 3800 10752=(33642976, 210517202100, 220743015853234800, 1632709481684707268250) := by
  calc
    _ = moments 1048575 3800 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [source_10240,block_source_10240]; rfl
private theorem block_source_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (10752+d))=(1945856, 21419009792, 22459434496006400, 247266796260226035200) := by decide +kernel
private theorem source_11264 : moments 1048575 3800 11264=(35588832, 231936211892, 243202450349241200, 1879976277944933303450) := by
  calc
    _ = moments 1048575 3800 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [source_10752,block_source_10752]; rfl
private theorem block_source_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (11264+d))=(1945856, 22415288064, 23504106985068800, 270800131391216217600) := by decide +kernel
private theorem source_11776 : moments 1048575 3800 11776=(37534688, 254351499956, 266706557334310000, 2150776409336149521050) := by
  calc
    _ = moments 1048575 3800 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [source_11264,block_source_11264]; rfl
private theorem block_source_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (11776+d))=(1945856, 23411566336, 24548779474131200, 295403211151006297600) := by decide +kernel
private theorem source_12288 : moments 1048575 3800 12288=(39480544, 277763066292, 291255336808441200, 2446179620487155818650) := by
  calc
    _ = moments 1048575 3800 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [source_11776,block_source_11776]; rfl
private theorem block_source_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (12288+d))=(1945856, 24407844608, 25593451963193600, 321076035539596275200) := by decide +kernel
private theorem source_12800 : moments 1048575 3800 12800=(41426400, 302170910900, 316848788771634800, 2767255656026752093850) := by
  calc
    _ = moments 1048575 3800 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [source_12288,block_source_12288]; rfl
private theorem block_source_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (12800+d))=(1945856, 25404122880, 26638124452256000, 347818604556986150400) := by decide +kernel
private theorem source_13312 : moments 1048575 3800 13312=(43372256, 327575033780, 343486913223890800, 3115074260583738244250) := by
  calc
    _ = moments 1048575 3800 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [source_12800,block_source_12800]; rfl
private theorem block_source_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (13312+d))=(1945856, 26400401152, 27682796941318400, 375630918203175923200) := by decide +kernel
private theorem source_13824 : moments 1048575 3800 13824=(45318112, 353975434932, 371169710165209200, 3490705178786914167450) := by
  calc
    _ = moments 1048575 3800 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [source_13312,block_source_13312]; rfl
private theorem block_source_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (13824+d))=(1945856, 27396679424, 28727469430380800, 404512976478165593600) := by decide +kernel
private theorem source_14336 : moments 1048575 3800 14336=(47263968, 381372114356, 399897179595590000, 3895218155265079761050) := by
  calc
    _ = moments 1048575 3800 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [source_13824,block_source_13824]; rfl
private theorem block_source_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (14336+d))=(1945856, 28392957696, 29772141919443200, 434464779381955161600) := by decide +kernel
private theorem source_14848 : moments 1048575 3800 14848=(49209824, 409765072052, 429669321515033200, 4329682934647034922650) := by
  calc
    _ = moments 1048575 3800 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [source_14336,block_source_14336]; rfl
private theorem block_source_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (14848+d))=(1945856, 29389235968, 30816814408505600, 465486326914544627200) := by decide +kernel
private theorem source_15360 : moments 1048575 3800 15360=(51155680, 439154308020, 460486135923538800, 4795169261561579549850) := by
  calc
    _ = moments 1048575 3800 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [source_14848,block_source_14848]; rfl
private theorem block_source_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (15360+d))=(1945856, 30385514240, 31861486897568000, 497577619075933990400) := by decide +kernel
private theorem source_15872 : moments 1048575 3800 15872=(53101536, 469539822260, 492347622821106800, 5292746880637513540250) := by
  calc
    _ = moments 1048575 3800 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [source_15360,block_source_15360]; rfl
private theorem block_source_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (15872+d))=(1945856, 31381792512, 32906159386630400, 530738655866123251200) := by decide +kernel
private theorem source_16384 : moments 1048575 3800 16384=(55047392, 500921614772, 525253782207737200, 5823485536503636791450) := by
  calc
    _ = moments 1048575 3800 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [source_15872,block_source_15872]; rfl
private theorem block_source_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (16384+d))=(1945856, 32378070784, 33950831875692800, 564969437285112409600) := by decide +kernel
private theorem source_16896 : moments 1048575 3800 16896=(56993248, 533299685556, 559204614083430000, 6388454973788749201050) := by
  calc
    _ = moments 1048575 3800 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [source_16384,block_source_16384]; rfl
private theorem block_source_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (16896+d))=(1945856, 33374349056, 34995504364755200, 600269963332901465600) := by decide +kernel
private theorem source_17408 : moments 1048575 3800 17408=(58939104, 566674034612, 594200118448185200, 6988724937121650666650) := by
  calc
    _ = moments 1048575 3800 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [source_16896,block_source_16896]; rfl
private theorem block_source_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (17408+d))=(1945856, 34370627328, 36040176853817600, 636640234009490419200) := by decide +kernel
private theorem source_17920 : moments 1048575 3800 17920=(60884960, 601044661940, 630240295302002800, 7625365171131141085850) := by
  calc
    _ = moments 1048575 3800 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [source_17408,block_source_17408]; rfl
private theorem block_source_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (17920+d))=(1945856, 35366905600, 37084849342880000, 674080249314879270400) := by decide +kernel
private theorem source_18432 : moments 1048575 3800 18432=(62830816, 636411567540, 667325144644882800, 8299445420446020356250) := by
  calc
    _ = moments 1048575 3800 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [source_17920,block_source_17920]; rfl
private theorem block_source_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (18432+d))=(1945856, 36363183872, 38129521831942400, 712590009249068019200) := by decide +kernel
private theorem source_18944 : moments 1048575 3800 18944=(64776672, 672774751412, 705454666476825200, 9012035429695088375450) := by
  calc
    _ = moments 1048575 3800 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [source_18432,block_source_18432]; rfl
private theorem block_source_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (18944+d))=(1945856, 37359462144, 39174194321004800, 752169513812056665600) := by decide +kernel
private theorem source_19456 : moments 1048575 3800 19456=(66722528, 710134213556, 744628860797830000, 9764204943507145041050) := by
  calc
    _ = moments 1048575 3800 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [source_18944,block_source_18944]; rfl
private theorem block_source_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (19456+d))=(1945856, 38355740416, 40218866810067200, 792818763003845209600) := by decide +kernel
private theorem source_19968 : moments 1048575 3800 19968=(68668384, 748489953972, 784847727607897200, 10557023706510990250650) := by
  calc
    _ = moments 1048575 3800 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [source_19456,block_source_19456]; rfl
private theorem block_source_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (19968+d))=(1945856, 39352018688, 41263539299129600, 834537756824433651200) := by decide +kernel
private theorem source_20480 : moments 1048575 3800 20480=(70614240, 787841972660, 826111266907026800, 11391561463335423901850) := by
  calc
    _ = moments 1048575 3800 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [source_19968,block_source_19968]; rfl
private theorem block_source_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (20480+d))=(1945856, 40348296960, 42308211788192000, 877326495273821990400) := by decide +kernel
private theorem source_20992 : moments 1048575 3800 20992=(72560096, 828190269620, 868419478695218800, 12268887958609245892250) := by
  calc
    _ = moments 1048575 3800 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [source_20480,block_source_20480]; rfl
private theorem block_source_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (20992+d))=(1945856, 41344575232, 43352884277254400, 921184978352010227200) := by decide +kernel
private theorem source_21504 : moments 1048575 3800 21504=(74505952, 869534844852, 911772362972473200, 13190072936961256119450) := by
  calc
    _ = moments 1048575 3800 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [source_20992,block_source_20992]; rfl
private theorem block_source_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (21504+d))=(1945856, 42340853504, 44397556766316800, 966113206058998361600) := by decide +kernel
private theorem source_22016 : moments 1048575 3800 22016=(76451808, 911875698356, 956169919738790000, 14156186143020254481050) := by
  calc
    _ = moments 1048575 3800 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [source_21504,block_source_21504]; rfl
private theorem block_source_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (22016+d))=(1945856, 43337131776, 45442229255379200, 1012111178394786393600) := by decide +kernel
private theorem source_22528 : moments 1048575 3800 22528=(78397664, 955212830132, 1001612148994169200, 15168297321415040874650) := by
  calc
    _ = moments 1048575 3800 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [source_22016,block_source_22016]; rfl
private theorem block_source_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (22528+d))=(1945856, 44333410048, 46486901744441600, 1059178895359374323200) := by decide +kernel
private theorem source_23040 : moments 1048575 3800 23040=(80343520, 999546240180, 1048099050738610800, 16227476216774415197850) := by
  calc
    _ = moments 1048575 3800 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [source_22528,block_source_22528]; rfl
private theorem block_source_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (23040+d))=(1945856, 45329688320, 47531574233504000, 1107316356952762150400) := by decide +kernel
private theorem source_23552 : moments 1048575 3800 23552=(82289376, 1044875928500, 1095630624972114800, 17334792573727177348250) := by
  calc
    _ = moments 1048575 3800 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [source_23040,block_source_23040]; rfl
private theorem block_source_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (23552+d))=(1945856, 46325966592, 48576246722566400, 1156523563174949875200) := by decide +kernel
private theorem source_24064 : moments 1048575 3800 24064=(84235232, 1091201895092, 1144206871694681200, 18491316136902127223450) := by
  calc
    _ = moments 1048575 3800 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [source_23552,block_source_23552]; rfl
private theorem block_source_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (24064+d))=(1945856, 47322244864, 49620919211628800, 1206800514025937497600) := by decide +kernel
private theorem source_24576 : moments 1048575 3800 24576=(86181088, 1138524139956, 1193827790906310000, 19698116650928064721050) := by
  calc
    _ = moments 1048575 3800 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [source_24064,block_source_24064]; rfl
private theorem block_source_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (24576+d))=(1945856, 48318523136, 50665591700691200, 1258147209505725017600) := by decide +kernel
private theorem source_25088 : moments 1048575 3800 25088=(88126944, 1186842663092, 1244493382607001200, 20956263860433789738650) := by
  calc
    _ = moments 1048575 3800 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [source_24576,block_source_24576]; rfl
private theorem block_source_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (25088+d))=(1945856, 49314801408, 51710264189753600, 1310563649614312435200) := by decide +kernel
private theorem source_25600 : moments 1048575 3800 25600=(90072800, 1236157464500, 1296203646796754800, 22266827510048102173850) := by
  calc
    _ = moments 1048575 3800 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [source_25088,block_source_25088]; rfl
private theorem block_source_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (25600+d))=(1945856, 50311079680, 52754936678816000, 1364049834351699750400) := by decide +kernel
private theorem source_26112 : moments 1048575 3800 26112=(92018656, 1286468544180, 1348958583475570800, 23630877344399801924250) := by
  calc
    _ = moments 1048575 3800 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [source_25600,block_source_25600]; rfl
private theorem block_source_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (26112+d))=(1945856, 51307357952, 53799609167878400, 1418605763717886963200) := by decide +kernel
private theorem source_26624 : moments 1048575 3800 26624=(93964512, 1337775902132, 1402758192643449200, 25049483108117688887450) := by
  calc
    _ = moments 1048575 3800 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [source_26112,block_source_26112]; rfl
private theorem block_source_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (26624+d))=(1945856, 52303636224, 54844281656940800, 1474231437712874073600) := by decide +kernel
private theorem source_27136 : moments 1048575 3800 27136=(95910368, 1390079538356, 1457602474300390000, 26523714545830562961050) := by
  calc
    _ = moments 1048575 3800 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [source_26624,block_source_26624]; rfl
private theorem block_source_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (27136+d))=(1945856, 53299914496, 55888954146003200, 1530926856336661081600) := by decide +kernel
private theorem source_27648 : moments 1048575 3800 27648=(97856224, 1443379452852, 1513491428446393200, 28054641402167224042650) := by
  calc
    _ = moments 1048575 3800 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [source_27136,block_source_27136]; rfl
private theorem block_source_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (27648+d))=(1945856, 54296192768, 56933626635065600, 1588692019589247987200) := by decide +kernel
private theorem source_28160 : moments 1048575 3800 28160=(99802080, 1497675645620, 1570425055081458800, 29643333421756472029850) := by
  calc
    _ = moments 1048575 3800 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [source_27648,block_source_27648]; rfl
private theorem block_source_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (28160+d))=(1945856, 55292471040, 57978299124128000, 1647526927470634790400) := by decide +kernel
private theorem source_28672 : moments 1048575 3800 28672=(101747936, 1552968116660, 1628403354205586800, 31290860349227106820250) := by
  calc
    _ = moments 1048575 3800 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [source_28160,block_source_28160]; rfl
private theorem block_source_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (28672+d))=(1945856, 56288749312, 59022971613190400, 1707431579980821491200) := by decide +kernel
private theorem source_29184 : moments 1048575 3800 29184=(103693792, 1609256865972, 1687426325818777200, 32998291929207928311450) := by
  calc
    _ = moments 1048575 3800 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [source_28672,block_source_28672]; rfl
private theorem block_source_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (29184+d))=(1945856, 57285027584, 60067644102252800, 1768405977119808089600) := by decide +kernel
private theorem source_29696 : moments 1048575 3800 29696=(105639648, 1666541893556, 1747493969921030000, 34766697906327736401050) := by
  calc
    _ = moments 1048575 3800 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [source_29184,block_source_29184]; rfl
private theorem block_source_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (29696+d))=(1945856, 58281305856, 61112316591315200, 1830450118887594585600) := by decide +kernel
private theorem source_30208 : moments 1048575 3800 30208=(107585504, 1724823199412, 1808606286512345200, 36597148025215330986650) := by
  calc
    _ = moments 1048575 3800 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [source_29696,block_source_29696]; rfl
private theorem block_source_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (30208+d))=(1945856, 59277584128, 62156989080377600, 1893564005284180979200) := by decide +kernel
private theorem source_30720 : moments 1048575 3800 30720=(109531360, 1784100783540, 1870763275592722800, 38490712030499511965850) := by
  calc
    _ = moments 1048575 3800 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [source_30208,block_source_30208]; rfl
private theorem block_source_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (30720+d))=(1945856, 60273862400, 63201661569440000, 1957747636309567270400) := by decide +kernel
private theorem source_31232 : moments 1048575 3800 31232=(111477216, 1844374645940, 1933964937162162800, 40448459666809079236250) := by
  calc
    _ = moments 1048575 3800 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [source_30720,block_source_30720]; rfl
private theorem block_source_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (31232+d))=(1945856, 61270140672, 64246334058502400, 2023001011963753459200) := by decide +kernel
private theorem source_31744 : moments 1048575 3800 31744=(113423072, 1905644786612, 1998211271220665200, 42471460678772832695450) := by
  calc
    _ = moments 1048575 3800 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [source_31232,block_source_31232]; rfl
private theorem block_source_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (31744+d))=(1945856, 62266418944, 65291006547564800, 2089324132246739545600) := by decide +kernel
private theorem source_32256 : moments 1048575 3800 32256=(115368928, 1967911205556, 2063502277768230000, 44560784811019572241050) := by
  calc
    _ = moments 1048575 3800 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [source_31744,block_source_31744]; rfl
private theorem block_source_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (32256+d))=(1945856, 63262697216, 66335679036627200, 2156716997158525529600) := by decide +kernel
private theorem source_32768 : moments 1048575 3800 32768=(117314784, 2031173902772, 2129837956804857200, 46717501808178097770650) := by
  calc
    _ = moments 1048575 3800 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [source_32256,block_source_32256]; rfl
private theorem block_source_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (32768+d))=(1945856, 64258975488, 67380351525689600, 2225179606699111411200) := by decide +kernel
private theorem source_33280 : moments 1048575 3800 33280=(119260640, 2095432878260, 2197218308330546800, 48942681414877209181850) := by
  calc
    _ = moments 1048575 3800 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [source_32768,block_source_32768]; rfl
private theorem block_source_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (33280+d))=(1945856, 65255253760, 68425024014752000, 2294711960868497190400) := by decide +kernel
private theorem source_33792 : moments 1048575 3800 33792=(121206496, 2160688132020, 2265643332345298800, 51237393375745706372250) := by
  calc
    _ = moments 1048575 3800 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [source_33280,block_source_33280]; rfl
private theorem block_source_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (33792+d))=(1945856, 66251532032, 69469696503814400, 2365314059666682867200) := by decide +kernel
private theorem source_34304 : moments 1048575 3800 34304=(123152352, 2226939664052, 2335113028849113200, 53602707435412389239450) := by
  calc
    _ = moments 1048575 3800 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [source_33792,block_source_33792]; rfl
private theorem block_source_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (34304+d))=(1945856, 67247810304, 70514368992876800, 2436985903093668441600) := by decide +kernel
private theorem source_34816 : moments 1048575 3800 34816=(125098208, 2294187474356, 2405627397841990000, 56039693338506057681050) := by
  calc
    _ = moments 1048575 3800 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [source_34304,block_source_34304]; rfl
private theorem block_source_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (34816+d))=(1945856, 68244088576, 71559041481939200, 2509727491149453913600) := by decide +kernel
private theorem source_35328 : moments 1048575 3800 35328=(127044064, 2362431562932, 2477186439323929200, 58549420829655511594650) := by
  calc
    _ = moments 1048575 3800 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [source_34816,block_source_34816]; rfl
private theorem block_source_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (35328+d))=(1945856, 69240366848, 72603713971001600, 2583538823834039283200) := by decide +kernel
private theorem source_35840 : moments 1048575 3800 35840=(128989920, 2431671929780, 2549790153294930800, 61132959653489550877850) := by
  calc
    _ = moments 1048575 3800 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [source_35328,block_source_35328]; rfl
private theorem block_source_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (35840+d))=(1945856, 70236645120, 73648386460064000, 2658419901147424550400) := by decide +kernel
private theorem source_36352 : moments 1048575 3800 36352=(130935776, 2501908574900, 2623438539754994800, 63791379554636975428250) := by
  calc
    _ = moments 1048575 3800 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [source_35840,block_source_35840]; rfl
private theorem block_source_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (36352+d))=(1945856, 71232923392, 74693058949126400, 2734370723089609715200) := by decide +kernel
private theorem source_36864 : moments 1048575 3800 36864=(132881632, 2573141498292, 2698131598704121200, 66525750277726585143450) := by
  calc
    _ = moments 1048575 3800 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [source_36352,block_source_36352]; rfl
private theorem block_source_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (36864+d))=(1945856, 72229201664, 75737731438188800, 2811391289660594777600) := by decide +kernel
private theorem source_37376 : moments 1048575 3800 37376=(134827488, 2645370699956, 2773869330142310000, 69337141567387179921050) := by
  calc
    _ = moments 1048575 3800 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [source_36864,block_source_36864]; rfl
private theorem block_source_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (37376+d))=(1945856, 73225479936, 76782403927251200, 2889481600860379737600) := by decide +kernel
private theorem source_37888 : moments 1048575 3800 37888=(136773344, 2718596179892, 2850651734069561200, 72226623168247559658650) := by
  calc
    _ = moments 1048575 3800 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [source_37376,block_source_37376]; rfl
private theorem block_source_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (37888+d))=(1945856, 74221758208, 77827076416313600, 2968641656688964595200) := by decide +kernel
private theorem source_38400 : moments 1048575 3800 38400=(138719200, 2792817938100, 2928478810485874800, 75195264824936524253850) := by
  calc
    _ = moments 1048575 3800 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [source_37888,block_source_37888]; rfl
private theorem block_source_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3800 (38400+d))=(1945856, 75218036480, 78871748905376000, 3048871457146349350400) := by decide +kernel
private theorem source_38912 : moments 1048575 3800 38912=(140665056, 2868035974580, 3007350559391250800, 78244136282082873604250) := by
  calc
    _ = moments 1048575 3800 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3800 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [source_38400,block_source_38400]; rfl
private theorem block_source_38912 : (∑ d∈Finset.range 489, momentsAt 1048575 3800 (38912+d))=(1858445, 72769272420, 76304036297219600, 2987799676748085264600) := by decide +kernel
theorem source_moments : moments 1048575 3800 39401=(142523501, 2940805247000, 3083654595688470400, 81231935958830958868850) := by
  calc
    _ = moments 1048575 3800 38912 + ∑ d∈Finset.range 489, momentsAt 1048575 3800 (38912+d) := madd _ _ 38912 489
    _ = _ := by rw [source_38912,block_source_38912]; rfl
private theorem cofactor_0 : moments 1048575 3799 0=(0, 0, 0, 0) := rfl
private theorem block_cofactor_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem cofactor_512 : moments 1048575 3799 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  calc
    _ = moments 1048575 3799 0 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (0+d) := madd _ _ 0 512
    _ = _ := by rw [cofactor_0,block_cofactor_0]; rfl
private theorem block_cofactor_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem cofactor_1024 : moments 1048575 3799 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3799 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (512+d) := madd _ _ 512 512
    _ = _ := by rw [cofactor_512,block_cofactor_512]; rfl
private theorem block_cofactor_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem cofactor_1536 : moments 1048575 3799 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3799 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [cofactor_1024,block_cofactor_1024]; rfl
private theorem block_cofactor_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem cofactor_2048 : moments 1048575 3799 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3799 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [cofactor_1536,block_cofactor_1536]; rfl
private theorem block_cofactor_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem cofactor_2560 : moments 1048575 3799 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3799 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [cofactor_2048,block_cofactor_2048]; rfl
private theorem block_cofactor_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem cofactor_3072 : moments 1048575 3799 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3799 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [cofactor_2560,block_cofactor_2560]; rfl
private theorem block_cofactor_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (3072+d))=(1704192, 5681883648, 5957878305259776, 19902902044839870336) := by decide +kernel
private theorem cofactor_3584 : moments 1048575 3799 3584=(6424320, 15345559040, 16090961897588480, 43244460099769040000) := by
  calc
    _ = moments 1048575 3799 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [cofactor_3072,block_cofactor_3072]; rfl
private theorem block_cofactor_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (3584+d))=(1922232, 7384670204, 7743376950610772, 29791523433825160494) := by decide +kernel
private theorem cofactor_4096 : moments 1048575 3799 4096=(8346552, 22730229244, 23834338848199252, 73035983533594200494) := by
  calc
    _ = moments 1048575 3799 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [cofactor_3584,block_cofactor_3584]; rfl
private theorem block_cofactor_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (4096+d))=(1945344, 8465164544, 8876356217030144, 38670025457221298944) := by decide +kernel
private theorem cofactor_4608 : moments 1048575 3799 4608=(10291896, 31195393788, 32710695065229396, 111706008990815499438) := by
  calc
    _ = moments 1048575 3799 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [cofactor_4096,block_cofactor_4096]; rfl
private theorem block_cofactor_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (4608+d))=(1945344, 9461180672, 9920753828447744, 48294147692189641472) := by decide +kernel
private theorem cofactor_5120 : moments 1048575 3799 5120=(12237240, 40656574460, 42631448893677140, 160000156683005140910) := by
  calc
    _ = moments 1048575 3799 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [cofactor_4608,block_cofactor_4608]; rfl
private theorem block_cofactor_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (5120+d))=(1945344, 10457196800, 10965151439865344, 58987733081249606400) := by decide +kernel
private theorem cofactor_5632 : moments 1048575 3799 5632=(14182584, 51113771260, 53596600333542484, 218987889764254747310) := by
  calc
    _ = moments 1048575 3799 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [cofactor_5120,block_cofactor_5120]; rfl
private theorem block_cofactor_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (5632+d))=(1945344, 11453212928, 12009549051282944, 70750781624401193728) := by decide +kernel
private theorem cofactor_6144 : moments 1048575 3799 6144=(16127928, 62566984188, 65606149384825428, 289738671388655941038) := by
  calc
    _ = moments 1048575 3799 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [cofactor_5632,block_cofactor_5632]; rfl
private theorem block_cofactor_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (6144+d))=(1945344, 12449229056, 13053946662700544, 83583293321644403456) := by decide +kernel
private theorem cofactor_6656 : moments 1048575 3799 6656=(18073272, 75016213244, 78660096047525972, 373321964710300344494) := by
  calc
    _ = moments 1048575 3799 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [cofactor_6144,block_cofactor_6144]; rfl
private theorem block_cofactor_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (6656+d))=(1945344, 13445245184, 14098344274118144, 97485268172979235584) := by decide +kernel
private theorem cofactor_7168 : moments 1048575 3799 7168=(20018616, 88461458428, 92758440321644116, 470807232883279580078) := by
  calc
    _ = moments 1048575 3799 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [cofactor_6656,block_cofactor_6656]; rfl
private theorem block_cofactor_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (7168+d))=(1945344, 14441261312, 15142741885535744, 112456706178405690112) := by decide +kernel
private theorem cofactor_7680 : moments 1048575 3799 7680=(21963960, 102902719740, 107901182207179860, 583263939061685270190) := by
  calc
    _ = moments 1048575 3799 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [cofactor_7168,block_cofactor_7168]; rfl
private theorem block_cofactor_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (7680+d))=(1945344, 15437277440, 16187139496953344, 128497607337923767040) := by decide +kernel
private theorem cofactor_8192 : moments 1048575 3799 8192=(23909304, 118339997180, 124088321704133204, 711761546399609037230) := by
  calc
    _ = moments 1048575 3799 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [cofactor_7680,block_cofactor_7680]; rfl
private theorem block_cofactor_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (8192+d))=(1945344, 16433293568, 17231537108370944, 145607971651533466368) := by decide +kernel
private theorem cofactor_8704 : moments 1048575 3799 8704=(25854648, 134773290748, 141319858812504148, 857369518051142503598) := by
  calc
    _ = moments 1048575 3799 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [cofactor_8192,block_cofactor_8192]; rfl
private theorem block_cofactor_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (8704+d))=(1945344, 17429309696, 18275934719788544, 163787799119234788096) := by decide +kernel
private theorem cofactor_9216 : moments 1048575 3799 9216=(27799992, 152202600444, 159595793532292692, 1021157317170377291694) := by
  calc
    _ = moments 1048575 3799 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [cofactor_8704,block_cofactor_8704]; rfl
private theorem block_cofactor_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (9216+d))=(1945344, 18425325824, 19320332331206144, 183037089741027732224) := by decide +kernel
private theorem cofactor_9728 : moments 1048575 3799 9728=(29745336, 170627926268, 178916125863498836, 1204194406911405023918) := by
  calc
    _ = moments 1048575 3799 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [cofactor_9216,block_cofactor_9216]; rfl
private theorem block_cofactor_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (9728+d))=(1945344, 19421341952, 20364729942623744, 203355843516912298752) := by decide +kernel
private theorem cofactor_10240 : moments 1048575 3799 10240=(31690680, 190049268220, 199280855806122580, 1407550250428317322670) := by
  calc
    _ = moments 1048575 3799 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [cofactor_9728,block_cofactor_9728]; rfl
private theorem block_cofactor_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (10240+d))=(1945344, 20417358080, 21409127554041344, 224744060446888487680) := by decide +kernel
private theorem cofactor_10752 : moments 1048575 3799 10752=(33636024, 210466626300, 220689983360163924, 1632294310875205810350) := by
  calc
    _ = moments 1048575 3799 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [cofactor_10240,block_cofactor_10240]; rfl
private theorem block_cofactor_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (10752+d))=(1945344, 21413374208, 22453525165458944, 247201740530956299008) := by decide +kernel
private theorem cofactor_11264 : moments 1048575 3799 11264=(35581368, 231880000508, 243143508525622868, 1879496051406162109358) := by
  calc
    _ = moments 1048575 3799 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [cofactor_10752,block_cofactor_10752]; rfl
private theorem block_cofactor_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (11264+d))=(1945344, 22409390336, 23497922776876544, 270728883769115732736) := by decide +kernel
private theorem cofactor_11776 : moments 1048575 3799 11776=(37526712, 254289390844, 266641431302499412, 2150224935175277842094) := by
  calc
    _ = moments 1048575 3799 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [cofactor_11264,block_cofactor_11264]; rfl
private theorem block_cofactor_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (11776+d))=(1945344, 23405406464, 24542320388294144, 295325490161366788864) := by decide +kernel
private theorem cofactor_12288 : moments 1048575 3799 12288=(39472056, 277694797308, 291183751690793556, 2445550425336644630958) := by
  calc
    _ = moments 1048575 3799 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [cofactor_11776,block_cofactor_11776]; rfl
private theorem block_cofactor_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (12288+d))=(1945344, 24401422592, 25586717999711744, 320991559707709467392) := by decide +kernel
private theorem cofactor_12800 : moments 1048575 3799 12800=(41417400, 302096219900, 316770469690505300, 2766541985044354098350) := by
  calc
    _ = moments 1048575 3799 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [cofactor_12288,block_cofactor_12288]; rfl
private theorem block_cofactor_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (12800+d))=(1945344, 25397438720, 26631115611129344, 347727092408143768320) := by decide +kernel
private theorem cofactor_13312 : moments 1048575 3799 13312=(43362744, 327493658620, 343401585301634644, 3114269077452497866670) := by
  calc
    _ = moments 1048575 3799 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [cofactor_12800,block_cofactor_12800]; rfl
private theorem block_cofactor_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (13312+d))=(1945344, 26393454848, 27675513222546944, 375532088262669691648) := by decide +kernel
private theorem cofactor_13824 : moments 1048575 3799 13824=(45308088, 353887113468, 371077098524181588, 3489801165715167558318) := by
  calc
    _ = moments 1048575 3799 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [cofactor_13312,block_cofactor_13312]; rfl
private theorem block_cofactor_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (13824+d))=(1945344, 27389470976, 28719910833964544, 404406547271287237376) := by decide +kernel
private theorem cofactor_14336 : moments 1048575 3799 14336=(47253432, 381276584444, 399797009358146132, 3894207712986454795694) := by
  calc
    _ = moments 1048575 3799 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [cofactor_13824,block_cofactor_13824]; rfl
private theorem block_cofactor_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (14336+d))=(1945344, 28385487104, 29764308445382144, 434350469433996405504) := by decide +kernel
private theorem cofactor_14848 : moments 1048575 3799 14848=(49198776, 409662071548, 429561317803528276, 4328558182420451201198) := by
  calc
    _ = moments 1048575 3799 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [cofactor_14336,block_cofactor_14336]; rfl
private theorem block_cofactor_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (14848+d))=(1945344, 29381503232, 30808706056799744, 465363854750797196032) := by decide +kernel
private theorem cofactor_15360 : moments 1048575 3799 15360=(51144120, 439043574780, 460370023860328020, 4793922037171248397230) := by
  calc
    _ = moments 1048575 3799 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [cofactor_14848,block_cofactor_14848]; rfl
private theorem block_cofactor_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (15360+d))=(1945344, 30377519360, 31853103668217344, 497446703221689608960) := by decide +kernel
private theorem cofactor_15872 : moments 1048575 3799 15872=(53089464, 469421094140, 492223127528545364, 5291368740392938006190) := by
  calc
    _ = moments 1048575 3799 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [cofactor_15360,block_cofactor_15360]; rfl
private theorem block_cofactor_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (15872+d))=(1945344, 31373535488, 32897501279634944, 530599014846673644288) := by decide +kernel
private theorem cofactor_16384 : moments 1048575 3799 16384=(55034808, 500794629628, 525120628808180308, 5821967755239611650478) := by
  calc
    _ = moments 1048575 3799 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [cofactor_15872,block_cofactor_15872]; rfl
private theorem block_cofactor_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (16384+d))=(1945344, 32369551616, 33941898891052544, 564820789625749302016) := by decide +kernel
private theorem cofactor_16896 : moments 1048575 3799 16896=(56980152, 533164181244, 559062527699232852, 6386788544865360952494) := by
  calc
    _ = moments 1048575 3799 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [cofactor_16384,block_cofactor_16384]; rfl
private theorem block_cofactor_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (16896+d))=(1945344, 33365567744, 34986296502470144, 600112027558916582144) := by decide +kernel
private theorem cofactor_17408 : moments 1048575 3799 17408=(58925496, 566529748988, 594048824201702996, 6986900572424277534638) := by
  calc
    _ = moments 1048575 3799 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [cofactor_16896,block_cofactor_16896]; rfl
private theorem block_cofactor_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (17408+d))=(1945344, 34361583872, 36030694113887744, 636472728646175484672) := by decide +kernel
private theorem cofactor_17920 : moments 1048575 3799 17920=(60870840, 600891332860, 630079518315590740, 7623373301070453019310) := by
  calc
    _ = moments 1048575 3799 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [cofactor_17408,block_cofactor_17408]; rfl
private theorem block_cofactor_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (17920+d))=(1945344, 35357600000, 37075091725305344, 673902892887526009600) := by decide +kernel
private theorem cofactor_18432 : moments 1048575 3799 18432=(62816184, 636248932860, 667154610040896084, 8297276193957979028910) := by
  calc
    _ = moments 1048575 3799 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [cofactor_17920,block_cofactor_17920]; rfl
private theorem block_cofactor_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (18432+d))=(1945344, 36353616128, 38119489336722944, 712402520282968156928) := by decide +kernel
private theorem cofactor_18944 : moments 1048575 3799 18944=(64761528, 672602548988, 705274099377619028, 9009678714240947185838) := by
  calc
    _ = moments 1048575 3799 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [cofactor_18432,block_cofactor_18432]; rfl
private theorem block_cofactor_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (18944+d))=(1945344, 37349632256, 39163886948140544, 751971610832501926656) := by decide +kernel
private theorem cofactor_19456 : moments 1048575 3799 19456=(66706872, 709952181244, 744437986325759572, 9761650325073449112494) := by
  calc
    _ = moments 1048575 3799 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [cofactor_18944,block_cofactor_18944]; rfl
private theorem block_cofactor_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (19456+d))=(1945344, 38345648384, 40208284559558144, 792610164536127318784) := by decide +kernel
private theorem cofactor_19968 : moments 1048575 3799 19968=(68652216, 748297829628, 784646270885317716, 10554260489609576431278) := by
  calc
    _ = moments 1048575 3799 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [cofactor_19456,block_cofactor_19456]; rfl
private theorem block_cofactor_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (19968+d))=(1945344, 39341664512, 41252682170975744, 834318181393844333312) := by decide +kernel
private theorem cofactor_20480 : moments 1048575 3799 20480=(70597560, 787639494140, 825898953056293460, 11388578671003420764590) := by
  calc
    _ = moments 1048575 3799 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [cofactor_19968,block_cofactor_19968]; rfl
private theorem block_cofactor_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (20480+d))=(1945344, 40337680640, 42297079782393344, 877095661405652970240) := by decide +kernel
private theorem cofactor_20992 : moments 1048575 3799 20992=(72542904, 827977174780, 868196032838686804, 12265674332409073734830) := by
  calc
    _ = moments 1048575 3799 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [cofactor_20480,block_cofactor_20480]; rfl
private theorem block_cofactor_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (20992+d))=(1945344, 41333696768, 43341477393810944, 920942604571553229568) := by decide +kernel
private theorem cofactor_21504 : moments 1048575 3799 21504=(74488248, 869310871548, 911537510232497748, 13186616936980626964398) := by
  calc
    _ = moments 1048575 3799 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [cofactor_20992,block_cofactor_20992]; rfl
private theorem block_cofactor_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (21504+d))=(1945344, 42329712896, 44385875005228544, 965859010891545111296) := by decide +kernel
private theorem cofactor_22016 : moments 1048575 3799 22016=(76433592, 911640584444, 955923385237726292, 14152475947872172075694) := by
  calc
    _ = moments 1048575 3799 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [cofactor_21504,block_cofactor_21504]; rfl
private theorem block_cofactor_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (22016+d))=(1945344, 43325729024, 45430272616646144, 1011844880365628615424) := by decide +kernel
private theorem cofactor_22528 : moments 1048575 3799 22528=(78378936, 954966313468, 1001353657854372436, 15164320828237800691118) := by
  calc
    _ = moments 1048575 3799 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [cofactor_22016,block_cofactor_22016]; rfl
private theorem block_cofactor_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (22528+d))=(1945344, 44321745152, 46474670228063744, 1058900212993803741952) := by decide +kernel
private theorem cofactor_23040 : moments 1048575 3799 23040=(80324280, 999288058620, 1047828328082436180, 16223221041231604433070) := by
  calc
    _ = moments 1048575 3799 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [cofactor_22528,block_cofactor_22528]; rfl
private theorem block_cofactor_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (23040+d))=(1945344, 45317761280, 47519067839481344, 1107025008776070490880) := by decide +kernel
private theorem cofactor_23552 : moments 1048575 3799 23552=(82269624, 1044605819900, 1095347395921917524, 17330246050007674923950) := by
  calc
    _ = moments 1048575 3799 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [cofactor_23040,block_cofactor_23040]; rfl
private theorem block_cofactor_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (23552+d))=(1945344, 46313777408, 48563465450898944, 1156219267712428862208) := by decide +kernel
private theorem cofactor_24064 : moments 1048575 3799 24064=(84214968, 1090919597308, 1143910861372816468, 18486465317720103786158) := by
  calc
    _ = moments 1048575 3799 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [cofactor_23552,block_cofactor_23552]; rfl
private theorem block_cofactor_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (24064+d))=(1945344, 47309793536, 49607863062316544, 1206482989802878855936) := by decide +kernel
private theorem cofactor_24576 : moments 1048575 3799 24576=(86160312, 1138229390844, 1193518724435133012, 19692948307522982642094) := by
  calc
    _ = moments 1048575 3799 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [cofactor_24064,block_cofactor_24064]; rfl
private theorem block_cofactor_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (24576+d))=(1945344, 48305809664, 50652260673734144, 1257816175047420472064) := by decide +kernel
private theorem cofactor_25088 : moments 1048575 3799 25088=(88105656, 1186535200508, 1244170985108867156, 20950764482570403114158) := by
  calc
    _ = moments 1048575 3799 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [cofactor_24576,block_cofactor_24576]; rfl
private theorem block_cofactor_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (25088+d))=(1945344, 49301825792, 51696658285151744, 1310218823446053710592) := by decide +kernel
private theorem cofactor_25600 : moments 1048575 3799 25600=(90051000, 1235837026300, 1295867643394018900, 22260983306016456824750) := by
  calc
    _ = moments 1048575 3799 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [cofactor_25088,block_cofactor_25088]; rfl
private theorem block_cofactor_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (25600+d))=(1945344, 50297841920, 52741055896569344, 1363690934998778571520) := by decide +kernel
private theorem cofactor_26112 : moments 1048575 3799 26112=(91996344, 1286134868220, 1348608699290588244, 23624674241015235396270) := by
  calc
    _ = moments 1048575 3799 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [cofactor_25600,block_cofactor_25600]; rfl
private theorem block_cofactor_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (26112+d))=(1945344, 51293858048, 53785453507986944, 1418232509705595054848) := by decide +kernel
private theorem cofactor_26624 : moments 1048575 3799 26624=(93941688, 1337428726268, 1402394152798575188, 25042906750720830451118) := by
  calc
    _ = moments 1048575 3799 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [cofactor_26112,block_cofactor_26112]; rfl
private theorem block_cofactor_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (26624+d))=(1945344, 52289874176, 54829851119404544, 1473843547566503160576) := by decide +kernel
private theorem cofactor_27136 : moments 1048575 3799 27136=(95887032, 1389718600444, 1457224003917979732, 26516750298287333611694) := by
  calc
    _ = moments 1048575 3799 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [cofactor_26624,block_cofactor_26624]; rfl
private theorem block_cofactor_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (27136+d))=(1945344, 53285890304, 55874248730822144, 1530524048581502888704) := by decide +kernel
private theorem cofactor_27648 : moments 1048575 3799 27648=(97832376, 1443004490748, 1513098252648801876, 28047274346868836500398) := by
  calc
    _ = moments 1048575 3799 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [cofactor_27136,block_cofactor_27136]; rfl
private theorem block_cofactor_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (27648+d))=(1945344, 54281906432, 56918646342239744, 1588274012750594239232) := by decide +kernel
private theorem cofactor_28160 : moments 1048575 3799 28160=(99777720, 1497286397180, 1570016898991041620, 29635548359619430739630) := by
  calc
    _ = moments 1048575 3799 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [cofactor_27648,block_cofactor_27648]; rfl
private theorem block_cofactor_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (28160+d))=(1945344, 55277922560, 57963043953657344, 1647093440073777212160) := by decide +kernel
private theorem cofactor_28672 : moments 1048575 3799 28672=(101723064, 1552564319740, 1627979942944698964, 31282641799693207951790) := by
  calc
    _ = moments 1048575 3799 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [cofactor_28160,block_cofactor_28160]; rfl
private theorem block_cofactor_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (28672+d))=(1945344, 56273938688, 59007441565074944, 1706982330551051807488) := by decide +kernel
private theorem cofactor_29184 : moments 1048575 3799 29184=(103668408, 1608838258428, 1686987384509773908, 32989624130244259759278) := by
  calc
    _ = moments 1048575 3799 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [cofactor_28672,block_cofactor_28672]; rfl
private theorem block_cofactor_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (29184+d))=(1945344, 57269954816, 60051839176492544, 1767940684182418025216) := by decide +kernel
private theorem cofactor_29696 : moments 1048575 3799 29696=(105613752, 1666108213244, 1747039223686266452, 34757564814426677784494) := by
  calc
    _ = moments 1048575 3799 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [cofactor_29184,block_cofactor_29184]; rfl
private theorem block_cofactor_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (29696+d))=(1945344, 58265970944, 61096236787910144, 1829968500967875865344) := by decide +kernel
private theorem cofactor_30208 : moments 1048575 3799 30208=(107559096, 1724374184188, 1808135460474176596, 36587533315394553649838) := by
  calc
    _ = moments 1048575 3799 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [cofactor_29696,block_cofactor_29696]; rfl
private theorem block_cofactor_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (30208+d))=(1945344, 59261987072, 62140634399327744, 1893065780907425327872) := by decide +kernel
private theorem cofactor_30720 : moments 1048575 3799 30720=(109504440, 1783636171260, 1870276094873504340, 38480599096301978977710) := by
  calc
    _ = moments 1048575 3799 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [cofactor_30208,block_cofactor_30208]; rfl
private theorem block_cofactor_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (30720+d))=(1945344, 60258003200, 63185032010745344, 1957232524001066412800) := by decide +kernel
private theorem cofactor_31232 : moments 1048575 3799 31232=(111449784, 1843894174460, 1933461126884249684, 40437831620303045390510) := by
  calc
    _ = moments 1048575 3799 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [cofactor_30720,block_cofactor_30720]; rfl
private theorem block_cofactor_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (31232+d))=(1945344, 61254019328, 64229429622162944, 2022468730248799120128) := by decide +kernel
private theorem cofactor_31744 : moments 1048575 3799 31744=(113395128, 1905148193788, 1997690556506412628, 42460300350551844510638) := by
  calc
    _ = moments 1048575 3799 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [cofactor_31232,block_cofactor_31232]; rfl
private theorem block_cofactor_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (31744+d))=(1945344, 62250035456, 65273827233580544, 2088774399650623449856) := by decide +kernel
private theorem cofactor_32256 : moments 1048575 3799 32256=(115340472, 1967398229244, 2062964383739993172, 44549074750202467960494) := by
  calc
    _ = moments 1048575 3799 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [cofactor_31744,block_cofactor_31744]; rfl
private theorem block_cofactor_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (32256+d))=(1945344, 63246051584, 66318224844998144, 2156149532206539401984) := by decide +kernel
private theorem cofactor_32768 : moments 1048575 3799 32768=(117285816, 2030644280828, 2129282608584991316, 46705224282409007362478) := by
  calc
    _ = moments 1048575 3799 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [cofactor_32256,block_cofactor_32256]; rfl
private theorem block_cofactor_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (32768+d))=(1945344, 64242067712, 67362622456415744, 2224594127916546976512) := by decide +kernel
private theorem cofactor_33280 : moments 1048575 3799 33280=(119231160, 2094886348540, 2196645231041407060, 48929818410325554338990) := by
  calc
    _ = moments 1048575 3799 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [cofactor_32768,block_cofactor_32768]; rfl
private theorem block_cofactor_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (33280+d))=(1945344, 65238083840, 68407020067833344, 2294108186780646173440) := by decide +kernel
private theorem cofactor_33792 : moments 1048575 3799 33792=(121176504, 2160124432380, 2265052251109240404, 51223926597106200512430) := by
  calc
    _ = moments 1048575 3799 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [cofactor_33280,block_cofactor_33280]; rfl
private theorem block_cofactor_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (33792+d))=(1945344, 66234099968, 69451417679250944, 2364691708798836992768) := by decide +kernel
private theorem cofactor_34304 : moments 1048575 3799 34304=(123121848, 2226358532348, 2334503668788491348, 53588618305905037505198) := by
  calc
    _ = moments 1048575 3799 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [cofactor_33792,block_cofactor_33792]; rfl
private theorem block_cofactor_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (34304+d))=(1945344, 67230116096, 70495815290668544, 2436344693971119434496) := by decide +kernel
private theorem cofactor_34816 : moments 1048575 3799 34816=(125067192, 2293588648444, 2404999484079159892, 56024962999876156939694) := by
  calc
    _ = moments 1048575 3799 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [cofactor_34304,block_cofactor_34304]; rfl
private theorem block_cofactor_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (34816+d))=(1945344, 68226132224, 71540212902086144, 2509067142297493498624) := by decide +kernel
private theorem cofactor_35328 : moments 1048575 3799 35328=(127012536, 2361814780668, 2476539696981246036, 58534030142173650438318) := by
  calc
    _ = moments 1048575 3799 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [cofactor_34816,block_cofactor_34816]; rfl
private theorem block_cofactor_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (35328+d))=(1945344, 69222148352, 72584610513503744, 2582859053777959185152) := by decide +kernel
private theorem cofactor_35840 : moments 1048575 3799 35840=(128957880, 2431036929020, 2549124307494749780, 61116889195951609623470) := by
  calc
    _ = moments 1048575 3799 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [cofactor_35328,block_cofactor_35328]; rfl
private theorem block_cofactor_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (35840+d))=(1945344, 70218164480, 73629008124921344, 2657720428412516494080) := by decide +kernel
private theorem cofactor_36352 : moments 1048575 3799 36352=(130903224, 2501255093500, 2622753315619671124, 63774609624364126117550) := by
  calc
    _ = moments 1048575 3799 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [cofactor_35840,block_cofactor_35840]; rfl
private theorem block_cofactor_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (36352+d))=(1945344, 71214180608, 74673405736338944, 2733651266201165425408) := by decide +kernel
private theorem cofactor_36864 : moments 1048575 3799 36864=(132848568, 2572469274108, 2697426721356010068, 66508260890565291542958) := by
  calc
    _ = moments 1048575 3799 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [cofactor_36352,block_cofactor_36352]; rfl
private theorem block_cofactor_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (36864+d))=(1945344, 72210196736, 75717803347756544, 2810651567143905979136) := by decide +kernel
private theorem cofactor_37376 : moments 1048575 3799 37376=(134793912, 2644679470844, 2773144524703766612, 69318912457709197522094) := by
  calc
    _ = moments 1048575 3799 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [cofactor_36864,block_cofactor_36864]; rfl
private theorem block_cofactor_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (37376+d))=(1945344, 73206212864, 76762200959174144, 2888721331240738155264) := by decide +kernel
private theorem cofactor_37888 : moments 1048575 3799 37888=(136739256, 2717885683708, 2849906725662940756, 72207633788949935677358) := by
  calc
    _ = moments 1048575 3799 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [cofactor_37376,block_cofactor_37376]; rfl
private theorem block_cofactor_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (37888+d))=(1945344, 74202228992, 77806598570591744, 2967860558491661953792) := by decide +kernel
private theorem cofactor_38400 : moments 1048575 3799 38400=(138684600, 2792087912700, 2927713324233532500, 75175494347441597631150) := by
  calc
    _ = moments 1048575 3799 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [cofactor_37888,block_cofactor_37888]; rfl
private theorem block_cofactor_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3799 (38400+d))=(1945344, 75198245120, 78850996182009344, 3048069248896677374720) := by decide +kernel
private theorem cofactor_38912 : moments 1048575 3799 38912=(140629944, 2867286157820, 3006564320415541844, 78223563596338275005870) := by
  calc
    _ = moments 1048575 3799 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3799 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [cofactor_38400,block_cofactor_38400]; rfl
private theorem block_cofactor_38912 : (∑ d∈Finset.range 484, momentsAt 1048575 3799 (38912+d))=(1838958, 72001642174, 75499118449961008, 2956092381739318002874) := by decide +kernel
theorem cofactor_moments : moments 1048575 3799 39396=(142468902, 2939287799994, 3082063438865502852, 81179655978077593008744) := by
  calc
    _ = moments 1048575 3799 38912 + ∑ d∈Finset.range 484, momentsAt 1048575 3799 (38912+d) := madd _ _ 38912 484
    _ = _ := by rw [cofactor_38912,block_cofactor_38912]; rfl
end ProximityPrize.SubmissionBinaryLower.B6412JointH16Moments
