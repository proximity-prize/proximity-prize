import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412H16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
private theorem madd (w s a b : ℕ) : moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by unfold moments; rw [Finset.sum_range_add]
private theorem block_source_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem source_512 : moments 1048575 3666 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_source_0
private theorem block_source_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem source_1024 : moments 1048575 3666 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3666 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (512+d) := madd _ _ 512 512
    _ = _ := by rw [source_512,block_source_512]; rfl
private theorem block_source_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem source_1536 : moments 1048575 3666 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3666 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [source_1024,block_source_1024]; rfl
private theorem block_source_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem source_2048 : moments 1048575 3666 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3666 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [source_1536,block_source_1536]; rfl
private theorem block_source_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem source_2560 : moments 1048575 3666 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3666 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [source_2048,block_source_2048]; rfl
private theorem block_source_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem source_3072 : moments 1048575 3666 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3666 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [source_2560,block_source_2560]; rfl
private theorem block_source_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (3072+d))=(1704192, 5681883648, 5957878305259776, 19902902044839870336) := by decide +kernel
private theorem source_3584 : moments 1048575 3666 3584=(6424320, 15345559040, 16090961897588480, 43244460099769040000) := by
  calc
    _ = moments 1048575 3666 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [source_3072,block_source_3072]; rfl
private theorem block_source_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (3584+d))=(1873886, 7195553960, 7545074565313875, 29015223736828378980) := by decide +kernel
private theorem source_4096 : moments 1048575 3666 4096=(8298206, 22541113000, 23636036462902355, 72259683836597418980) := by
  calc
    _ = moments 1048575 3666 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [source_3584,block_source_3584]; rfl
private theorem block_source_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (4096+d))=(1877248, 8168844544, 8565642727198464, 37316394705065881344) := by decide +kernel
private theorem source_4608 : moments 1048575 3666 4608=(10175454, 30709957544, 32201679190100819, 109576078541663300324) := by
  calc
    _ = moments 1048575 3666 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [source_4096,block_source_4096]; rfl
private theorem block_source_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (4608+d))=(1877248, 9129995520, 9573481611857664, 46603628128212102912) := by decide +kernel
private theorem source_5120 : moments 1048575 3666 5120=(12052702, 39839953064, 41775160801958483, 156179706669875403236) := by
  calc
    _ = moments 1048575 3666 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [source_4608,block_source_4608]; rfl
private theorem block_source_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (5120+d))=(1877248, 10091146496, 10581320496516864, 56922888569249345280) := by decide +kernel
private theorem source_5632 : moments 1048575 3666 5632=(13929950, 49931099560, 52356481298475347, 213102595239124748516) := by
  calc
    _ = moments 1048575 3666 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [source_5120,block_source_5120]; rfl
private theorem block_source_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (5632+d))=(1877248, 11052297472, 11589159381176064, 68274176028177608448) := by decide +kernel
private theorem source_6144 : moments 1048575 3666 6144=(15807198, 60983397032, 63945640679651411, 281376771267302356964) := by
  calc
    _ = moments 1048575 3666 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [source_5632,block_source_5632]; rfl
private theorem block_source_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (6144+d))=(1877248, 12013448448, 12596998265835264, 80657490504996892416) := by decide +kernel
private theorem source_6656 : moments 1048575 3666 6656=(17684446, 72996845480, 76542638945486675, 362034261772299249380) := by
  calc
    _ = moments 1048575 3666 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [source_6144,block_source_6144]; rfl
private theorem block_source_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (6656+d))=(1877248, 12974599424, 13604837150494464, 94072831999707197184) := by decide +kernel
private theorem source_7168 : moments 1048575 3666 7168=(19561694, 85971444904, 90147476095981139, 456107093772006446564) := by
  calc
    _ = moments 1048575 3666 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [source_6656,block_source_6656]; rfl
private theorem block_source_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (7168+d))=(1877248, 13935750400, 14612676035153664, 108520200512308522752) := by decide +kernel
private theorem source_7680 : moments 1048575 3666 7680=(21438942, 99907195304, 104760152131134803, 564627294284314969316) := by
  calc
    _ = moments 1048575 3666 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [source_7168,block_source_7168]; rfl
private theorem block_source_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (7680+d))=(1877248, 14896901376, 15620514919812864, 123999596042800869120) := by decide +kernel
private theorem source_8192 : moments 1048575 3666 8192=(23316190, 114804096680, 120380667050947667, 688626890327115838436) := by
  calc
    _ = moments 1048575 3666 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [source_7680,block_source_7680]; rfl
private theorem block_source_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (8192+d))=(1877248, 15858052352, 16628353804472064, 140511018591184236288) := by decide +kernel
private theorem source_8704 : moments 1048575 3666 8704=(25193438, 130662149032, 137009020855419731, 829137908918300074724) := by
  calc
    _ = moments 1048575 3666 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [source_8192,block_source_8192]; rfl
private theorem block_source_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (8704+d))=(1877248, 16819203328, 17636192689131264, 158054468157458624256) := by decide +kernel
private theorem source_9216 : moments 1048575 3666 9216=(27070686, 147481352360, 154645213544550995, 987192377075758698980) := by
  calc
    _ = moments 1048575 3666 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [source_8704,block_source_8704]; rfl
private theorem block_source_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (9216+d))=(1877248, 17780354304, 18644031573790464, 176629944741624033024) := by decide +kernel
private theorem source_9728 : moments 1048575 3666 9728=(28947934, 165261706664, 173289245118341459, 1163822321817382732004) := by
  calc
    _ = moments 1048575 3666 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [source_9216,block_source_9216]; rfl
private theorem block_source_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (9728+d))=(1877248, 18741505280, 19651870458449664, 196237448343680462592) := by decide +kernel
private theorem source_10240 : moments 1048575 3666 10240=(30825182, 184003211944, 192941115576791123, 1360059770161063194596) := by
  calc
    _ = moments 1048575 3666 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [source_9728,block_source_9728]; rfl
private theorem block_source_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (10240+d))=(1877248, 19702656256, 20659709343108864, 216876978963627912960) := by decide +kernel
private theorem source_10752 : moments 1048575 3666 10752=(32702430, 203705868200, 213600824919899987, 1576936749124691107556) := by
  calc
    _ = moments 1048575 3666 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [source_10240,block_source_10240]; rfl
private theorem block_source_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (10752+d))=(1877248, 20663807232, 21667548227768064, 238548536601466384128) := by decide +kernel
private theorem source_11264 : moments 1048575 3666 11264=(34579678, 224369675432, 235268373147668051, 1815485285726157491684) := by
  calc
    _ = moments 1048575 3666 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [source_10752,block_source_10752]; rfl
private theorem block_source_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (11264+d))=(1877248, 21624958208, 22675387112427264, 261252121257195876096) := by decide +kernel
private theorem source_11776 : moments 1048575 3666 11776=(36456926, 245994633640, 257943760260095315, 2076737406983353367780) := by
  calc
    _ = moments 1048575 3666 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [source_11264,block_source_11264]; rfl
private theorem block_source_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (11776+d))=(1877248, 22586109184, 23683225997086464, 284987732930816388864) := by decide +kernel
private theorem source_12288 : moments 1048575 3666 12288=(38334174, 268580742824, 281626986257181779, 2361725139914169756644) := by
  calc
    _ = moments 1048575 3666 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [source_11776,block_source_11776]; rfl
private theorem block_source_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (12288+d))=(1877248, 23547260160, 24691064881745664, 309755371622327922432) := by decide +kernel
private theorem source_12800 : moments 1048575 3666 12800=(40211422, 292128002984, 306318051138927443, 2671480511536497679076) := by
  calc
    _ = moments 1048575 3666 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [source_12288,block_source_12288]; rfl
private theorem block_source_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (12800+d))=(1877248, 24508411136, 25698903766404864, 335555037331730476800) := by decide +kernel
private theorem source_13312 : moments 1048575 3666 13312=(42088670, 316636414120, 332016954905332307, 3007035548868228155876) := by
  calc
    _ = moments 1048575 3666 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [source_12800,block_source_12800]; rfl
private theorem block_source_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (13312+d))=(1877248, 25469562112, 26706742651064064, 362386730059024051968) := by decide +kernel
private theorem source_13824 : moments 1048575 3666 13824=(43965918, 342105976232, 358723697556396371, 3369422278927252207844) := by
  calc
    _ = moments 1048575 3666 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [source_13312,block_source_13312]; rfl
private theorem block_source_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (13824+d))=(1877248, 26430713088, 27714581535723264, 390250449804208647936) := by decide +kernel
private theorem source_14336 : moments 1048575 3666 14336=(45843166, 368536689320, 386438279092119635, 3759672728731460855780) := by
  calc
    _ = moments 1048575 3666 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [source_13824,block_source_13824]; rfl
private theorem block_source_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (14336+d))=(1877248, 27391864064, 28722420420382464, 419146196567284264704) := by decide +kernel
private theorem source_14848 : moments 1048575 3666 14848=(47720414, 395928553384, 415160699512502099, 4178818925298745120484) := by
  calc
    _ = moments 1048575 3666 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [source_14336,block_source_14336]; rfl
private theorem block_source_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (14848+d))=(1877248, 28353015040, 29730259305041664, 449073970348250902272) := by decide +kernel
private theorem source_15360 : moments 1048575 3666 15360=(49597662, 424281568424, 444890958817543763, 4627892895646996022756) := by
  calc
    _ = moments 1048575 3666 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [source_14848,block_source_14848]; rfl
private theorem block_source_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (15360+d))=(1877248, 29314166016, 30738098189700864, 480033771147108560640) := by decide +kernel
private theorem source_15872 : moments 1048575 3666 15872=(51474910, 453595734440, 475629057007244627, 5107926666794104583396) := by
  calc
    _ = moments 1048575 3666 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [source_15360,block_source_15360]; rfl
private theorem block_source_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (15872+d))=(1877248, 30275316992, 31745937074360064, 512025598963857239808) := by decide +kernel
private theorem source_16384 : moments 1048575 3666 16384=(53352158, 483871051432, 507374994081604691, 5619952265757961823204) := by
  calc
    _ = moments 1048575 3666 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [source_15872,block_source_15872]; rfl
private theorem block_source_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (16384+d))=(1877248, 31236467968, 32753775959019264, 545049453798496939776) := by decide +kernel
private theorem source_16896 : moments 1048575 3666 16896=(55229406, 515107519400, 540128770040623955, 6165001719556458762980) := by
  calc
    _ = moments 1048575 3666 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [source_16384,block_source_16384]; rfl
private theorem block_source_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (16896+d))=(1877248, 32197618944, 33761614843678464, 579105335651027660544) := by decide +kernel
private theorem source_17408 : moments 1048575 3666 17408=(57106654, 547305138344, 573890384884302419, 6744107055207486423524) := by
  calc
    _ = moments 1048575 3666 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [source_16896,block_source_16896]; rfl
private theorem block_source_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (17408+d))=(1877248, 33158769920, 34769453728337664, 614193244521449402112) := by decide +kernel
private theorem source_17920 : moments 1048575 3666 17920=(58983902, 580463908264, 608659838612640083, 7358300299728935825636) := by
  calc
    _ = moments 1048575 3666 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [source_17408,block_source_17408]; rfl
private theorem block_source_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (17920+d))=(1877248, 34119920896, 35777292612996864, 650313180409762164480) := by decide +kernel
private theorem source_18432 : moments 1048575 3666 18432=(60861150, 614583829160, 644437131225636947, 8008613480138697990116) := by
  calc
    _ = moments 1048575 3666 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [source_17920,block_source_17920]; rfl
private theorem block_source_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (18432+d))=(1877248, 35081071872, 36785131497656064, 687465143315965947648) := by decide +kernel
private theorem source_18944 : moments 1048575 3666 18944=(62738398, 649664901032, 681222262723293011, 8696078623454663937764) := by
  calc
    _ = moments 1048575 3666 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [source_18432,block_source_18432]; rfl
private theorem block_source_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (18944+d))=(1877248, 36042222848, 37792970382315264, 725649133240060751616) := by decide +kernel
private theorem source_19456 : moments 1048575 3666 19456=(64615646, 685707123880, 719015233105608275, 9421727756694724689380) := by
  calc
    _ = moments 1048575 3666 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [source_18944,block_source_18944]; rfl
private theorem block_source_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (19456+d))=(1877248, 37003373824, 38800809266974464, 764865150182046576384) := by decide +kernel
private theorem source_19968 : moments 1048575 3666 19968=(66492894, 722710497704, 757816042372582739, 10186592906876771265764) := by
  calc
    _ = moments 1048575 3666 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [source_19456,block_source_19456]; rfl
private theorem block_source_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (19968+d))=(1877248, 37964524800, 39808648151633664, 805113194141923421952) := by decide +kernel
private theorem source_20480 : moments 1048575 3666 20480=(68370142, 760675022504, 797624690524216403, 10991706101018694687716) := by
  calc
    _ = moments 1048575 3666 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [source_19968,block_source_19968]; rfl
private theorem block_source_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (20480+d))=(1877248, 38925675776, 40816487036292864, 846393265119691288320) := by decide +kernel
private theorem source_20992 : moments 1048575 3666 20992=(70247390, 799600698280, 838441177560509267, 11838099366138385976036) := by
  calc
    _ = moments 1048575 3666 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [source_20480,block_source_20480]; rfl
private theorem block_source_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (20992+d))=(1877248, 39886826752, 41824325920952064, 888705363115350175488) := by decide +kernel
private theorem source_21504 : moments 1048575 3666 21504=(72124638, 839487525032, 880265503481461331, 12726804729253736151524) := by
  calc
    _ = moments 1048575 3666 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [source_20992,block_source_20992]; rfl
private theorem block_source_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (21504+d))=(1877248, 40847977728, 42832164805611264, 932049488128900083456) := by decide +kernel
private theorem source_22016 : moments 1048575 3666 22016=(74001886, 880335502760, 923097668287072595, 13658854217382636234980) := by
  calc
    _ = moments 1048575 3666 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [source_21504,block_source_21504]; rfl
private theorem block_source_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (22016+d))=(1877248, 41809128704, 43840003690270464, 976425640160341012224) := by decide +kernel
private theorem source_22528 : moments 1048575 3666 22528=(75879134, 922144631464, 966937671977343059, 14635279857542977247204) := by
  calc
    _ = moments 1048575 3666 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [source_22016,block_source_22016]; rfl
private theorem block_source_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (22528+d))=(1877248, 42770279680, 44847842574929664, 1021833819209672961792) := by decide +kernel
private theorem source_23040 : moments 1048575 3666 23040=(77756382, 964914911144, 1011785514552272723, 15657113676752650208996) := by
  calc
    _ = moments 1048575 3666 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [source_22528,block_source_22528]; rfl
private theorem block_source_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (23040+d))=(1877248, 43731430656, 45855681459588864, 1068274025276895932160) := by decide +kernel
private theorem source_23552 : moments 1048575 3666 23552=(79633630, 1008646341800, 1057641196011861587, 16725387702029546141156) := by
  calc
    _ = moments 1048575 3666 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [source_23040,block_source_23040]; rfl
private theorem block_source_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (23552+d))=(1877248, 44692581632, 46863520344248064, 1115746258362009923328) := by decide +kernel
private theorem source_24064 : moments 1048575 3666 24064=(81510878, 1053338923432, 1104504716356109651, 17841133960391556064484) := by
  calc
    _ = moments 1048575 3666 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [source_23552,block_source_23552]; rfl
private theorem block_source_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (24064+d))=(1877248, 45653732608, 47871359228907264, 1164250518465014935296) := by decide +kernel
private theorem source_24576 : moments 1048575 3666 24576=(83388126, 1098992656040, 1152376075585016915, 19005384478856570999780) := by
  calc
    _ = moments 1048575 3666 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [source_24064,block_source_24064]; rfl
private theorem block_source_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (24576+d))=(1877248, 46614883584, 48879198113566464, 1213786805585910968064) := by decide +kernel
private theorem source_25088 : moments 1048575 3666 25088=(85265374, 1145607539624, 1201255273698583379, 20219171284442481967844) := by
  calc
    _ = moments 1048575 3666 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [source_24576,block_source_24576]; rfl
private theorem block_source_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (25088+d))=(1877248, 47576034560, 49887036998225664, 1264355119724698021632) := by decide +kernel
private theorem source_25600 : moments 1048575 3666 25600=(87142622, 1193183574184, 1251142310696809043, 21483526404167179989476) := by
  calc
    _ = moments 1048575 3666 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [source_25088,block_source_25088]; rfl
private theorem block_source_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (25600+d))=(1877248, 48537185536, 50894875882884864, 1315955460881376096000) := by decide +kernel
private theorem source_26112 : moments 1048575 3666 26112=(89019870, 1241720759720, 1302037186579693907, 22799481865048556085476) := by
  calc
    _ = moments 1048575 3666 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [source_25600,block_source_25600]; rfl
private theorem block_source_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (26112+d))=(1877248, 49498336512, 51902714767544064, 1368587829055945191168) := by decide +kernel
private theorem source_26624 : moments 1048575 3666 26624=(90897118, 1291219096232, 1353939901347237971, 24168069694104501276644) := by
  calc
    _ = moments 1048575 3666 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [source_26112,block_source_26112]; rfl
private theorem block_source_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (26624+d))=(1877248, 50459487488, 52910553652203264, 1422252224248405307136) := by decide +kernel
private theorem source_27136 : moments 1048575 3666 27136=(92774366, 1341678583720, 1406850454999441235, 25590321918352906583780) := by
  calc
    _ = moments 1048575 3666 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [source_26624,block_source_26624]; rfl
private theorem block_source_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (27136+d))=(1877248, 51420638464, 53918392536862464, 1476948646458756443904) := by decide +kernel
private theorem source_27648 : moments 1048575 3666 27648=(94651614, 1393099222184, 1460768847536303699, 27067270564811663027684) := by
  calc
    _ = moments 1048575 3666 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [source_27136,block_source_27136]; rfl
private theorem block_source_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (27648+d))=(1877248, 52381789440, 54926231421521664, 1532677095686998601472) := by decide +kernel
private theorem source_28160 : moments 1048575 3666 28160=(96528862, 1445481011624, 1515695078957825363, 28599947660498661629156) := by
  calc
    _ = moments 1048575 3666 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [source_27648,block_source_27648]; rfl
private theorem block_source_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (28160+d))=(1877248, 53342940416, 55934070306180864, 1589437571933131779840) := by decide +kernel
private theorem source_28672 : moments 1048575 3666 28672=(98406110, 1498823952040, 1571629149264006227, 30189385232431793408996) := by
  calc
    _ = moments 1048575 3666 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [source_28160,block_source_28160]; rfl
private theorem block_source_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (28672+d))=(1877248, 54304091392, 56941909190840064, 1647230075197155979008) := by decide +kernel
private theorem source_29184 : moments 1048575 3666 29184=(100283358, 1553128043432, 1628571058454846291, 31836615307628949388004) := by
  calc
    _ = moments 1048575 3666 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [source_28672,block_source_28672]; rfl
private theorem block_source_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (29184+d))=(1877248, 55265242368, 57949748075499264, 1706054605479071198976) := by decide +kernel
private theorem source_29696 : moments 1048575 3666 29696=(102160606, 1608393285800, 1686520806530345555, 33542669913108020586980) := by
  calc
    _ = moments 1048575 3666 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [source_29184,block_source_29184]; rfl
private theorem block_source_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (29696+d))=(1877248, 56226393344, 58957586960158464, 1765911162778877439744) := by decide +kernel
private theorem source_30208 : moments 1048575 3666 30208=(104037854, 1664619679144, 1745478393490504019, 35308581075886898026724) := by
  calc
    _ = moments 1048575 3666 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [source_29696,block_source_29696]; rfl
private theorem block_source_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (30208+d))=(1877248, 57187544320, 59965425844817664, 1826799747096574701312) := by decide +kernel
private theorem source_30720 : moments 1048575 3666 30720=(105915102, 1721807223464, 1805443819335321683, 37135380822983472728036) := by
  calc
    _ = moments 1048575 3666 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [source_30208,block_source_30208]; rfl
private theorem block_source_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (30720+d))=(1877248, 58148695296, 60973264729476864, 1888720358432162983680) := by decide +kernel
private theorem source_31232 : moments 1048575 3666 31232=(107792350, 1779955918760, 1866417084064798547, 39024101181415635711716) := by
  calc
    _ = moments 1048575 3666 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [source_30720,block_source_30720]; rfl
private theorem block_source_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (31232+d))=(1877248, 59109846272, 61981103614136064, 1951672996785642286848) := by decide +kernel
private theorem source_31744 : moments 1048575 3666 31744=(109669598, 1839065765032, 1928398187678934611, 40975774178201277998564) := by
  calc
    _ = moments 1048575 3666 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [source_31232,block_source_31232]; rfl
private theorem block_source_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (31744+d))=(1877248, 60070997248, 62988942498795264, 2015657662157012610816) := by decide +kernel
private theorem source_32256 : moments 1048575 3666 32256=(111546846, 1899136762280, 1991387130177729875, 42991431840358290609380) := by
  calc
    _ = moments 1048575 3666 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [source_31744,block_source_31744]; rfl
private theorem block_source_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (32256+d))=(1877248, 61032148224, 63996781383454464, 2080674354546273955584) := by decide +kernel
private theorem source_32768 : moments 1048575 3666 32768=(113424094, 1960168910504, 2055383911561184339, 45072106194904564564964) := by
  calc
    _ = moments 1048575 3666 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [source_32256,block_source_32256]; rfl
private theorem block_source_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (32768+d))=(1877248, 61993299200, 65004620268113664, 2146723073953426321152) := by decide +kernel
private theorem source_33280 : moments 1048575 3666 33280=(115301342, 2022162209704, 2120388531829298003, 47218829268857990886116) := by
  calc
    _ = moments 1048575 3666 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [source_32768,block_source_32768]; rfl
private theorem block_source_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (33280+d))=(1877248, 62954450176, 66012459152772864, 2213803820378469707520) := by decide +kernel
private theorem source_33792 : moments 1048575 3666 33792=(117178590, 2085116659880, 2186400990982070867, 49432633089236460593636) := by
  calc
    _ = moments 1048575 3666 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [source_33280,block_source_33280]; rfl
private theorem block_source_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (33792+d))=(1877248, 63915601152, 67020298037432064, 2281916593821404114688) := by decide +kernel
private theorem source_34304 : moments 1048575 3666 34304=(119055838, 2149032261032, 2253421289019502931, 51714549683057864708324) := by
  calc
    _ = moments 1048575 3666 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [source_33792,block_source_33792]; rfl
private theorem block_source_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (34304+d))=(1877248, 64876752128, 68028136922091264, 2351061394282229542656) := by decide +kernel
private theorem source_34816 : moments 1048575 3666 34816=(120933086, 2213909013160, 2321449425941594195, 54065611077340094250980) := by
  calc
    _ = moments 1048575 3666 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [source_34304,block_source_34304]; rfl
private theorem block_source_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (34816+d))=(1877248, 65837903104, 69035975806750464, 2421238221760945991424) := by decide +kernel
private theorem source_35328 : moments 1048575 3666 35328=(122810334, 2279746916264, 2390485401748344659, 56486849299101040242404) := by
  calc
    _ = moments 1048575 3666 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [source_34816,block_source_34816]; rfl
private theorem block_source_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (35328+d))=(1877248, 66799054080, 70043814691409664, 2492447076257553460992) := by decide +kernel
private theorem source_35840 : moments 1048575 3666 35840=(124687582, 2346545970344, 2460529216439754323, 58979296375358593703396) := by
  calc
    _ = moments 1048575 3666 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [source_35328,block_source_35328]; rfl
private theorem block_source_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (35840+d))=(1877248, 67760205056, 71051653576068864, 2564687957772051951360) := by decide +kernel
private theorem source_36352 : moments 1048575 3666 36352=(126564830, 2414306175400, 2531580870015823187, 61543984333130645654756) := by
  calc
    _ = moments 1048575 3666 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [source_35840,block_source_35840]; rfl
private theorem block_source_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (36352+d))=(1877248, 68721356032, 72059492460728064, 2637960866304441462528) := by decide +kernel
private theorem source_36864 : moments 1048575 3666 36864=(128442078, 2483027531432, 2603640362476551251, 64181945199435087117284) := by
  calc
    _ = moments 1048575 3666 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [source_36352,block_source_36352]; rfl
private theorem block_source_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (36864+d))=(1877248, 69682507008, 73067331345387264, 2712265801854721994496) := by decide +kernel
private theorem source_37376 : moments 1048575 3666 37376=(130319326, 2552710038440, 2676707693821938515, 66894211001289809111780) := by
  calc
    _ = moments 1048575 3666 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [source_36864,block_source_36864]; rfl
private theorem block_source_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (37376+d))=(1877248, 70643657984, 74075170230046464, 2787602764422893547264) := by decide +kernel
private theorem source_37888 : moments 1048575 3666 37888=(132196574, 2623353696424, 2750782864051984979, 69681813765712702659044) := by
  calc
    _ = moments 1048575 3666 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [source_37376,block_source_37376]; rfl
private theorem block_source_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (37888+d))=(1877248, 71604808960, 75083009114705664, 2863971754008956120832) := by decide +kernel
private theorem source_38400 : moments 1048575 3666 38400=(134073822, 2694958505384, 2825865873166690643, 72545785519721658779876) := by
  calc
    _ = moments 1048575 3666 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [source_37888,block_source_37888]; rfl
private theorem block_source_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (38400+d))=(1877248, 72565959936, 76090847999364864, 2941372770612909715200) := by decide +kernel
private theorem source_38912 : moments 1048575 3666 38912=(135951070, 2767524465320, 2901956721166055507, 75487158290334568495076) := by
  calc
    _ = moments 1048575 3666 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [source_38400,block_source_38400]; rfl
private theorem block_source_38912 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (38912+d))=(1877248, 73527110912, 77098686884024064, 3019805814234754330368) := by decide +kernel
private theorem source_39424 : moments 1048575 3666 39424=(137828318, 2841051576232, 2979055408050079571, 78506964104569322825444) := by
  calc
    _ = moments 1048575 3666 38912 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (38912+d) := madd _ _ 38912 512
    _ = _ := by rw [source_38912,block_source_38912]; rfl
private theorem block_source_39424 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (39424+d))=(1877248, 74488261888, 78106525768683264, 3099270884874489966336) := by decide +kernel
private theorem source_39936 : moments 1048575 3666 39936=(139705566, 2915539838120, 3057161933818762835, 81606234989443812791780) := by
  calc
    _ = moments 1048575 3666 39424 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (39424+d) := madd _ _ 39424 512
    _ = _ := by rw [source_39424,block_source_39424]; rfl
private theorem block_source_39936 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (39936+d))=(1877248, 75449412864, 79114364653342464, 3179767982532116623104) := by decide +kernel
private theorem source_40448 : moments 1048575 3666 40448=(141582814, 2990989250984, 3136276298472105299, 84786002971975929414884) := by
  calc
    _ = moments 1048575 3666 39936 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (39936+d) := madd _ _ 39936 512
    _ = _ := by rw [source_39936,block_source_39936]; rfl
private theorem block_source_40448 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (40448+d))=(1877248, 76410563840, 80122203538001664, 3261297107207634300672) := by decide +kernel
private theorem source_40960 : moments 1048575 3666 40960=(143460062, 3067399814824, 3216398502010106963, 88047300079183563715556) := by
  calc
    _ = moments 1048575 3666 40448 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (40448+d) := madd _ _ 40448 512
    _ = _ := by rw [source_40448,block_source_40448]; rfl
private theorem block_source_40960 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (40960+d))=(1877248, 77371714816, 81130042422660864, 3343858258901042999040) := by decide +kernel
private theorem source_41472 : moments 1048575 3666 41472=(145337310, 3144771529640, 3297528544432767827, 91391158338084606714596) := by
  calc
    _ = moments 1048575 3666 40960 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (40960+d) := madd _ _ 40960 512
    _ = _ := by rw [source_40960,block_source_40960]; rfl
private theorem block_source_41472 : (∑ d∈Finset.range 512, momentsAt 1048575 3666 (41472+d))=(1877248, 78332865792, 82137881307320064, 3427451437612342718208) := by decide +kernel
private theorem source_41984 : moments 1048575 3666 41984=(147214558, 3223104395432, 3379666425740087891, 94818609775696949432804) := by
  calc
    _ = moments 1048575 3666 41472 + ∑ d∈Finset.range 512, momentsAt 1048575 3666 (41472+d) := madd _ _ 41472 512
    _ = _ := by rw [source_41472,block_source_41472]; rfl
private theorem block_source_41984 : (∑ d∈Finset.range 339, momentsAt 1048575 3666 (41984+d))=(1242944, 52393818432, 54938845884327825, 2315849652033358628475) := by decide +kernel
theorem source_moments : moments 1048575 3666 42323=(148457502, 3275498213864, 3434605271624415716, 97134459427730308061279) := by
  calc
    _ = moments 1048575 3666 41984 + ∑ d∈Finset.range 339, momentsAt 1048575 3666 (41984+d) := madd _ _ 41984 339
    _ = _ := by rw [source_41984,block_source_41984]; rfl
private theorem block_cofactor_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem cofactor_512 : moments 1048575 3665 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_cofactor_0
private theorem block_cofactor_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem cofactor_1024 : moments 1048575 3665 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3665 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (512+d) := madd _ _ 512 512
    _ = _ := by rw [cofactor_512,block_cofactor_512]; rfl
private theorem block_cofactor_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem cofactor_1536 : moments 1048575 3665 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3665 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [cofactor_1024,block_cofactor_1024]; rfl
private theorem block_cofactor_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem cofactor_2048 : moments 1048575 3665 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3665 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [cofactor_1536,block_cofactor_1536]; rfl
private theorem block_cofactor_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem cofactor_2560 : moments 1048575 3665 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3665 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [cofactor_2048,block_cofactor_2048]; rfl
private theorem block_cofactor_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem cofactor_3072 : moments 1048575 3665 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3665 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [cofactor_2560,block_cofactor_2560]; rfl
private theorem block_cofactor_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (3072+d))=(1704192, 5681883648, 5957878305259776, 19902902044839870336) := by decide +kernel
private theorem cofactor_3584 : moments 1048575 3665 3584=(6424320, 15345559040, 16090961897588480, 43244460099769040000) := by
  calc
    _ = moments 1048575 3665 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [cofactor_3072,block_cofactor_3072]; rfl
private theorem block_cofactor_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (3584+d))=(1873456, 7193885560, 7543325124360040, 29008428958656751180) := by decide +kernel
private theorem cofactor_4096 : moments 1048575 3665 4096=(8297776, 22539444600, 23634287021948520, 72252889058425791180) := by
  calc
    _ = moments 1048575 3665 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [cofactor_3584,block_cofactor_3584]; rfl
private theorem block_cofactor_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (4096+d))=(1876736, 8166616832, 8563306805964800, 37306219383844321280) := by decide +kernel
private theorem cofactor_4608 : moments 1048575 3665 4608=(10174512, 30706061432, 32197593827913320, 109559108442270112460) := by
  calc
    _ = moments 1048575 3665 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [cofactor_4096,block_cofactor_4096]; rfl
private theorem block_cofactor_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (4608+d))=(1876736, 9127505664, 9570870812979200, 46590920085332244480) := by decide +kernel
private theorem cofactor_5120 : moments 1048575 3665 5120=(12051248, 39833567096, 41768464640892520, 156150028527602356940) := by
  calc
    _ = moments 1048575 3665 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [cofactor_4608,block_cofactor_4608]; rfl
private theorem block_cofactor_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (5120+d))=(1876736, 10088394496, 10578434819993600, 56907366330002913280) := by decide +kernel
private theorem cofactor_5632 : moments 1048575 3665 5632=(13927984, 49921961592, 52346899460886120, 213057394857605270220) := by
  calc
    _ = moments 1048575 3665 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [cofactor_5120,block_cofactor_5120]; rfl
private theorem block_cofactor_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (5632+d))=(1876736, 11049283328, 11585998827008000, 68255558117856327680) := by decide +kernel
private theorem cofactor_6144 : moments 1048575 3665 6144=(15804720, 60971244920, 63932898287894120, 281312952975461597900) := by
  calc
    _ = moments 1048575 3665 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [cofactor_5632,block_cofactor_5632]; rfl
private theorem block_cofactor_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (6144+d))=(1876736, 12010172160, 12593562834022400, 80635495448892487680) := by decide +kernel
private theorem cofactor_6656 : moments 1048575 3665 6656=(17681456, 72981417080, 76526461121916520, 361948448424354085580) := by
  calc
    _ = moments 1048575 3665 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [cofactor_6144,block_cofactor_6144]; rfl
private theorem block_cofactor_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (6656+d))=(1876736, 12971060992, 13601126841036800, 94047178323111393280) := by decide +kernel
private theorem cofactor_7168 : moments 1048575 3665 7168=(19558192, 85952478072, 90127587962953320, 455995626747465478860) := by
  calc
    _ = moments 1048575 3665 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [cofactor_6656,block_cofactor_6656]; rfl
private theorem block_cofactor_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (7168+d))=(1876736, 13931949824, 14608690848051200, 108490606740513044480) := by decide +kernel
private theorem cofactor_7680 : moments 1048575 3665 7680=(21434928, 99884427896, 104736278811004520, 564486233487978523340) := by
  calc
    _ = moments 1048575 3665 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [cofactor_7168,block_cofactor_7168]; rfl
private theorem block_cofactor_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (7680+d))=(1876736, 14892838656, 15616254855065600, 123965780701097441280) := by decide +kernel
private theorem cofactor_8192 : moments 1048575 3665 8192=(23311664, 114777266552, 120352533666070120, 688452014189075964620) := by
  calc
    _ = moments 1048575 3665 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [cofactor_7680,block_cofactor_7680]; rfl
private theorem block_cofactor_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (8192+d))=(1876736, 15853727488, 16623818862080000, 140472700204864583680) := by decide +kernel
private theorem cofactor_8704 : moments 1048575 3665 8704=(25188400, 130630994040, 136976352528150120, 828924714393940548300) := by
  calc
    _ = moments 1048575 3665 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [cofactor_8192,block_cofactor_8192]; rfl
private theorem block_cofactor_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (8704+d))=(1876736, 16814616320, 17631382869094400, 158011365251814471680) := by decide +kernel
private theorem cofactor_9216 : moments 1048575 3665 9216=(27065136, 147445610360, 154607735397244520, 986936079645755019980) := by
  calc
    _ = moments 1048575 3665 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [cofactor_8704,block_cofactor_8704]; rfl
private theorem block_cofactor_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (9216+d))=(1876736, 17775505152, 18638946876108800, 176581775841947105280) := by decide +kernel
private theorem cofactor_9728 : moments 1048575 3665 9728=(28941872, 165221115512, 173246682273353320, 1163517855487702125260) := by
  calc
    _ = moments 1048575 3665 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [cofactor_9216,block_cofactor_9216]; rfl
private theorem block_cofactor_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (9728+d))=(1876736, 18736393984, 19646510883123200, 196183931975262484480) := by decide +kernel
private theorem cofactor_10240 : moments 1048575 3665 10240=(30818608, 183957509496, 192893193156476520, 1359701787462964609740) := by
  calc
    _ = moments 1048575 3665 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [cofactor_9728,block_cofactor_9728]; rfl
private theorem block_cofactor_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (10240+d))=(1876736, 19697282816, 20654074890137600, 216817833651760609280) := by decide +kernel
private theorem cofactor_10752 : moments 1048575 3665 10752=(32695344, 203654792312, 213547268046614120, 1576519621114725219020) := by
  calc
    _ = moments 1048575 3665 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [cofactor_10240,block_cofactor_10240]; rfl
private theorem block_cofactor_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (10752+d))=(1876736, 20658171648, 21661638897152000, 238483480871441479680) := by decide +kernel
private theorem cofactor_11264 : moments 1048575 3665 11264=(34572080, 224312963960, 235208906943766120, 1815003101986166698700) := by
  calc
    _ = moments 1048575 3665 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [cofactor_10752,block_cofactor_10752]; rfl
private theorem block_cofactor_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (11264+d))=(1876736, 21619060480, 22669202904166400, 261180873634305095680) := by decide +kernel
private theorem cofactor_11776 : moments 1048575 3665 11776=(36448816, 245932024440, 257878109847932520, 2076183975620471794380) := by
  calc
    _ = moments 1048575 3665 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [cofactor_11264,block_cofactor_11264]; rfl
private theorem block_cofactor_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (11776+d))=(1876736, 22579949312, 23676766911180800, 284910011940351457280) := by decide +kernel
private theorem cofactor_12288 : moments 1048575 3665 12288=(38325552, 268511973752, 281554876759113320, 2361093987560823251660) := by
  calc
    _ = moments 1048575 3665 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [cofactor_11776,block_cofactor_11776]; rfl
private theorem block_cofactor_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (12288+d))=(1876736, 23540838144, 24684330918195200, 309670895789580564480) := by decide +kernel
private theorem cofactor_12800 : moments 1048575 3665 12800=(40202288, 292052811896, 306239207677308520, 2670764883350403816140) := by
  calc
    _ = moments 1048575 3665 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [cofactor_12288,block_cofactor_12288]; rfl
private theorem block_cofactor_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (12800+d))=(1876736, 24501726976, 25691894925209600, 335463525181992417280) := by decide +kernel
private theorem cofactor_13312 : moments 1048575 3665 13312=(42079024, 316554538872, 331931102602518120, 3006228408532396233420) := by
  calc
    _ = moments 1048575 3665 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [cofactor_12800,block_cofactor_12800]; rfl
private theorem block_cofactor_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (13312+d))=(1876736, 25462615808, 26699458932224000, 362287900117587015680) := by decide +kernel
private theorem cofactor_13824 : moments 1048575 3665 13824=(43955760, 342017154680, 358630561534742120, 3368516308649983249100) := by
  calc
    _ = moments 1048575 3665 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [cofactor_13312,block_cofactor_13312]; rfl
private theorem block_cofactor_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (13824+d))=(1876736, 26423504640, 27707022939238400, 390144020596364359680) := by decide +kernel
private theorem cofactor_14336 : moments 1048575 3665 14336=(45832496, 368440659320, 386337584473980520, 3758660329246347608780) := by
  calc
    _ = moments 1048575 3665 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [cofactor_13824,block_cofactor_13824]; rfl
private theorem block_cofactor_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (14336+d))=(1876736, 27384393472, 28714586946252800, 419031886618324449280) := by decide +kernel
private theorem cofactor_14848 : moments 1048575 3665 14848=(47709232, 395825052792, 415052171420233320, 4177692215864672058060) := by
  calc
    _ = moments 1048575 3665 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [cofactor_14336,block_cofactor_14336]; rfl
private theorem block_cofactor_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (14848+d))=(1876736, 28345282304, 29722150953267200, 448951498183467284480) := by decide +kernel
private theorem cofactor_15360 : moments 1048575 3665 15360=(49585968, 424170335096, 444774322373500520, 4626643714048139342540) := by
  calc
    _ = moments 1048575 3665 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [cofactor_14848,block_cofactor_14848]; rfl
private theorem block_cofactor_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (15360+d))=(1876736, 29306171136, 30729714960281600, 479902855291792865280) := by decide +kernel
private theorem cofactor_15872 : moments 1048575 3665 15872=(51462704, 453476506232, 475504037333782120, 5106546569339932207820) := by
  calc
    _ = moments 1048575 3665 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [cofactor_15360,block_cofactor_15360]; rfl
private theorem block_cofactor_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (15872+d))=(1876736, 30267059968, 31737278967296000, 511885957943301191680) := by decide +kernel
private theorem cofactor_16384 : moments 1048575 3665 16384=(53339440, 483743566200, 507241316301078120, 5618432527283233399500) := by
  calc
    _ = moments 1048575 3665 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [cofactor_15872,block_cofactor_15872]; rfl
private theorem block_cofactor_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (16384+d))=(1876736, 31227948800, 32744842974310400, 544900806137992263680) := by decide +kernel
private theorem cofactor_16896 : moments 1048575 3665 16896=(55216176, 514971515000, 539986159275388520, 6163333333421225663180) := by
  calc
    _ = moments 1048575 3665 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [cofactor_16384,block_cofactor_16384]; rfl
private theorem block_cofactor_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (16896+d))=(1876736, 32188837632, 33752406981324800, 578947399875866081280) := by decide +kernel
private theorem cofactor_17408 : moments 1048575 3665 17408=(57092912, 547160352632, 573738566256713320, 6742280733297091744460) := by
  calc
    _ = moments 1048575 3665 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [cofactor_16896,block_cofactor_16896]; rfl
private theorem block_cofactor_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (17408+d))=(1876736, 33149726464, 34759970988339200, 614025739156922644480) := by decide +kernel
private theorem cofactor_17920 : moments 1048575 3665 17920=(58969648, 580310079096, 608498537245052520, 7356306472454014388940) := by
  calc
    _ = moments 1048575 3665 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [cofactor_17408,block_cofactor_17408]; rfl
private theorem block_cofactor_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (17920+d))=(1876736, 34110615296, 35767534995353600, 650135823981161953280) := by decide +kernel
private theorem cofactor_18432 : moments 1048575 3665 18432=(60846384, 614420694392, 644266072240406120, 8006442296435176342220) := by
  calc
    _ = moments 1048575 3665 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [cofactor_17920,block_cofactor_17920]; rfl
private theorem block_cofactor_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (18432+d))=(1876736, 35071504128, 36775099002368000, 687277654348584007680) := by decide +kernel
private theorem cofactor_18944 : moments 1048575 3665 18944=(62723120, 649492198520, 681041171242774120, 8693719950783760349900) := by
  calc
    _ = moments 1048575 3665 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [cofactor_18432,block_cofactor_18432]; rfl
private theorem block_cofactor_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (18944+d))=(1876736, 36032392960, 37782663009382400, 725451230259188807680) := by decide +kernel
private theorem cofactor_19456 : moments 1048575 3665 19456=(64599856, 685524591480, 718823834252156520, 9419171181042949157580) := by
  calc
    _ = moments 1048575 3665 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [cofactor_18944,block_cofactor_18944]; rfl
private theorem block_cofactor_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (19456+d))=(1876736, 36993281792, 38790227016396800, 764656551712976353280) := by decide +kernel
private theorem cofactor_19968 : moments 1048575 3665 19968=(66476592, 722517873272, 757614061268553320, 10183827732755925510860) := by
  calc
    _ = moments 1048575 3665 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [cofactor_19456,block_cofactor_19456]; rfl
private theorem block_cofactor_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (19968+d))=(1876736, 37954170624, 39797791023411200, 804893618709946644480) := by decide +kernel
private theorem cofactor_20480 : moments 1048575 3665 20480=(68353328, 760472043896, 797411852291964520, 10988721351465872155340) := by
  calc
    _ = moments 1048575 3665 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [cofactor_19968,block_cofactor_19968]; rfl
private theorem block_cofactor_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (20480+d))=(1876736, 38915059456, 40805355030425600, 846162431250099681280) := by decide +kernel
private theorem cofactor_20992 : moments 1048575 3665 20992=(70230064, 799387103352, 838217207322390120, 11834883782715971836620) := by
  calc
    _ = moments 1048575 3665 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [cofactor_20480,block_cofactor_20480]; rfl
private theorem block_cofactor_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (20992+d))=(1876736, 39875948288, 41812919037440000, 888462989333435463680) := by decide +kernel
private theorem cofactor_21504 : moments 1048575 3665 21504=(72106800, 839263051640, 880030126359830120, 12723346772049407300300) := by
  calc
    _ = moments 1048575 3665 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [cofactor_20992,block_cofactor_20992]; rfl
private theorem block_cofactor_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (21504+d))=(1876736, 40836837120, 42820483044454400, 931795292959953991680) := by decide +kernel
private theorem cofactor_22016 : moments 1048575 3665 22016=(73983536, 880099888760, 922850609404284520, 13655142065009361291980) := by
  calc
    _ = moments 1048575 3665 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [cofactor_21504,block_cofactor_21504]; rfl
private theorem block_cofactor_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (22016+d))=(1876736, 41797725952, 43828047051468800, 976159342129655265280) := by decide +kernel
private theorem cofactor_22528 : moments 1048575 3665 22528=(75860272, 921897614712, 966678656455753320, 14631301407139016557260) := by
  calc
    _ = moments 1048575 3665 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [cofactor_22016,block_cofactor_22016]; rfl
private theorem block_cofactor_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (22528+d))=(1876736, 42758614784, 44835611058483200, 1021555136842539284480) := by decide +kernel
private theorem cofactor_23040 : moments 1048575 3665 23040=(77737008, 964656229496, 1011514267514236520, 15652856543981555841740) := by
  calc
    _ = moments 1048575 3665 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [cofactor_22528,block_cofactor_22528]; rfl
private theorem block_cofactor_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (23040+d))=(1876736, 43719503616, 45843175065497600, 1067982677098606049280) := by decide +kernel
private theorem cofactor_23552 : moments 1048575 3665 23552=(79613744, 1008375733112, 1057357442579734120, 16720839221080161891020) := by
  calc
    _ = moments 1048575 3665 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [cofactor_23040,block_cofactor_23040]; rfl
private theorem block_cofactor_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (23552+d))=(1876736, 44680392448, 46850739072512000, 1115441962897855559680) := by decide +kernel
private theorem cofactor_24064 : moments 1048575 3665 24064=(81490480, 1053056125560, 1104208181652246120, 17836281183978017450700) := by
  calc
    _ = moments 1048575 3665 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [cofactor_23552,block_cofactor_23552]; rfl
private theorem block_cofactor_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (24064+d))=(1876736, 45641281280, 47858303079526400, 1163932994240287815680) := by decide +kernel
private theorem cofactor_24576 : moments 1048575 3665 24576=(83367216, 1098697406840, 1152066484731772520, 19000214178218305266380) := by
  calc
    _ = moments 1048575 3665 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [cofactor_24064,block_cofactor_24064]; rfl
private theorem block_cofactor_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (24576+d))=(1876736, 46602170112, 48865867086540800, 1213455771125902817280) := by decide +kernel
private theorem cofactor_25088 : moments 1048575 3665 25088=(85243952, 1145299576952, 1200932351818313320, 20213669949344208083660) := by
  calc
    _ = moments 1048575 3665 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [cofactor_24576,block_cofactor_24576]; rfl
private theorem block_cofactor_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (25088+d))=(1876736, 47563058944, 49873431093555200, 1264010293554700564480) := by decide +kernel
private theorem cofactor_25600 : moments 1048575 3665 25600=(87120688, 1192862635896, 1250805782911868520, 21477680242898908648140) := by
  calc
    _ = moments 1048575 3665 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [cofactor_25088,block_cofactor_25088]; rfl
private theorem block_cofactor_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (25600+d))=(1876736, 48523947776, 50880995100569600, 1315596561526681057280) := by decide +kernel
private theorem cofactor_26112 : moments 1048575 3665 26112=(88997424, 1241386583672, 1301686778012438120, 22793276804425589705420) := by
  calc
    _ = moments 1048575 3665 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [cofactor_25600,block_cofactor_25600]; rfl
private theorem block_cofactor_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (26112+d))=(1876736, 49484836608, 51888559107584000, 1368214575041844295680) := by decide +kernel
private theorem cofactor_26624 : moments 1048575 3665 26624=(90874160, 1290871420280, 1353575337120022120, 24161491379467434001100) := by
  calc
    _ = moments 1048575 3665 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [cofactor_26112,block_cofactor_26112]; rfl
private theorem block_cofactor_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (26624+d))=(1876736, 50445725440, 52896123114598400, 1421864334100190279680) := by decide +kernel
private theorem cofactor_27136 : moments 1048575 3665 27136=(92750896, 1341317145720, 1406471460234620520, 25583355713567624280780) := by
  calc
    _ = moments 1048575 3665 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [cofactor_26624,block_cofactor_26624]; rfl
private theorem block_cofactor_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (27136+d))=(1876736, 51406614272, 53903687121612800, 1476545838701719009280) := by decide +kernel
private theorem cofactor_27648 : moments 1048575 3665 27648=(94627632, 1392723759992, 1460375147356233320, 27059901552269343290060) := by
  calc
    _ = moments 1048575 3665 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [cofactor_27136,block_cofactor_27136]; rfl
private theorem block_cofactor_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (27648+d))=(1876736, 52367503104, 54911251128627200, 1532259088846430484480) := by decide +kernel
private theorem cofactor_28160 : moments 1048575 3665 28160=(96504368, 1445091263096, 1515286398484860520, 28592160641115773774540) := by
  calc
    _ = moments 1048575 3665 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [cofactor_27648,block_cofactor_27648]; rfl
private theorem block_cofactor_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (28160+d))=(1876736, 53328391936, 55918815135641600, 1589004084534324705280) := by decide +kernel
private theorem cofactor_28672 : moments 1048575 3665 28672=(98381104, 1498419655032, 1571205213620502120, 30181164725650098479820) := by
  calc
    _ = moments 1048575 3665 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [cofactor_28160,block_cofactor_28160]; rfl
private theorem block_cofactor_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (28672+d))=(1876736, 54289280768, 56926379142656000, 1646780825765401671680) := by decide +kernel
private theorem cofactor_29184 : moments 1048575 3665 29184=(100257840, 1552708935800, 1628131592763158120, 31827945551415500151500) := by
  calc
    _ = moments 1048575 3665 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [cofactor_28672,block_cofactor_28672]; rfl
private theorem block_cofactor_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (29184+d))=(1876736, 55250169600, 57933943149670400, 1705589312539661383680) := by decide +kernel
private theorem cofactor_29696 : moments 1048575 3665 29696=(102134576, 1607959105400, 1686065535912828520, 33533534863955161535180) := by
  calc
    _ = moments 1048575 3665 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [cofactor_29184,block_cofactor_29184]; rfl
private theorem block_cofactor_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (29696+d))=(1876736, 56211058432, 58941507156684800, 1765429544857103841280) := by decide +kernel
private theorem cofactor_30208 : moments 1048575 3665 30208=(104011312, 1664170163832, 1745007043069513320, 35298964408812265376460) := by
  calc
    _ = moments 1048575 3665 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [cofactor_29696,block_cofactor_29696]; rfl
private theorem block_cofactor_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (30208+d))=(1876736, 57171947264, 59949071163699200, 1826301522717729044480) := by decide +kernel
private theorem cofactor_30720 : moments 1048575 3665 30720=(105888048, 1721342111096, 1804956114233212520, 37125265931529994420940) := by
  calc
    _ = moments 1048575 3665 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [cofactor_30208,block_cofactor_30208]; rfl
private theorem block_cofactor_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (30720+d))=(1876736, 58132836096, 60956635170713600, 1888205246121536993280) := by decide +kernel
private theorem cofactor_31232 : moments 1048575 3665 31232=(107764784, 1779474947192, 1865912749403926120, 39013471177651531414220) := by
  calc
    _ = moments 1048575 3665 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [cofactor_30720,block_cofactor_30720]; rfl
private theorem block_cofactor_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (31232+d))=(1876736, 59093724928, 61964199177728000, 1951140715068527687680) := by decide +kernel
private theorem cofactor_31744 : moments 1048575 3665 31744=(109641520, 1838568672120, 1927876948581654120, 40964611892720059101900) := by
  calc
    _ = moments 1048575 3665 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [cofactor_31232,block_cofactor_31232]; rfl
private theorem block_cofactor_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (31744+d))=(1876736, 60054613760, 62971763184742400, 2015107929558701127680) := by decide +kernel
private theorem cofactor_32256 : moments 1048575 3665 32256=(111518256, 1898623285880, 1990848711766396520, 42979719822278760229580) := by
  calc
    _ = moments 1048575 3665 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [cofactor_31744,block_cofactor_31744]; rfl
private theorem block_cofactor_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (32256+d))=(1876736, 61015502592, 63979327191756800, 2080106889592057313280) := by decide +kernel
private theorem cofactor_32768 : moments 1048575 3665 32768=(113394992, 1959638788472, 2054828038958153320, 45059826711870817542860) := by
  calc
    _ = moments 1048575 3665 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [cofactor_32256,block_cofactor_32256]; rfl
private theorem block_cofactor_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (32768+d))=(1876736, 61976391424, 64986891198771200, 2146137595168596244480) := by decide +kernel
private theorem cofactor_33280 : moments 1048575 3665 33280=(115271728, 2021615179896, 2119814930156924520, 47205964307039413787340) := by
  calc
    _ = moments 1048575 3665 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [cofactor_32768,block_cofactor_32768]; rfl
private theorem block_cofactor_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (33280+d))=(1876736, 62937280256, 65994455205785600, 2213200046288317921280) := by decide +kernel
private theorem cofactor_33792 : moments 1048575 3665 33792=(117148464, 2084552460152, 2185809385362710120, 49419164353327731708620) := by
  calc
    _ = moments 1048575 3665 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [cofactor_33280,block_cofactor_33280]; rfl
private theorem block_cofactor_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (33792+d))=(1876736, 63898169088, 67002019212800000, 2281294242951222343680) := by decide +kernel
private theorem cofactor_34304 : moments 1048575 3665 34304=(119025200, 2148450629240, 2252811404575510120, 51700458596278954052300) := by
  calc
    _ = moments 1048575 3665 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [cofactor_33792,block_cofactor_33792]; rfl
private theorem block_cofactor_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (34304+d))=(1876736, 64859057920, 68009583219814400, 2350420185157309511680) := by decide +kernel
private theorem cofactor_34816 : moments 1048575 3665 34816=(120901936, 2213309687160, 2320820987795324520, 54050878781436263563980) := by
  calc
    _ = moments 1048575 3665 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [cofactor_34304,block_cofactor_34304]; rfl
private theorem block_cofactor_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (34816+d))=(1876736, 65819946752, 69017147226828800, 2420577872906579425280) := by decide +kernel
private theorem cofactor_35328 : moments 1048575 3665 35328=(122778672, 2279129633912, 2389838135022153320, 56471456654342842989260) := by
  calc
    _ = moments 1048575 3665 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [cofactor_34816,block_cofactor_34816]; rfl
private theorem block_cofactor_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (35328+d))=(1876736, 66780835584, 70024711233843200, 2491767306199032084480) := by decide +kernel
private theorem cofactor_35840 : moments 1048575 3665 35840=(124655408, 2345910469496, 2459862846255996520, 58963223960541875073740) := by
  calc
    _ = moments 1048575 3665 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [cofactor_35328,block_cofactor_35328]; rfl
private theorem block_cofactor_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (35840+d))=(1876736, 67741724416, 71032275240857600, 2563988485034667489280) := by decide +kernel
private theorem cofactor_36352 : moments 1048575 3665 36352=(126532144, 2413652193912, 2530895121496854120, 61527212445576542563020) := by
  calc
    _ = moments 1048575 3665 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [cofactor_35840,block_cofactor_35840]; rfl
private theorem block_cofactor_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (36352+d))=(1876736, 68702613248, 72039839247872000, 2637241409413485639680) := by decide +kernel
private theorem cofactor_36864 : moments 1048575 3665 36864=(128408880, 2482354807160, 2602934960744726120, 64164453854990028202700) := by
  calc
    _ = moments 1048575 3665 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [cofactor_36352,block_cofactor_36352]; rfl
private theorem block_cofactor_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (36864+d))=(1876736, 69663502080, 73047403254886400, 2711526079335486535680) := by decide +kernel
private theorem cofactor_37376 : moments 1048575 3665 37376=(130285616, 2552018309240, 2675982363999612520, 66875979934325514738380) := by
  calc
    _ = moments 1048575 3665 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [cofactor_36864,block_cofactor_36864]; rfl
private theorem block_cofactor_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (37376+d))=(1876736, 70624390912, 74054967261900800, 2786842494800670177280) := by decide +kernel
private theorem cofactor_37888 : moments 1048575 3665 37888=(132162352, 2622642700152, 2750037331261513320, 69662822429126184915660) := by
  calc
    _ = moments 1048575 3665 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [cofactor_37376,block_cofactor_37376]; rfl
private theorem block_cofactor_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (37888+d))=(1876736, 71585279744, 75062531268915200, 2863190655809036564480) := by decide +kernel
private theorem cofactor_38400 : moments 1048575 3665 38400=(134039088, 2694227979896, 2825099862530428520, 72526013084935221480140) := by
  calc
    _ = moments 1048575 3665 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [cofactor_37888,block_cofactor_37888]; rfl
private theorem block_cofactor_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (38400+d))=(1876736, 72546168576, 76070095275929600, 2940570562360585697280) := by decide +kernel
private theorem cofactor_38912 : moments 1048575 3665 38912=(135915824, 2766774148472, 2901169957806358120, 75466583647295807177420) := by
  calc
    _ = moments 1048575 3665 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [cofactor_38400,block_cofactor_38400]; rfl
private theorem block_cofactor_38912 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (38912+d))=(1876736, 73507057408, 77077659282944000, 3018982214455317575680) := by decide +kernel
private theorem cofactor_39424 : moments 1048575 3665 39424=(137792560, 2840281205880, 2978247617089302120, 78485565861751124753100) := by
  calc
    _ = moments 1048575 3665 38912 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (38912+d) := madd _ _ 38912 512
    _ = _ := by rw [cofactor_38912,block_cofactor_38912]; rfl
private theorem block_cofactor_39424 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (39424+d))=(1876736, 74467946240, 78085223289958400, 3098425612093232199680) := by decide +kernel
private theorem cofactor_39936 : moments 1048575 3665 39936=(139669296, 2914749152120, 3056332840379260520, 81583991473844356952780) := by
  calc
    _ = moments 1048575 3665 39424 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (39424+d) := madd _ _ 39424 512
    _ = _ := by rw [cofactor_39424,block_cofactor_39424]; rfl
private theorem block_cofactor_39936 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (39936+d))=(1876736, 75428835072, 79092787296972800, 3178900755274329569280) := by decide +kernel
private theorem cofactor_40448 : moments 1048575 3665 40448=(141546032, 2990177987192, 3135425627676233320, 84762892229118686522060) := by
  calc
    _ = moments 1048575 3665 39936 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (39936+d) := madd _ _ 39936 512
    _ = _ := by rw [cofactor_39936,block_cofactor_39936]; rfl
private theorem block_cofactor_40448 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (40448+d))=(1876736, 76389723904, 80100351303987200, 3260407643998609684480) := by decide +kernel
private theorem cofactor_40960 : moments 1048575 3665 40960=(143422768, 3066567711096, 3215525978980220520, 88023299873117296206540) := by
  calc
    _ = moments 1048575 3665 40448 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (40448+d) := madd _ _ 40448 512
    _ = _ := by rw [cofactor_40448,block_cofactor_40448]; rfl
private theorem block_cofactor_40960 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (40960+d))=(1876736, 77350612736, 81107915311001600, 3342946278266072545280) := by decide +kernel
private theorem cofactor_41472 : moments 1048575 3665 41472=(145299504, 3143918323832, 3296633894291222120, 91366246151383368751820) := by
  calc
    _ = moments 1048575 3665 40960 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (40960+d) := madd _ _ 40960 512
    _ = _ := by rw [cofactor_40960,block_cofactor_40960]; rfl
private theorem block_cofactor_41472 : (∑ d∈Finset.range 512, momentsAt 1048575 3665 (41472+d))=(1876736, 78311501568, 82115479318016000, 3426516658076718151680) := by decide +kernel
private theorem cofactor_41984 : moments 1048575 3665 41984=(147176240, 3222229825400, 3378749373609238120, 94792762809460086903500) := by
  calc
    _ = moments 1048575 3665 41472 + ∑ d∈Finset.range 512, momentsAt 1048575 3665 (41472+d) := madd _ _ 41472 512
    _ = _ := by rw [cofactor_41472,block_cofactor_41472]; rfl
private theorem block_cofactor_41984 : (∑ d∈Finset.range 334, momentsAt 1048575 3665 (41984+d))=(1224277, 51603887772, 54110544377343325, 2280798438493864819485) := by decide +kernel
theorem cofactor_moments : moments 1048575 3665 42318=(148400517, 3273833713172, 3432859917986581445, 97073561247953951722985) := by
  calc
    _ = moments 1048575 3665 41984 + ∑ d∈Finset.range 334, momentsAt 1048575 3665 (41984+d) := madd _ _ 41984 334
    _ = _ := by rw [cofactor_41984,block_cofactor_41984]; rfl
end ProximityPrize.SubmissionBinaryLower.B6412H16Moments
