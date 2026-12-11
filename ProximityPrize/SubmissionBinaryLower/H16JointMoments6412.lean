import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
private theorem madd (w s a b : ℕ) : moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by unfold moments; rw [Finset.sum_range_add]
private theorem block_source_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem source_512 : moments 1048575 3402 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_source_0
private theorem block_source_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem source_1024 : moments 1048575 3402 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3402 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (512+d) := madd _ _ 512 512
    _ = _ := by rw [source_512,block_source_512]; rfl
private theorem block_source_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem source_1536 : moments 1048575 3402 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3402 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [source_1024,block_source_1024]; rfl
private theorem block_source_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem source_2048 : moments 1048575 3402 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3402 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [source_1536,block_source_1536]; rfl
private theorem block_source_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem source_2560 : moments 1048575 3402 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3402 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [source_2048,block_source_2048]; rfl
private theorem block_source_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem source_3072 : moments 1048575 3402 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3402 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [source_2560,block_source_2560]; rfl
private theorem block_source_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (3072+d))=(1687630, 5623538452, 5896699048712731, 19687345653691924306) := by decide +kernel
private theorem source_3584 : moments 1048575 3402 3584=(6407758, 15287213844, 16029782641041435, 43028903708621093970) := by
  calc
    _ = moments 1048575 3402 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [source_3072,block_source_3072]; rfl
private theorem block_source_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (3584+d))=(1742080, 6688716032, 7013617450411776, 26968688437257278208) := by decide +kernel
private theorem source_4096 : moments 1048575 3402 4096=(8149838, 21975929876, 23043400091453211, 69997592145878372178) := by
  calc
    _ = moments 1048575 3402 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [source_3584,block_source_3584]; rfl
private theorem block_source_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (4096+d))=(1742080, 7580660992, 7948888636843776, 34629493070907544320) := by decide +kernel
private theorem source_4608 : moments 1048575 3402 4608=(9891918, 29556590868, 30992288728296987, 104627085216785916498) := by
  calc
    _ = moments 1048575 3402 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [source_4096,block_source_4096]; rfl
private theorem block_source_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (4608+d))=(1742080, 8472605952, 8884159823275776, 43248015399464178432) := by decide +kernel
private theorem source_5120 : moments 1048575 3402 5120=(11633998, 38029196820, 39876448551572763, 147875100616250094930) := by
  calc
    _ = moments 1048575 3402 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [source_4608,block_source_4608]; rfl
private theorem block_source_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (5120+d))=(1742080, 9364550912, 9819431009707776, 52824255422927180544) := by decide +kernel
private theorem source_5632 : moments 1048575 3402 5632=(13376078, 47393747732, 49695879561280539, 200699356039177275474) := by
  calc
    _ = moments 1048575 3402 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [source_5120,block_source_5120]; rfl
private theorem block_source_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (5632+d))=(1742080, 10256495872, 10754702196139776, 63358213141296550656) := by decide +kernel
private theorem source_6144 : moments 1048575 3402 6144=(15118158, 57650243604, 60450581757420315, 264057569180473826130) := by
  calc
    _ = moments 1048575 3402 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [source_5632,block_source_5632]; rfl
private theorem block_source_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (6144+d))=(1742080, 11148440832, 11689973382571776, 74849888554572288768) := by decide +kernel
private theorem source_6656 : moments 1048575 3402 6656=(16860238, 68798684436, 72140555139992091, 338907457735046114898) := by
  calc
    _ = moments 1048575 3402 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [source_6144,block_source_6144]; rfl
private theorem block_source_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (6656+d))=(1742080, 12040385792, 12625244569003776, 87299281662754394880) := by decide +kernel
private theorem source_7168 : moments 1048575 3402 7168=(18602318, 80839070228, 84765799708995867, 426206739397800509778) := by
  calc
    _ = moments 1048575 3402 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [source_6656,block_source_6656]; rfl
private theorem block_source_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (7168+d))=(1742080, 12932330752, 13560515755435776, 100706392465842868992) := by decide +kernel
private theorem source_7680 : moments 1048575 3402 7680=(20344398, 93771400980, 98326315464431643, 526913131863643378770) := by
  calc
    _ = moments 1048575 3402 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [source_7168,block_source_7168]; rfl
private theorem block_source_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (7680+d))=(1742080, 13824275712, 14495786941867776, 115071220963837711104) := by decide +kernel
private theorem source_8192 : moments 1048575 3402 8192=(22086478, 107595676692, 112822102406299419, 641984352827481089874) := by
  calc
    _ = moments 1048575 3402 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [source_7680,block_source_7680]; rfl
private theorem block_source_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (8192+d))=(1742080, 14716220672, 15431058128299776, 130393767156738921216) := by decide +kernel
private theorem source_8704 : moments 1048575 3402 8704=(23828558, 122311897364, 128253160534599195, 772378119984220011090) := by
  calc
    _ = moments 1048575 3402 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [source_8192,block_source_8192]; rfl
private theorem block_source_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (8704+d))=(1742080, 15608165632, 16366329314731776, 146674031044546499328) := by decide +kernel
private theorem source_9216 : moments 1048575 3402 9216=(25570638, 137920062996, 144619489849330971, 919052151028766510418) := by
  calc
    _ = moments 1048575 3402 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [source_8704,block_source_8704]; rfl
private theorem block_source_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (9216+d))=(1742080, 16500110592, 17301600501163776, 163912012627260445440) := by decide +kernel
private theorem source_9728 : moments 1048575 3402 9728=(27312718, 154420173588, 161921090350494747, 1082964163656026955858) := by
  calc
    _ = moments 1048575 3402 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [source_9216,block_source_9216]; rfl
private theorem block_source_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (9728+d))=(1742080, 17392055552, 18236871687595776, 182107711904880759552) := by decide +kernel
private theorem source_10240 : moments 1048575 3402 10240=(29054798, 171812229140, 180157962038090523, 1265071875560907715410) := by
  calc
    _ = moments 1048575 3402 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [source_9728,block_source_9728]; rfl
private theorem block_source_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (10240+d))=(1742080, 18284000512, 19172142874027776, 201261128877407441664) := by decide +kernel
private theorem source_10752 : moments 1048575 3402 10752=(30796878, 190096229652, 199330104912118299, 1466333004438315157074) := by
  calc
    _ = moments 1048575 3402 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [source_10240,block_source_10240]; rfl
private theorem block_source_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (10752+d))=(1742080, 19175945472, 20107414060459776, 221372263544840491776) := by decide +kernel
private theorem source_11264 : moments 1048575 3402 11264=(32538958, 209272175124, 219437518972578075, 1687705267983155648850) := by
  calc
    _ = moments 1048575 3402 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [source_10752,block_source_10752]; rfl
private theorem block_source_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (11264+d))=(1742080, 20067890432, 21042685246891776, 242441115907179909888) := by decide +kernel
private theorem source_11776 : moments 1048575 3402 11776=(34281038, 229340065556, 240480204219469851, 1930146383890335558738) := by
  calc
    _ = moments 1048575 3402 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [source_11264,block_source_11264]; rfl
private theorem block_source_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (11776+d))=(1742080, 20959835392, 21977956433323776, 264467685964425696000) := by decide +kernel
private theorem source_12288 : moments 1048575 3402 12288=(36023118, 250299900948, 262458160652793627, 2194614069854761254738) := by
  calc
    _ = moments 1048575 3402 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [source_11776,block_source_11776]; rfl
private theorem block_source_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (12288+d))=(1742080, 21851780352, 22913227619755776, 287451973716577850112) := by decide +kernel
private theorem source_12800 : moments 1048575 3402 12800=(37765198, 272151681300, 285371388272549403, 2482066043571339104850) := by
  calc
    _ = moments 1048575 3402 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [source_12288,block_source_12288]; rfl
private theorem block_source_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (12800+d))=(1742080, 22743725312, 23848498806187776, 311393979163636372224) := by decide +kernel
private theorem source_13312 : moments 1048575 3402 13312=(39507278, 294895406612, 309219887078737179, 2793460022734975477074) := by
  calc
    _ = moments 1048575 3402 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [source_12800,block_source_12800]; rfl
private theorem block_source_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (13312+d))=(1742080, 23635670272, 24783769992619776, 336293702305601262336) := by decide +kernel
private theorem source_13824 : moments 1048575 3402 13824=(41249358, 318531076884, 334003657071356955, 3129753725040576739410) := by
  calc
    _ = moments 1048575 3402 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [source_13312,block_source_13312]; rfl
private theorem block_source_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (13824+d))=(1742080, 24527615232, 25719041179051776, 362151143142472520448) := by decide +kernel
private theorem source_14336 : moments 1048575 3402 14336=(42991438, 343058692116, 359722698250408731, 3491904868183049259858) := by
  calc
    _ = moments 1048575 3402 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [source_13824,block_source_13824]; rfl
private theorem block_source_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (14336+d))=(1742080, 25419560192, 26654312365483776, 388966301674250146560) := by decide +kernel
private theorem source_14848 : moments 1048575 3402 14848=(44733518, 368478252308, 386377010615892507, 3880871169857299406418) := by
  calc
    _ = moments 1048575 3402 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [source_14336,block_source_14336]; rfl
private theorem block_source_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (14848+d))=(1742080, 26311505152, 27589583551915776, 416739177900934140672) := by decide +kernel
private theorem source_15360 : moments 1048575 3402 15360=(46475598, 394789757460, 413966594167808283, 4297610347758233547090) := by
  calc
    _ = moments 1048575 3402 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [source_14848,block_source_14848]; rfl
private theorem block_source_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (15360+d))=(1742080, 27203450112, 28524854738347776, 445469771822524502784) := by decide +kernel
private theorem source_15872 : moments 1048575 3402 15872=(48217678, 421993207572, 442491448906156059, 4743080119580758049874) := by
  calc
    _ = moments 1048575 3402 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [source_15360,block_source_15360]; rfl
private theorem block_source_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (15872+d))=(1742080, 28095395072, 29460125924779776, 475158083439021232896) := by decide +kernel
private theorem source_16384 : moments 1048575 3402 16384=(49959758, 450088602644, 471951574830935835, 5218238203019779282770) := by
  calc
    _ = moments 1048575 3402 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [source_15872,block_source_15872]; rfl
private theorem block_source_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (16384+d))=(1742080, 28987340032, 30395397111211776, 505804112750424331008) := by decide +kernel
private theorem source_16896 : moments 1048575 3402 16896=(51701838, 479075942676, 502346971942147611, 5724042315770203613778) := by
  calc
    _ = moments 1048575 3402 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [source_16384,block_source_16384]; rfl
private theorem block_source_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (16896+d))=(1742080, 29879284992, 31330668297643776, 537407859756733797120) := by decide +kernel
private theorem source_17408 : moments 1048575 3402 17408=(53443918, 508955227668, 533677640239791387, 6261450175526937410898) := by
  calc
    _ = moments 1048575 3402 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [source_16896,block_source_16896]; rfl
private theorem block_source_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (17408+d))=(1742080, 30771229952, 32265939484075776, 569969324457949631232) := by decide +kernel
private theorem source_17920 : moments 1048575 3402 17920=(55185998, 539726457620, 565943579723867163, 6831419499984887042130) := by
  calc
    _ = moments 1048575 3402 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [source_17408,block_source_17408]; rfl
private theorem block_source_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (17920+d))=(1742080, 31663174912, 33201210670507776, 603488506854071833344) := by decide +kernel
private theorem source_18432 : moments 1048575 3402 18432=(56928078, 571389632532, 599144790394374939, 7434908006838958875474) := by
  calc
    _ = moments 1048575 3402 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [source_17920,block_source_17920]; rfl
private theorem block_source_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (18432+d))=(1742080, 32555119872, 34136481856939776, 637965406945100403456) := by decide +kernel
private theorem source_18944 : moments 1048575 3402 18944=(58670158, 603944752404, 633281272251314715, 8072873413784059278930) := by
  calc
    _ = moments 1048575 3402 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [source_18432,block_source_18432]; rfl
private theorem block_source_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (18944+d))=(1742080, 33447064832, 35071753043371776, 673400024731035341568) := by decide +kernel
private theorem source_19456 : moments 1048575 3402 19456=(60412238, 637391817236, 668353025294686491, 8746273438515094620498) := by
  calc
    _ = moments 1048575 3402 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [source_18944,block_source_18944]; rfl
private theorem block_source_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (19456+d))=(1742080, 34339009792, 36007024229803776, 709792360211876647680) := by decide +kernel
private theorem source_19968 : moments 1048575 3402 19968=(62154318, 671730827028, 704360049524490267, 9456065798726971268178) := by
  calc
    _ = moments 1048575 3402 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [source_19456,block_source_19456]; rfl
private theorem block_source_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (19968+d))=(1742080, 35230954752, 36942295416235776, 747142413387624321792) := by decide +kernel
private theorem source_20480 : moments 1048575 3402 20480=(63896398, 706961781780, 741302344940726043, 10203208212114595589970) := by
  calc
    _ = moments 1048575 3402 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [source_19968,block_source_19968]; rfl
private theorem block_source_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (20480+d))=(1742080, 36122899712, 37877566602667776, 785450184258278363904) := by decide +kernel
private theorem source_20992 : moments 1048575 3402 20992=(65638478, 743084681492, 779179911543393819, 10988658396372873953874) := by
  calc
    _ = moments 1048575 3402 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [source_20480,block_source_20480]; rfl
private theorem block_source_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (20992+d))=(1742080, 37014844672, 38812837789099776, 824715672823838774016) := by decide +kernel
private theorem source_21504 : moments 1048575 3402 21504=(67380558, 780099526164, 817992749332493595, 11813374069196712727890) := by
  calc
    _ = moments 1048575 3402 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [source_20992,block_source_20992]; rfl
private theorem block_source_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (21504+d))=(1742080, 37906789632, 39748108975531776, 864938879084305552128) := by decide +kernel
private theorem source_22016 : moments 1048575 3402 22016=(69122638, 818006315796, 857740858308025371, 12678312948281018280018) := by
  calc
    _ = moments 1048575 3402 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [source_21504,block_source_21504]; rfl
private theorem block_source_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (22016+d))=(1742080, 38798734592, 40683380161963776, 906119803039678698240) := by decide +kernel
private theorem source_22528 : moments 1048575 3402 22528=(70864718, 856805050388, 898424238469989147, 13584432751320696978258) := by
  calc
    _ = moments 1048575 3402 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [source_22016,block_source_22016]; rfl
private theorem block_source_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (22528+d))=(1742080, 39690679552, 41618651348395776, 948258444689958212352) := by decide +kernel
private theorem source_23040 : moments 1048575 3402 23040=(72606798, 896495729940, 940042889818384923, 14532691196010655190610) := by
  calc
    _ = moments 1048575 3402 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [source_22528,block_source_22528]; rfl
private theorem block_source_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (23040+d))=(1742080, 40582624512, 42553922534827776, 991354804035144094464) := by decide +kernel
private theorem source_23552 : moments 1048575 3402 23552=(74348878, 937078354452, 982596812353212699, 15524046000045799285074) := by
  calc
    _ = moments 1048575 3402 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [source_23040,block_source_23040]; rfl
private theorem block_source_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (23552+d))=(1742080, 41474569472, 43489193721259776, 1035408881075236344576) := by decide +kernel
private theorem source_24064 : moments 1048575 3402 24064=(76090958, 978552923924, 1026086006074472475, 16559454881121035629650) := by
  calc
    _ = moments 1048575 3402 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [source_23552,block_source_23552]; rfl
private theorem block_source_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (24064+d))=(1742080, 42366514432, 44424464907691776, 1080420675810234962688) := by decide +kernel
private theorem source_24576 : moments 1048575 3402 24576=(77833038, 1020919438356, 1070510470982164251, 17639875556931270592338) := by
  calc
    _ = moments 1048575 3402 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [source_24064,block_source_24064]; rfl
private theorem block_source_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (24576+d))=(1742080, 43258459392, 45359736094123776, 1126390188240139948800) := by decide +kernel
private theorem source_25088 : moments 1048575 3402 25088=(79575118, 1064177897748, 1115870207076288027, 18766265745171410541138) := by
  calc
    _ = moments 1048575 3402 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [source_24576,block_source_24576]; rfl
private theorem block_source_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (25088+d))=(1742080, 44150404352, 46295007280555776, 1173317418364951302912) := by decide +kernel
private theorem source_25600 : moments 1048575 3402 25600=(81317198, 1108328302100, 1162165214356843803, 19939583163536361844050) := by
  calc
    _ = moments 1048575 3402 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [source_25088,block_source_25088]; rfl
private theorem block_source_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (25600+d))=(1742080, 45042349312, 47230278466987776, 1221202366184669025024) := by decide +kernel
private theorem source_26112 : moments 1048575 3402 26112=(83059278, 1153370651412, 1209395492823831579, 21160785529721030869074) := by
  calc
    _ = moments 1048575 3402 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [source_25600,block_source_25600]; rfl
private theorem block_source_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (26112+d))=(1742080, 45934294272, 48165549653419776, 1270045031699293115136) := by decide +kernel
private theorem source_26624 : moments 1048575 3402 26624=(84801358, 1199304945684, 1257561042477251355, 22430830561420323984210) := by
  calc
    _ = moments 1048575 3402 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [source_26112,block_source_26112]; rfl
private theorem block_source_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (26624+d))=(1742080, 46826239232, 49100820839851776, 1319845414908823573248) := by decide +kernel
private theorem source_27136 : moments 1048575 3402 27136=(86543438, 1246131184916, 1306661863317103131, 23750675976329147557458) := by
  calc
    _ = moments 1048575 3402 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [source_26624,block_source_26624]; rfl
private theorem block_source_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (27136+d))=(1742080, 47718184192, 50036092026283776, 1370603515813260399360) := by decide +kernel
private theorem source_27648 : moments 1048575 3402 27648=(88285518, 1293849369108, 1356697955343386907, 25121279492142407956818) := by
  calc
    _ = moments 1048575 3402 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [source_27136,block_source_27136]; rfl
private theorem block_source_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (27648+d))=(1742080, 48610129152, 50971363212715776, 1422319334412603593472) := by decide +kernel
private theorem source_28160 : moments 1048575 3402 28160=(90027598, 1342459498260, 1407669318556102683, 26543598826555011550290) := by
  calc
    _ = moments 1048575 3402 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [source_27648,block_source_27648]; rfl
private theorem block_source_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (28160+d))=(1742080, 49502074112, 51906634399147776, 1474992870706853155584) := by decide +kernel
private theorem source_28672 : moments 1048575 3402 28672=(91769678, 1391961572372, 1459575952955250459, 28018591697261864705874) := by
  calc
    _ = moments 1048575 3402 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [source_28160,block_source_28160]; rfl
private theorem block_source_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (28672+d))=(1742080, 50394019072, 52841905585579776, 1528624124696009085696) := by decide +kernel
private theorem source_29184 : moments 1048575 3402 29184=(93511758, 1442355591444, 1512417858540830235, 29547215821957873791570) := by
  calc
    _ = moments 1048575 3402 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [source_28672,block_source_28672]; rfl
private theorem block_source_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (29184+d))=(1742080, 51285964032, 53777176772011776, 1583213096380071383808) := by decide +kernel
private theorem source_29696 : moments 1048575 3402 29696=(95253838, 1493641555476, 1566195035312842011, 31130428918337945175378) := by
  calc
    _ = moments 1048575 3402 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [source_29184,block_source_29184]; rfl
private theorem block_source_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (29696+d))=(1742080, 52177908992, 54712447958443776, 1638759785759040049920) := by decide +kernel
private theorem source_30208 : moments 1048575 3402 30208=(96995918, 1545819464468, 1620907483271285787, 32769188704096985225298) := by
  calc
    _ = moments 1048575 3402 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [source_29696,block_source_29696]; rfl
private theorem block_source_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (30208+d))=(1742080, 53069853952, 55647719144875776, 1695264192832915084032) := by decide +kernel
private theorem source_30720 : moments 1048575 3402 30720=(98737998, 1598889318420, 1676555202416161563, 34464452896929900309330) := by
  calc
    _ = moments 1048575 3402 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [source_30208,block_source_30208]; rfl
private theorem block_source_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (30720+d))=(1742080, 53961798912, 56582990331307776, 1752726317601696486144) := by decide +kernel
private theorem source_31232 : moments 1048575 3402 31232=(100480078, 1652851117332, 1733138192747469339, 36217179214531596795474) := by
  calc
    _ = moments 1048575 3402 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [source_30720,block_source_30720]; rfl
private theorem block_source_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (31232+d))=(1742080, 54853743872, 57518261517739776, 1811146160065384256256) := by decide +kernel
private theorem source_31744 : moments 1048575 3402 31744=(102222158, 1707704861204, 1790656454265209115, 38028325374596981051730) := by
  calc
    _ = moments 1048575 3402 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [source_31232,block_source_31232]; rfl
private theorem block_source_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (31744+d))=(1742080, 55745688832, 58453532704171776, 1870523720223978394368) := by decide +kernel
private theorem source_32256 : moments 1048575 3402 32256=(103964238, 1763450550036, 1849109986969380891, 39898849094820959446098) := by
  calc
    _ = moments 1048575 3402 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [source_31744,block_source_31744]; rfl
private theorem block_source_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (32256+d))=(1742080, 56637633792, 59388803890603776, 1930858998077478900480) := by decide +kernel
private theorem source_32768 : moments 1048575 3402 32768=(105706318, 1820088183828, 1908498790859984667, 41829708092898438346578) := by
  calc
    _ = moments 1048575 3402 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [source_32256,block_source_32256]; rfl
private theorem block_source_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (32768+d))=(1742080, 57529578752, 60324075077035776, 1992151993625885774592) := by decide +kernel
private theorem source_33280 : moments 1048575 3402 33280=(107448398, 1877617762580, 1968822865937020443, 43821860086524324121170) := by
  calc
    _ = moments 1048575 3402 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [source_32768,block_source_32768]; rfl
private theorem block_source_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (33280+d))=(1742080, 58421523712, 61259346263467776, 2054402706869199016704) := by decide +kernel
private theorem source_33792 : moments 1048575 3402 33792=(109190478, 1936039286292, 2030082212200488219, 45876262793393523137874) := by
  calc
    _ = moments 1048575 3402 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [source_33280,block_source_33280]; rfl
private theorem block_source_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (33792+d))=(1742080, 59313468672, 62194617449899776, 2117611137807418626816) := by decide +kernel
private theorem source_34304 : moments 1048575 3402 34304=(110932558, 1995352754964, 2092276829650387995, 47993873931200941764690) := by
  calc
    _ = moments 1048575 3402 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [source_33792,block_source_33792]; rfl
private theorem block_source_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (34304+d))=(1742080, 60205413632, 63129888636331776, 2181777286440544604928) := by decide +kernel
private theorem source_34816 : moments 1048575 3402 34816=(112674638, 2055558168596, 2155406718286719771, 50175651217641486369618) := by
  calc
    _ = moments 1048575 3402 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [source_34304,block_source_34304]; rfl
private theorem block_source_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (34816+d))=(1742080, 61097358592, 64065159822763776, 2246901152768576951040) := by decide +kernel
private theorem source_35328 : moments 1048575 3402 35328=(114416718, 2116655527188, 2219471878109483547, 52422552370410063320658) := by
  calc
    _ = moments 1048575 3402 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [source_34816,block_source_34816]; rfl
private theorem block_source_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (35328+d))=(1742080, 61989303552, 65000431009195776, 2312982736791515665152) := by decide +kernel
private theorem source_35840 : moments 1048575 3402 35840=(116158798, 2178644830740, 2284472309118679323, 54735535107201578985810) := by
  calc
    _ = moments 1048575 3402 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [source_35328,block_source_35328]; rfl
private theorem block_source_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (35840+d))=(1742080, 62881248512, 65935702195627776, 2380022038509360747264) := by decide +kernel
private theorem source_36352 : moments 1048575 3402 36352=(117900878, 2241526079252, 2350408011314307099, 57115557145710939733074) := by
  calc
    _ = moments 1048575 3402 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [source_35840,block_source_35840]; rfl
private theorem block_source_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (36352+d))=(1742080, 63773193472, 66870973382059776, 2448019057922112197376) := by decide +kernel
private theorem source_36864 : moments 1048575 3402 36864=(119642958, 2305299272724, 2417278984696366875, 59563576203633051930450) := by
  calc
    _ = moments 1048575 3402 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [source_36352,block_source_36352]; rfl
private theorem block_source_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (36864+d))=(1742080, 64665138432, 67806244568491776, 2516973795029770015488) := by decide +kernel
private theorem source_37376 : moments 1048575 3402 37376=(121385038, 2369964411156, 2485085229264858651, 62080549998662821945938) := by
  calc
    _ = moments 1048575 3402 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [source_36864,block_source_36864]; rfl
private theorem block_source_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (37376+d))=(1742080, 65557083392, 68741515754923776, 2586886249832334201600) := by decide +kernel
private theorem source_37888 : moments 1048575 3402 37888=(123127118, 2435521494548, 2553826745019782427, 64667436248495156147538) := by
  calc
    _ = moments 1048575 3402 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [source_37376,block_source_37376]; rfl
private theorem block_source_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (37888+d))=(1742080, 66449028352, 69676786941355776, 2657756422329804755712) := by decide +kernel
private theorem source_38400 : moments 1048575 3402 38400=(124869198, 2501970522900, 2623503531961138203, 67325192670824960903250) := by
  calc
    _ = moments 1048575 3402 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [source_37888,block_source_37888]; rfl
private theorem block_source_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3402 (38400+d))=(1742080, 67340973312, 70612058127787776, 2729584312522181677824) := by decide +kernel
private theorem source_38912 : moments 1048575 3402 38912=(126611278, 2569311496212, 2694115590088925979, 70054776983347142581074) := by
  calc
    _ = moments 1048575 3402 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3402 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [source_38400,block_source_38400]; rfl
private theorem block_source_38912 : (∑ d∈Finset.range 404, momentsAt 1048575 3402 (38912+d))=(1374610, 53765808134, 56377479926241042, 2205140161545257376294) := by decide +kernel
theorem source_moments : moments 1048575 3402 39316=(127985888, 2623077304346, 2750493070015167021, 72259917144892399957368) := by
  calc
    _ = moments 1048575 3402 38912 + ∑ d∈Finset.range 404, momentsAt 1048575 3402 (38912+d) := madd _ _ 38912 404
    _ = _ := by rw [source_38912,block_source_38912]; rfl
private theorem block_cofactor_0 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem cofactor_512 : moments 1048575 3401 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_cofactor_0
private theorem block_cofactor_512 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem cofactor_1024 : moments 1048575 3401 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 3401 512 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (512+d) := madd _ _ 512 512
    _ = _ := by rw [cofactor_512,block_cofactor_512]; rfl
private theorem block_cofactor_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem cofactor_1536 : moments 1048575 3401 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 3401 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [cofactor_1024,block_cofactor_1024]; rfl
private theorem block_cofactor_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (1536+d))=(917760, 1655351808, 1735759694397696, 3151646868560838528) := by decide +kernel
private theorem cofactor_2048 : moments 1048575 3401 2048=(2098176, 2863310848, 3002394740786176, 4610177124477173248) := by
  calc
    _ = moments 1048575 3401 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [cofactor_1536,block_cofactor_1536]; rfl
private theorem block_cofactor_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (2048+d))=(1179904, 2729093632, 2861657990627584, 6645872093471539072) := by decide +kernel
private theorem cofactor_2560 : moments 1048575 3401 2560=(3278080, 5592404480, 5864052731413760, 11256049217948712320) := by
  calc
    _ = moments 1048575 3401 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [cofactor_2048,block_cofactor_2048]; rfl
private theorem block_cofactor_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (2560+d))=(1442048, 4071270912, 4269030860914944, 12085508836980457344) := by decide +kernel
private theorem cofactor_3072 : moments 1048575 3401 3072=(4720128, 9663675392, 10133083592328704, 23341558054929169664) := by
  calc
    _ = moments 1048575 3401 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [cofactor_2560,block_cofactor_2560]; rfl
private theorem block_cofactor_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (3072+d))=(1687448, 5622902908, 5896032633782004, 19685018006033631622) := by decide +kernel
private theorem cofactor_3584 : moments 1048575 3401 3584=(6407576, 15286578300, 16029116226110708, 43026576060962801286) := by
  calc
    _ = moments 1048575 3401 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [cofactor_3072,block_cofactor_3072]; rfl
private theorem block_cofactor_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (3584+d))=(1741568, 6686750464, 7011556406687744, 26960764362466831360) := by decide +kernel
private theorem cofactor_4096 : moments 1048575 3401 4096=(8149144, 21973328764, 23040672632798452, 69987340423429632646) := by
  calc
    _ = moments 1048575 3401 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [cofactor_3584,block_cofactor_3584]; rfl
private theorem block_cofactor_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (4096+d))=(1741568, 7578433280, 7946552715474944, 34619317749097868288) := by decide +kernel
private theorem cofactor_4608 : moments 1048575 3401 4608=(9890712, 29551762044, 30987225348273396, 104606658172527500934) := by
  calc
    _ = moments 1048575 3401 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [cofactor_4096,block_cofactor_4096]; rfl
private theorem block_cofactor_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (4608+d))=(1741568, 8470116096, 8881549024262144, 43235307355926998016) := by decide +kernel
private theorem cofactor_5120 : moments 1048575 3401 5120=(11632280, 38021878140, 39868774372535540, 147841965528454498950) := by
  calc
    _ = moments 1048575 3401 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [cofactor_4608,block_cofactor_4608]; rfl
private theorem block_cofactor_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (5120+d))=(1741568, 9361798912, 9816545333049344, 52808733182954220544) := by decide +kernel
private theorem cofactor_5632 : moments 1048575 3401 5632=(13373848, 47383677052, 49685319705584884, 200650698711408719494) := by
  calc
    _ = moments 1048575 3401 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [cofactor_5120,block_cofactor_5120]; rfl
private theorem block_cofactor_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (5632+d))=(1741568, 10253481728, 10751541641836544, 63339595230179535872) := by decide +kernel
private theorem cofactor_6144 : moments 1048575 3401 6144=(15115416, 57637158780, 60436861347421428, 263990293941588255366) := by
  calc
    _ = moments 1048575 3401 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [cofactor_5632,block_cofactor_5632]; rfl
private theorem block_cofactor_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (6144+d))=(1741568, 11145164544, 11686537950623744, 74827893497602944000) := by decide +kernel
private theorem cofactor_6656 : moments 1048575 3401 6656=(16856984, 68782323324, 72123399298045172, 338818187439191199366) := by
  calc
    _ = moments 1048575 3401 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [cofactor_6144,block_cofactor_6144]; rfl
private theorem block_cofactor_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (6656+d))=(1741568, 12036847360, 12621534259410944, 87273627985224444928) := by decide +kernel
private theorem cofactor_7168 : moments 1048575 3401 7168=(18598552, 80819170684, 84744933557456116, 426091815424415644294) := by
  calc
    _ = moments 1048575 3401 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [cofactor_6656,block_cofactor_6656]; rfl
private theorem block_cofactor_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (7168+d))=(1741568, 12928530176, 13556530568198144, 100676798693044038656) := by decide +kernel
private theorem cofactor_7680 : moments 1048575 3401 7680=(20340120, 93747700860, 98301464125654260, 526768614117459682950) := by
  calc
    _ = moments 1048575 3401 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [cofactor_7168,block_cofactor_7168]; rfl
private theorem block_cofactor_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (7680+d))=(1741568, 13820212992, 14491526876985344, 115037405621061725184) := by decide +kernel
private theorem cofactor_8192 : moments 1048575 3401 8192=(22081688, 107567913852, 112792991002639604, 641806019738521408134) := by
  calc
    _ = moments 1048575 3401 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [cofactor_7680,block_cofactor_7680]; rfl
private theorem block_cofactor_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (8192+d))=(1741568, 14711895808, 15426523185772544, 130355448769277504512) := by decide +kernel
private theorem cofactor_8704 : moments 1048575 3401 8704=(23823256, 122279809660, 128219514188412148, 772161468507798912646) := by
  calc
    _ = moments 1048575 3401 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [cofactor_8192,block_cofactor_8192]; rfl
private theorem block_cofactor_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (8704+d))=(1741568, 15603578624, 16361519494559744, 146630928137691376640) := by decide +kernel
private theorem cofactor_9216 : moments 1048575 3401 9216=(25564824, 137883388284, 144581033682971892, 918792396645490289286) := by
  calc
    _ = moments 1048575 3401 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [cofactor_8704,block_cofactor_8704]; rfl
private theorem block_cofactor_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (9216+d))=(1741568, 16495261440, 17296515803346944, 163863843726303341568) := by decide +kernel
private theorem cofactor_9728 : moments 1048575 3401 9728=(27306392, 154378649724, 161877549486318836, 1082656240371793630854) := by
  calc
    _ = moments 1048575 3401 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [cofactor_9216,block_cofactor_9216]; rfl
private theorem block_cofactor_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (9728+d))=(1741568, 17386944256, 18231512112134144, 182054195535113399296) := by decide +kernel
private theorem cofactor_10240 : moments 1048575 3401 10240=(29047960, 171765593980, 180109061598452980, 1264710435906907030150) := by
  calc
    _ = moments 1048575 3401 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [cofactor_9728,block_cofactor_9728]; rfl
private theorem block_cofactor_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (10240+d))=(1741568, 18278627072, 19166508420921344, 201201983564121549824) := by decide +kernel
private theorem cofactor_10752 : moments 1048575 3401 10752=(30789528, 190044221052, 199275570019374324, 1465912419471028579974) := by
  calc
    _ = moments 1048575 3401 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [cofactor_10240,block_cofactor_10240]; rfl
private theorem block_cofactor_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (10752+d))=(1741568, 19170309888, 20101504729708544, 221307207813327793152) := by decide +kernel
private theorem cofactor_11264 : moments 1048575 3401 11264=(32531096, 209214530940, 219377074749082868, 1687219627284356373126) := by
  calc
    _ = moments 1048575 3401 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [cofactor_10752,block_cofactor_10752]; rfl
private theorem block_cofactor_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (11264+d))=(1741568, 20061992704, 21036501038495744, 242369868282732129280) := by decide +kernel
private theorem cofactor_11776 : moments 1048575 3401 11776=(34272664, 229276523644, 240413575787578612, 1929589495567088502406) := by
  calc
    _ = moments 1048575 3401 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [cofactor_11264,block_cofactor_11264]; rfl
private theorem block_cofactor_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (11776+d))=(1741568, 20953675520, 21971497347282944, 264389964972334558208) := by decide +kernel
private theorem cofactor_12288 : moments 1048575 3401 12288=(36014232, 250230199164, 262385073134861556, 2193979460539423060614) := by
  calc
    _ = moments 1048575 3401 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [cofactor_11776,block_cofactor_11776]; rfl
private theorem block_cofactor_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (12288+d))=(1741568, 21845358336, 22906493656070144, 287367497882135079936) := by decide +kernel
private theorem cofactor_12800 : moments 1048575 3401 12800=(37755800, 272075557500, 285291566790931700, 2481346958421558140550) := by
  calc
    _ = moments 1048575 3401 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [cofactor_12288,block_cofactor_12288]; rfl
private theorem block_cofactor_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (12800+d))=(1741568, 22737041152, 23841489964857344, 311302467012133694464) := by decide +kernel
private theorem cofactor_13312 : moments 1048575 3401 13312=(39497368, 294812598652, 309133056755789044, 2792649425433691835014) := by
  calc
    _ = moments 1048575 3401 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [cofactor_12800,block_cofactor_12800]; rfl
private theorem block_cofactor_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (13312+d))=(1741568, 23628723968, 24776486273644544, 336194872362330401792) := by decide +kernel
private theorem cofactor_13824 : moments 1048575 3401 13824=(41238936, 318441322620, 333909543029433588, 3128844297796022236806) := by
  calc
    _ = moments 1048575 3401 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [cofactor_13312,block_cofactor_13312]; rfl
private theorem block_cofactor_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (13824+d))=(1741568, 24520406784, 25711482582431744, 362044713932725201920) := by decide +kernel
private theorem cofactor_14336 : moments 1048575 3401 14336=(42980504, 342961729404, 359621025611865332, 3490889011728747438726) := by
  calc
    _ = moments 1048575 3401 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [cofactor_13824,block_cofactor_13824]; rfl
private theorem block_cofactor_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (14336+d))=(1741568, 25412089600, 26646478891218944, 388851991723318094848) := by decide +kernel
private theorem cofactor_14848 : moments 1048575 3401 14848=(44722072, 368373819004, 386267504503084276, 3879741003452065533574) := by
  calc
    _ = moments 1048575 3401 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [cofactor_14336,block_cofactor_14336]; rfl
private theorem block_cofactor_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (14848+d))=(1741568, 26303772416, 27581475200006144, 416616705734109080576) := by decide +kernel
private theorem cofactor_15360 : moments 1048575 3401 15360=(46463640, 394677591420, 413848979703090420, 4296357709186174614150) := by
  calc
    _ = moments 1048575 3401 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [cofactor_14848,block_cofactor_14848]; rfl
private theorem block_cofactor_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (15360+d))=(1741568, 27195455232, 28516471508793344, 445338855965098159104) := by decide +kernel
private theorem cofactor_15872 : moments 1048575 3401 15872=(48205208, 421873046652, 442365451211883764, 4741696565151272773254) := by
  calc
    _ = moments 1048575 3401 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [cofactor_15360,block_cofactor_15360]; rfl
private theorem block_cofactor_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (15872+d))=(1741568, 28087138048, 29451467817580544, 475018442416285330432) := by decide +kernel
private theorem cofactor_16384 : moments 1048575 3401 16384=(49946776, 449960184700, 471816919029464308, 5216715007567558103686) := by
  calc
    _ = moments 1048575 3401 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [cofactor_15872,block_cofactor_15872]; rfl
private theorem block_cofactor_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (16384+d))=(1741568, 28978820864, 30386464126367744, 505655465087670594560) := by decide +kernel
private theorem cofactor_16896 : moments 1048575 3401 16896=(51688344, 478939005564, 502203383155832052, 5722370472655228698246) := by
  calc
    _ = moments 1048575 3401 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [cofactor_16384,block_cofactor_16384]; rfl
private theorem block_cofactor_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (16896+d))=(1741568, 29870503680, 31321460435154944, 537249923979253951488) := by decide +kernel
private theorem cofactor_17408 : moments 1048575 3401 17408=(53429912, 508809509244, 533524843590986996, 6259620396634482649734) := by
  calc
    _ = moments 1048575 3401 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [cofactor_16896,block_cofactor_16896]; rfl
private theorem block_cofactor_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (17408+d))=(1741568, 30762186496, 32256456743942144, 569801819091035401216) := by decide +kernel
private theorem cofactor_17920 : moments 1048575 3401 17920=(55171480, 539571695740, 565781300334929140, 6829422215725518050950) := by
  calc
    _ = moments 1048575 3401 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [cofactor_17408,block_cofactor_17408]; rfl
private theorem block_cofactor_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (17920+d))=(1741568, 31653869312, 33191453052729344, 603311150423014943744) := by decide +kernel
private theorem cofactor_18432 : moments 1048575 3401 18432=(56913048, 571225565052, 598972753387658484, 7432733366148532994694) := by
  calc
    _ = moments 1048575 3401 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [cofactor_17920,block_cofactor_17920]; rfl
private theorem block_cofactor_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (18432+d))=(1741568, 32545552128, 34126449361516544, 637777917975192579072) := by decide +kernel
private theorem cofactor_18944 : moments 1048575 3401 18944=(58654616, 603771117180, 633099202749175028, 8070511284123725573766) := by
  calc
    _ = moments 1048575 3401 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [cofactor_18432,block_cofactor_18432]; rfl
private theorem block_cofactor_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (18944+d))=(1741568, 33437234944, 35061445670303744, 673202121747568307200) := by decide +kernel
private theorem cofactor_19456 : moments 1048575 3401 19456=(60396184, 637208352124, 668160648419478772, 8743713405871293880966) := by
  calc
    _ = moments 1048575 3401 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [cofactor_18944,block_cofactor_18944]; rfl
private theorem block_cofactor_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (19456+d))=(1741568, 34328917760, 35996441979090944, 709583761740142128128) := by decide +kernel
private theorem cofactor_19968 : moments 1048575 3401 19968=(62137752, 671537269884, 704157090398569716, 9453297167611436009094) := by
  calc
    _ = moments 1048575 3401 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [cofactor_19456,block_cofactor_19456]; rfl
private theorem block_cofactor_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (19968+d))=(1741568, 35220600576, 36931438287878144, 746922837952914041856) := by decide +kernel
private theorem cofactor_20480 : moments 1048575 3401 20480=(63879320, 706757870460, 741088528686447860, 10200220005564350050950) := by
  calc
    _ = moments 1048575 3401 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [cofactor_19968,block_cofactor_19968]; rfl
private theorem block_cofactor_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (20480+d))=(1741568, 36112283392, 37866434596665344, 785219350385884048384) := by decide +kernel
private theorem cofactor_20992 : moments 1048575 3401 20992=(65620888, 742870153852, 778954963283113204, 10985439355950234099334) := by
  calc
    _ = moments 1048575 3401 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [cofactor_20480,block_cofactor_20480]; rfl
private theorem block_cofactor_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (20992+d))=(1741568, 37003966208, 38801430905452544, 824473299039052147712) := by decide +kernel
private theorem cofactor_21504 : moments 1048575 3401 21504=(67362456, 779874120060, 817756394188565748, 11809912654989286247046) := by
  calc
    _ = moments 1048575 3401 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [cofactor_20992,block_cofactor_20992]; rfl
private theorem block_cofactor_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (21504+d))=(1741568, 37895649024, 39736427214239744, 864684683912418339840) := by decide +kernel
private theorem cofactor_22016 : moments 1048575 3401 22016=(69104024, 817769769084, 857492821402805492, 12674597338901704586886) := by
  calc
    _ = moments 1048575 3401 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [cofactor_21504,block_cofactor_21504]; rfl
private theorem block_cofactor_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (22016+d))=(1741568, 38787331840, 40671423523026944, 905853505005982624768) := by decide +kernel
private theorem cofactor_22528 : moments 1048575 3401 22528=(70845592, 856557100924, 898164244925832436, 13580450843907687211654) := by
  calc
    _ = moments 1048575 3401 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [cofactor_22016,block_cofactor_22016]; rfl
private theorem block_cofactor_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (22528+d))=(1741568, 39679014656, 41606419831814144, 947979762319745002496) := by decide +kernel
private theorem cofactor_23040 : moments 1048575 3401 23040=(72587160, 896236115580, 939770664757646580, 14528430606227432214150) := by
  calc
    _ = moments 1048575 3401 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [cofactor_22528,block_cofactor_22528]; rfl
private theorem block_cofactor_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (23040+d))=(1741568, 40570697472, 42541416140601344, 991063455853705473024) := by decide +kernel
private theorem cofactor_23552 : moments 1048575 3401 23552=(74328728, 936806813052, 982312080898247924, 15519494062081137687174) := by
  calc
    _ = moments 1048575 3401 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [cofactor_23040,block_cofactor_23040]; rfl
private theorem block_cofactor_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (23552+d))=(1741568, 41462380288, 43476412449388544, 1035104585607864036352) := by decide +kernel
private theorem cofactor_24064 : moments 1048575 3401 24064=(76070296, 978269193340, 1025788493347636468, 16554598647689001723526) := by
  calc
    _ = moments 1048575 3401 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [cofactor_23552,block_cofactor_23552]; rfl
private theorem block_cofactor_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (24064+d))=(1741568, 42354063104, 44411408758175744, 1080103151582220692480) := by decide +kernel
private theorem cofactor_24576 : moments 1048575 3401 24576=(77811864, 1020623256444, 1070199902105812212, 17634701799271222416006) := by
  calc
    _ = moments 1048575 3401 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [cofactor_24064,block_cofactor_24064]; rfl
private theorem block_cofactor_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (24576+d))=(1741568, 43245745920, 45346405066962944, 1126059153776775441408) := by decide +kernel
private theorem cofactor_25088 : moments 1048575 3401 25088=(79553432, 1063869002364, 1115546307172775156, 18760760953047997857414) := by
  calc
    _ = moments 1048575 3401 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [cofactor_24576,block_cofactor_24576]; rfl
private theorem block_cofactor_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (25088+d))=(1741568, 44137428736, 46281401375750144, 1172972592191528283136) := by decide +kernel
private theorem cofactor_25600 : moments 1048575 3401 25600=(81295000, 1108006431100, 1161827708548525300, 19933733545239526140550) := by
  calc
    _ = moments 1048575 3401 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [cofactor_25088,block_cofactor_25088]; rfl
private theorem block_cofactor_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (25600+d))=(1741568, 45029111552, 47216397684537344, 1220843466826479217664) := by decide +kernel
private theorem cofactor_26112 : moments 1048575 3401 26112=(83036568, 1153035542652, 1209044106233062644, 21154577012066005358214) := by
  calc
    _ = moments 1048575 3401 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [cofactor_25600,block_cofactor_25600]; rfl
private theorem block_cofactor_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (26112+d))=(1741568, 45920794368, 48151393993324544, 1269671777681628244992) := by decide +kernel
private theorem cofactor_26624 : moments 1048575 3401 26624=(84778136, 1198956337020, 1257195500226387188, 22424248789747633603206) := by
  calc
    _ = moments 1048575 3401 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [cofactor_26112,block_cofactor_26112]; rfl
private theorem block_cofactor_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (26624+d))=(1741568, 46812477184, 49086390302111744, 1319457524756975365120) := by decide +kernel
private theorem cofactor_27136 : moments 1048575 3401 27136=(86519704, 1245768814204, 1306281890528498932, 23743706314504608968326) := by
  calc
    _ = moments 1048575 3401 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [cofactor_26624,block_cofactor_26624]; rfl
private theorem block_cofactor_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (27136+d))=(1741568, 47704160000, 50021386610898944, 1370200708052520578048) := by decide +kernel
private theorem cofactor_27648 : moments 1048575 3401 27648=(88261272, 1293472974204, 1356303277139397876, 25113907022557129546374) := by
  calc
    _ = moments 1048575 3401 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [cofactor_27136,block_cofactor_27136]; rfl
private theorem block_cofactor_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (27648+d))=(1741568, 48595842816, 50956382919686144, 1421901327568263883776) := by decide +kernel
private theorem cofactor_28160 : moments 1048575 3401 28160=(90002840, 1342068817020, 1407259660059084020, 26535808350125393430150) := by
  calc
    _ = moments 1048575 3401 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [cofactor_27648,block_cofactor_27648]; rfl
private theorem block_cofactor_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (28160+d))=(1741568, 49487525632, 51891379228473344, 1474559383304205282304) := by decide +kernel
private theorem cofactor_28672 : moments 1048575 3401 28672=(91744408, 1391556342652, 1459151039287557364, 28010367733429598712454) := by
  calc
    _ = moments 1048575 3401 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [cofactor_28160,block_cofactor_28160]; rfl
private theorem block_cofactor_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (28672+d))=(1741568, 50379208448, 52826375537260544, 1528174875260344773632) := by decide +kernel
private theorem cofactor_29184 : moments 1048575 3401 29184=(93485976, 1441935551100, 1511977414824817908, 29538542608689943486086) := by
  calc
    _ = moments 1048575 3401 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [cofactor_28672,block_cofactor_28672]; rfl
private theorem block_cofactor_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (29184+d))=(1741568, 51270891264, 53761371846047744, 1582747803436682357760) := by decide +kernel
private theorem cofactor_29696 : moments 1048575 3401 29696=(95227544, 1493206442364, 1565738786670865652, 31121290412126625843846) := by
  calc
    _ = moments 1048575 3401 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [cofactor_29184,block_cofactor_29184]; rfl
private theorem block_cofactor_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (29696+d))=(1741568, 52162574080, 54696368154834944, 1638278167833218034688) := by decide +kernel
private theorem cofactor_30208 : moments 1048575 3401 30208=(96969112, 1545369016444, 1620435154825700596, 32759568579959843878534) := by
  calc
    _ = moments 1048575 3401 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [cofactor_29696,block_cofactor_29696]; rfl
private theorem block_cofactor_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (30208+d))=(1741568, 53054256896, 55631364463622144, 1694765968449951804416) := by decide +kernel
private theorem cofactor_30720 : moments 1048575 3401 30720=(98710680, 1598423273340, 1676066519289322740, 34454334548409795682950) := by
  calc
    _ = moments 1048575 3401 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [cofactor_30208,block_cofactor_30208]; rfl
private theorem block_cofactor_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (30720+d))=(1741568, 53945939712, 56566360772409344, 1752211205286883666944) := by decide +kernel
private theorem cofactor_31232 : moments 1048575 3401 31232=(100452248, 1652369213052, 1732632880061732084, 36206545753696679349894) := by
  calc
    _ = moments 1048575 3401 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [cofactor_30720,block_cofactor_30720]; rfl
private theorem block_cofactor_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (31232+d))=(1741568, 54837622528, 57501357081196544, 1810613878344013622272) := by decide +kernel
private theorem cofactor_31744 : moments 1048575 3401 31744=(102193816, 1707206835580, 1790134237142928628, 38017159632040692972166) := by
  calc
    _ = moments 1048575 3401 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [cofactor_31232,block_cofactor_31232]; rfl
private theorem block_cofactor_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (31744+d))=(1741568, 55729305344, 58436353389983744, 1869973987621341670400) := by decide +kernel
private theorem cofactor_32256 : moments 1048575 3401 32256=(103935384, 1762936140924, 1848570590532912372, 39887133619662034642566) := by
  calc
    _ = moments 1048575 3401 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [cofactor_31744,block_cofactor_31744]; rfl
private theorem block_cofactor_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (32256+d))=(1741568, 56620988160, 59371349698770944, 1930291533118867811328) := by decide +kernel
private theorem cofactor_32768 : moments 1048575 3401 32768=(105676952, 1819557129084, 1907941940231683316, 41817425152780902453894) := by
  calc
    _ = moments 1048575 3401 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [cofactor_32256,block_cofactor_32256]; rfl
private theorem block_cofactor_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (32768+d))=(1741568, 57512670976, 60306346007558144, 1991566514836592045056) := by decide +kernel
private theorem cofactor_33280 : moments 1048575 3401 33280=(107418520, 1877069800060, 1968248286239241460, 43808991667617494498950) := by
  calc
    _ = moments 1048575 3401 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [cofactor_32768,block_cofactor_32768]; rfl
private theorem block_cofactor_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (33280+d))=(1741568, 58404353792, 61241342316345344, 2053798932774514371584) := by decide +kernel
private theorem cofactor_33792 : moments 1048575 3401 33792=(109160088, 1935474153852, 2029489628555586804, 45862790600392008870534) := by
  calc
    _ = moments 1048575 3401 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [cofactor_33280,block_cofactor_33280]; rfl
private theorem block_cofactor_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (33792+d))=(1741568, 59296036608, 62176338625132544, 2116988786932634790912) := by decide +kernel
private theorem cofactor_34304 : moments 1048575 3401 34304=(110901656, 1994770190460, 2091665967180719348, 47979779387324643661446) := by
  calc
    _ = moments 1048575 3401 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [cofactor_33792,block_cofactor_33792]; rfl
private theorem block_cofactor_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (34304+d))=(1741568, 60187719424, 63111334933919744, 2181136077310953303040) := by decide +kernel
private theorem cofactor_34816 : moments 1048575 3401 34816=(112643224, 2054957909884, 2154777302114639092, 50160915464635596964486) := by
  calc
    _ = moments 1048575 3401 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [cofactor_34304,block_cofactor_34304]; rfl
private theorem block_cofactor_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (34816+d))=(1741568, 61079402240, 64046331242706944, 2246240803909469907968) := by decide +kernel
private theorem cofactor_35328 : moments 1048575 3401 35328=(114384792, 2116037312124, 2218823633357346036, 52407156268545066872454) := by
  calc
    _ = moments 1048575 3401 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [cofactor_34816,block_cofactor_34816]; rfl
private theorem block_cofactor_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (35328+d))=(1741568, 61971085056, 64981327551494144, 2312302966728184605696) := by decide +kernel
private theorem cofactor_35840 : moments 1048575 3401 35840=(116126360, 2178008397180, 2283804960908840180, 54719459235273251478150) := by
  calc
    _ = moments 1048575 3401 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [cofactor_35328,block_cofactor_35328]; rfl
private theorem block_cofactor_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (35840+d))=(1741568, 62862767872, 65916323860281344, 2379322565767097396224) := by decide +kernel
private theorem cofactor_36352 : moments 1048575 3401 36352=(117867928, 2240871165052, 2349721284769121524, 57098781801040348874374) := by
  calc
    _ = moments 1048575 3401 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [cofactor_35840,block_cofactor_35840]; rfl
private theorem block_cofactor_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (36352+d))=(1741568, 63754450688, 66851320169068544, 2447299601026208279552) := by decide +kernel
private theorem cofactor_36864 : moments 1048575 3401 36864=(119609496, 2304625615740, 2416572604938190068, 59546081402066557153926) := by
  calc
    _ = moments 1048575 3401 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [cofactor_36352,block_cofactor_36352]; rfl
private theorem block_cofactor_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (36864+d))=(1741568, 64646133504, 67786316477855744, 2516234072505517255680) := by decide +kernel
private theorem cofactor_37376 : moments 1048575 3401 37376=(121351064, 2369271749244, 2484358921416045812, 62062315474572074409606) := by
  calc
    _ = moments 1048575 3401 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [cofactor_36864,block_cofactor_36864]; rfl
private theorem block_cofactor_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (37376+d))=(1741568, 65537816320, 68721312786642944, 2586125980205024324608) := by decide +kernel
private theorem cofactor_37888 : moments 1048575 3401 37888=(123092632, 2434809565564, 2553080234202688756, 64648441454777098734214) := by
  calc
    _ = moments 1048575 3401 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [cofactor_37376,block_cofactor_37376]; rfl
private theorem block_cofactor_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (37888+d))=(1741568, 66429499136, 69656309095430144, 2656975324124729486336) := by decide +kernel
private theorem cofactor_38400 : moments 1048575 3401 38400=(124834200, 2501239064700, 2622736543298118900, 67305416778901828220550) := by
  calc
    _ = moments 1048575 3401 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [cofactor_37888,block_cofactor_37888]; rfl
private theorem block_cofactor_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 3401 (38400+d))=(1741568, 67321181952, 70591305404217344, 2728782104264632740864) := by decide +kernel
private theorem cofactor_38912 : moments 1048575 3401 38912=(126575768, 2568560246652, 2693327848702336244, 70034198883166460961414) := by
  calc
    _ = moments 1048575 3401 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 3401 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [cofactor_38400,block_cofactor_38400]; rfl
private theorem block_cofactor_38912 : (∑ d∈Finset.range 399, momentsAt 1048575 3401 (38912+d))=(1357198, 53081370978, 55659796265681251, 2176929171843460122861) := by decide +kernel
theorem cofactor_moments : moments 1048575 3401 39311=(127932966, 2621641617630, 2748987644968017495, 72211128055009921084275) := by
  calc
    _ = moments 1048575 3401 38912 + ∑ d∈Finset.range 399, momentsAt 1048575 3401 (38912+d) := madd _ _ 38912 399
    _ = _ := by rw [cofactor_38912,block_cofactor_38912]; rfl
end ProximityPrize.SubmissionBinaryLower.B6412JointH16Moments
