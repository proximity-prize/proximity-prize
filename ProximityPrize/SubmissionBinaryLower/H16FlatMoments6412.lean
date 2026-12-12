import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412FlatH16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000
private theorem madd (w s a b : ℕ) : moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by unfold moments; rw [Finset.sum_range_add]
private theorem block_source_0 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem source_512 : moments 1048575 1801 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_source_0
private theorem block_source_512 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem source_1024 : moments 1048575 1801 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 1801 512 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (512+d) := madd _ _ 512 512
    _ = _ := by rw [source_512,block_source_512]; rfl
private theorem block_source_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem source_1536 : moments 1048575 1801 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 1801 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [source_1024,block_source_1024]; rfl
private theorem block_source_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (1536+d))=(887256, 1595406364, 1672902457904596, 3028013518609976854) := by decide +kernel
private theorem source_2048 : moments 1048575 1801 2048=(2067672, 2803365404, 2939537504293076, 4486543774526311574) := by
  calc
    _ = moments 1048575 1801 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [source_1536,block_source_1536]; rfl
private theorem block_source_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (2048+d))=(922368, 2124674816, 2227880064825344, 5153050153187429376) := by decide +kernel
private theorem source_2560 : moments 1048575 1801 2560=(2990040, 4928040220, 5167417569118420, 9639593927713740950) := by
  calc
    _ = moments 1048575 1801 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [source_2048,block_source_2048]; rfl
private theorem block_source_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (2560+d))=(922368, 2596927232, 2723072141932544, 7687938108192738304) := by decide +kernel
private theorem source_3072 : moments 1048575 1801 3072=(3912408, 7524967452, 7890489711050964, 17327532035906479254) := by
  calc
    _ = moments 1048575 1801 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [source_2560,block_source_2560]; rfl
private theorem block_source_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (3072+d))=(922368, 3069179648, 3218264219039744, 10729902750155820032) := by decide +kernel
private theorem source_3584 : moments 1048575 1801 3584=(4834776, 10594147100, 11108753930090708, 28057434786062299286) := by
  calc
    _ = moments 1048575 1801 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [source_3072,block_source_3072]; rfl
private theorem block_source_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (3584+d))=(922368, 3541432064, 3713456296146944, 14278944079076674560) := by decide +kernel
private theorem source_4096 : moments 1048575 1801 4096=(5757144, 14135579164, 14822210226237652, 42336378865138973846) := by
  calc
    _ = moments 1048575 1801 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [source_3584,block_source_3584]; rfl
private theorem block_source_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (4096+d))=(922368, 4013684480, 4208648373254144, 18335062094955301888) := by decide +kernel
private theorem source_4608 : moments 1048575 1801 4608=(6679512, 18149263644, 19030858599491796, 60671440960094275734) := by
  calc
    _ = moments 1048575 1801 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [source_4096,block_source_4096]; rfl
private theorem block_source_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (4608+d))=(922368, 4485936896, 4703840450361344, 22898256797791702016) := by decide +kernel
private theorem source_5120 : moments 1048575 1801 5120=(7601880, 22635200540, 23734699049853140, 83569697757885977750) := by
  calc
    _ = moments 1048575 1801 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [source_4608,block_source_4608]; rfl
private theorem block_source_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (5120+d))=(922368, 4958189312, 5199032527468544, 27968528187585874944) := by decide +kernel
private theorem source_5632 : moments 1048575 1801 5632=(8524248, 27593389852, 28933731577321684, 111538225945471852694) := by
  calc
    _ = moments 1048575 1801 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [source_5120,block_source_5120]; rfl
private theorem block_source_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (5632+d))=(922368, 5430441728, 5694224604575744, 33545876264337820672) := by decide +kernel
private theorem source_6144 : moments 1048575 1801 6144=(9446616, 33023831580, 34627956181897428, 145084102209809673366) := by
  calc
    _ = moments 1048575 1801 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [source_5632,block_source_5632]; rfl
private theorem block_source_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (6144+d))=(922368, 5902694144, 6189416681682944, 39630301028047539200) := by decide +kernel
private theorem source_6656 : moments 1048575 1801 6656=(10368984, 38926525724, 40817372863580372, 184714403237857212566) := by
  calc
    _ = moments 1048575 1801 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [source_6144,block_source_6144]; rfl
private theorem block_source_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (6656+d))=(922368, 6374946560, 6684608758790144, 46221802478715030528) := by decide +kernel
private theorem source_7168 : moments 1048575 1801 7168=(11291352, 45301472284, 47501981622370516, 230936205716572243094) := by
  calc
    _ = moments 1048575 1801 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [source_6656,block_source_6656]; rfl
private theorem block_source_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (7168+d))=(922368, 6847198976, 7179800835897344, 53320380616340294656) := by decide +kernel
private theorem source_7680 : moments 1048575 1801 7680=(12213720, 52148671260, 54681782458267860, 284256586332912537750) := by
  calc
    _ = moments 1048575 1801 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [source_7168,block_source_7168]; rfl
private theorem block_source_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (7680+d))=(922368, 7319451392, 7674992913004544, 60926035440923331584) := by decide +kernel
private theorem source_8192 : moments 1048575 1801 8192=(13136088, 59468122652, 62356775371272404, 345182621773835869334) := by
  calc
    _ = moments 1048575 1801 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [source_7680,block_source_7680]; rfl
private theorem block_source_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (8192+d))=(922368, 7791703808, 8170184990111744, 69038766952464141312) := by decide +kernel
private theorem source_8704 : moments 1048575 1801 8704=(14058456, 67259826460, 70526960361384148, 414221388726300010646) := by
  calc
    _ = moments 1048575 1801 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [source_8192,block_source_8192]; rfl
private theorem block_source_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (8704+d))=(922368, 8263956224, 8665377067218944, 77658575150962723840) := by decide +kernel
private theorem source_9216 : moments 1048575 1801 9216=(14980824, 75523782684, 79192337428603092, 491879963877262734486) := by
  calc
    _ = moments 1048575 1801 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [source_8704,block_source_8704]; rfl
private theorem block_source_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (9216+d))=(922368, 8736208640, 9160569144326144, 86785460036419079168) := by decide +kernel
private theorem source_9728 : moments 1048575 1801 9728=(15903192, 84259991324, 88352906572929236, 578665423913681813654) := by
  calc
    _ = moments 1048575 1801 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [source_9216,block_source_9216]; rfl
private theorem block_source_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (9728+d))=(922368, 9208461056, 9655761221433344, 96419421608833207296) := by decide +kernel
private theorem source_10240 : moments 1048575 1801 10240=(16825560, 93468452380, 98008667794362580, 675084845522515020950) := by
  calc
    _ = moments 1048575 1801 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [source_9728,block_source_9728]; rfl
private theorem block_source_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (10240+d))=(922368, 9680713472, 10150953298540544, 106560459868205108224) := by decide +kernel
private theorem source_10752 : moments 1048575 1801 10752=(17747928, 103149165852, 108159621092903124, 781645305390720129174) := by
  calc
    _ = moments 1048575 1801 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [source_10240,block_source_10240]; rfl
private theorem block_source_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (10752+d))=(922368, 10152965888, 10646145375647744, 117208574814534781952) := by decide +kernel
private theorem source_11264 : moments 1048575 1801 11264=(18670296, 113302131740, 118805766468550868, 898853880205254911126) := by
  calc
    _ = moments 1048575 1801 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [source_10752,block_source_10752]; rfl
private theorem block_source_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (11264+d))=(922368, 10625218304, 11141337452754944, 128363766447822228480) := by decide +kernel
private theorem source_11776 : moments 1048575 1801 11776=(19592664, 123927350044, 129947103921305812, 1027217646653077139606) := by
  calc
    _ = moments 1048575 1801 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [source_11264,block_source_11264]; rfl
private theorem block_source_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (11776+d))=(922368, 11097470720, 11636529529862144, 140026034768067447808) := by decide +kernel
private theorem source_12288 : moments 1048575 1801 12288=(20515032, 135024820764, 141583633451167956, 1167243681421144587414) := by
  calc
    _ = moments 1048575 1801 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [source_11776,block_source_11776]; rfl
private theorem block_source_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (12288+d))=(922368, 11569723136, 12131721606969344, 152195379775270439936) := by decide +kernel
private theorem source_12800 : moments 1048575 1801 12800=(21437400, 146594543900, 153715355058137300, 1319439061196415027350) := by
  calc
    _ = moments 1048575 1801 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [source_12288,block_source_12288]; rfl
private theorem block_source_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (12800+d))=(922368, 12041975552, 12626913684076544, 164871801469431204864) := by decide +kernel
private theorem source_13312 : moments 1048575 1801 13312=(22359768, 158636519452, 166342268742213844, 1484310862665846232214) := by
  calc
    _ = moments 1048575 1801 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [source_12800,block_source_12800]; rfl
private theorem block_source_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (13312+d))=(922368, 12514227968, 13122105761183744, 178055299850549742592) := by decide +kernel
private theorem source_13824 : moments 1048575 1801 13824=(23282136, 171150747420, 179464374503397588, 1662366162516395974806) := by
  calc
    _ = moments 1048575 1801 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [source_13312,block_source_13312]; rfl
private theorem block_source_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (13824+d))=(922368, 12986480384, 13617297838290944, 191745874918626053120) := by decide +kernel
private theorem source_14336 : moments 1048575 1801 14336=(24204504, 184137227804, 193081672341688532, 1854112037435022027926) := by
  calc
    _ = moments 1048575 1801 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [source_13824,block_source_13824]; rfl
private theorem block_source_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (14336+d))=(922368, 13458732800, 14112489915398144, 205943526673660136448) := by decide +kernel
private theorem source_14848 : moments 1048575 1801 14848=(25126872, 197595960604, 207194162257086676, 2060055564108682164374) := by
  calc
    _ = moments 1048575 1801 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [source_14336,block_source_14336]; rfl
private theorem block_source_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (14848+d))=(922368, 13930985216, 14607681992505344, 220648255115651992576) := by decide +kernel
private theorem source_15360 : moments 1048575 1801 15360=(26049240, 211526945820, 221801844249592020, 2280703819224334156950) := by
  calc
    _ = moments 1048575 1801 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [source_14848,block_source_14848]; rfl
private theorem block_source_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (15360+d))=(922368, 14403237632, 15102874069612544, 235860060244601621504) := by decide +kernel
private theorem source_15872 : moments 1048575 1801 15872=(26971608, 225930183452, 236904718319204564, 2516563879468935778454) := by
  calc
    _ = moments 1048575 1801 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [source_15360,block_source_15360]; rfl
private theorem block_source_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (15872+d))=(922368, 14875490048, 15598066146719744, 251578942060509023232) := by decide +kernel
private theorem source_16384 : moments 1048575 1801 16384=(27893976, 240805673500, 252502784465924308, 2768142821529444801686) := by
  calc
    _ = moments 1048575 1801 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [source_15872,block_source_15872]; rfl
private theorem block_source_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (16384+d))=(922368, 15347742464, 16093258223826944, 267804900563374197760) := by decide +kernel
private theorem source_16896 : moments 1048575 1801 16896=(28816344, 256153415964, 268596042689751252, 3035947722092818999446) := by
  calc
    _ = moments 1048575 1801 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [source_16384,block_source_16384]; rfl
private theorem block_source_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (16896+d))=(922368, 15819994880, 16588450300934144, 284537935753197145088) := by decide +kernel
private theorem source_17408 : moments 1048575 1801 17408=(29738712, 271973410844, 285184492990685396, 3320485657846016144534) := by
  calc
    _ = moments 1048575 1801 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [source_16896,block_source_16896]; rfl
private theorem block_source_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (17408+d))=(922368, 16292247296, 17083642378041344, 301778047629977865216) := by decide +kernel
private theorem source_17920 : moments 1048575 1801 17920=(30661080, 288265658140, 302268135368726740, 3622263705475994009750) := by
  calc
    _ = moments 1048575 1801 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [source_17408,block_source_17408]; rfl
private theorem block_source_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (17920+d))=(922368, 16764499712, 17578834455148544, 319525236193716358144) := by decide +kernel
private theorem source_18432 : moments 1048575 1801 18432=(31583448, 305030157852, 319846969823875284, 3941788941669710367894) := by
  calc
    _ = moments 1048575 1801 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [source_17920,block_source_17920]; rfl
private theorem block_source_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (18432+d))=(922368, 17236752128, 18074026532255744, 337779501444412623872) := by decide +kernel
private theorem source_18944 : moments 1048575 1801 18944=(32505816, 322266909980, 337920996356131028, 4279568443114122991766) := by
  calc
    _ = moments 1048575 1801 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [source_18432,block_source_18432]; rfl
private theorem block_source_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (18944+d))=(922368, 17709004544, 18569218609362944, 356540843382066662400) := by decide +kernel
private theorem source_19456 : moments 1048575 1801 19456=(33428184, 339975914524, 356490214965493972, 4636109286496189654166) := by
  calc
    _ = moments 1048575 1801 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [source_18944,block_source_18944]; rfl
private theorem block_source_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (19456+d))=(922368, 18181256960, 19064410686470144, 375809262006678473728) := by decide +kernel
private theorem source_19968 : moments 1048575 1801 19968=(34350552, 358157171484, 375554625651964116, 5011918548502868127894) := by
  calc
    _ = moments 1048575 1801 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [source_19456,block_source_19456]; rfl
private theorem block_source_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (19968+d))=(922368, 18653509376, 19559602763577344, 395584757318248057856) := by decide +kernel
private theorem source_20480 : moments 1048575 1801 20480=(35272920, 376810680860, 395114228415541460, 5407503305821116185750) := by
  calc
    _ = moments 1048575 1801 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [source_19968,block_source_19968]; rfl
private theorem block_source_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (20480+d))=(922368, 19125761792, 20054794840684544, 415867329316775414784) := by decide +kernel
private theorem source_20992 : moments 1048575 1801 20992=(36195288, 395936442652, 415169023256226004, 5823370635137891600534) := by
  calc
    _ = moments 1048575 1801 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [source_20480,block_source_20480]; rfl
private theorem block_source_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (20992+d))=(922368, 19598014208, 20549986917791744, 436656978002260544512) := by decide +kernel
private theorem source_21504 : moments 1048575 1801 21504=(37117656, 415534456860, 435719010174017748, 6260027613140152145046) := by
  calc
    _ = moments 1048575 1801 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [source_20992,block_source_20992]; rfl
private theorem block_source_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (21504+d))=(922368, 20070266624, 21045178994898944, 457953703374703447040) := by decide +kernel
private theorem source_22016 : moments 1048575 1801 22016=(38040024, 435604723484, 456764189168916692, 6717981316514855592086) := by
  calc
    _ = moments 1048575 1801 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [source_21504,block_source_21504]; rfl
private theorem block_source_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (22016+d))=(922368, 20542519040, 21540371072006144, 479757505434104122368) := by decide +kernel
private theorem source_22528 : moments 1048575 1801 22528=(38962392, 456147242524, 478304560240922836, 7197738821948959714454) := by
  calc
    _ = moments 1048575 1801 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [source_22016,block_source_22016]; rfl
private theorem block_source_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (22528+d))=(922368, 21014771456, 22035563149113344, 502068384180462570496) := by decide +kernel
private theorem source_23040 : moments 1048575 1801 23040=(39884760, 477162013980, 500340123390036180, 7699807206129422284950) := by
  calc
    _ = moments 1048575 1801 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [source_22528,block_source_22528]; rfl
private theorem block_source_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (23040+d))=(922368, 21487023872, 22530755226220544, 524886339613778791424) := by decide +kernel
private theorem source_23552 : moments 1048575 1801 23552=(40807128, 498649037852, 522870878616256724, 8224693545743201076374) := by
  calc
    _ = moments 1048575 1801 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [source_23040,block_source_23040]; rfl
private theorem block_source_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (23552+d))=(922368, 21959276288, 23025947303327744, 548211371734052785152) := by decide +kernel
private theorem source_24064 : moments 1048575 1801 24064=(41729496, 520608314140, 545896825919584468, 8772904917477253861526) := by
  calc
    _ = moments 1048575 1801 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [source_23552,block_source_23552]; rfl
private theorem block_source_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (24064+d))=(922368, 22431528704, 23521139380434944, 572043480541284551680) := by decide +kernel
private theorem source_24576 : moments 1048575 1801 24576=(42651864, 543039842844, 569417965300019412, 9344948398018538413206) := by
  calc
    _ = moments 1048575 1801 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [source_24064,block_source_24064]; rfl
private theorem block_source_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (24576+d))=(922368, 22903781120, 24016331457542144, 596382666035474091008) := by decide +kernel
private theorem source_25088 : moments 1048575 1801 25088=(43574232, 565943623964, 593434296757561556, 9941331064054012504214) := by
  calc
    _ = moments 1048575 1801 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [source_24576,block_source_24576]; rfl
private theorem block_source_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (25088+d))=(922368, 23376033536, 24511523534649344, 621228928216621403136) := by decide +kernel
private theorem source_25600 : moments 1048575 1801 25600=(44496600, 589319657500, 617945820292210900, 10562559992270633907350) := by
  calc
    _ = moments 1048575 1801 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [source_25088,block_source_25088]; rfl
private theorem block_source_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (25600+d))=(922368, 23848285952, 25006715611756544, 646582267084726488064) := by decide +kernel
private theorem source_26112 : moments 1048575 1801 26112=(45418968, 613167943452, 642952535903967444, 11209142259355360395414) := by
  calc
    _ = moments 1048575 1801 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [source_25600,block_source_25600]; rfl
private theorem block_source_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (26112+d))=(922368, 24320538368, 25501907688863744, 672442682639789345792) := by decide +kernel
private theorem source_26624 : moments 1048575 1801 26624=(46341336, 637488481820, 668454443592831188, 11881584941995149741206) := by
  calc
    _ = moments 1048575 1801 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [source_26112,block_source_26112]; rfl
private theorem block_source_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (26624+d))=(922368, 24792790784, 25997099765970944, 698810174881809976320) := by decide +kernel
private theorem source_27136 : moments 1048575 1801 27136=(47263704, 662281272604, 694451543358802132, 12580395116876959717526) := by
  calc
    _ = moments 1048575 1801 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [source_26624,block_source_26624]; rfl
private theorem block_source_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (27136+d))=(922368, 25265043200, 26492291843078144, 725684743810788379648) := by decide +kernel
private theorem source_27648 : moments 1048575 1801 27648=(48186072, 687546315804, 720943835201880276, 13306079860687748097174) := by
  calc
    _ = moments 1048575 1801 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [source_27136,block_source_27136]; rfl
private theorem block_source_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (27648+d))=(922368, 25737295616, 26987483920185344, 753066389426724555776) := by decide +kernel
private theorem source_28160 : moments 1048575 1801 28160=(49108440, 713283611420, 747931319122065620, 14059146250114472652950) := by
  calc
    _ = moments 1048575 1801 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [source_27648,block_source_27648]; rfl
private theorem block_source_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (28160+d))=(922368, 26209548032, 27482675997292544, 780955111729618504704) := by decide +kernel
private theorem source_28672 : moments 1048575 1801 28672=(50030808, 739493159452, 775413995119358164, 14840101361844091157654) := by
  calc
    _ = moments 1048575 1801 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [source_28160,block_source_28160]; rfl
private theorem block_source_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (28672+d))=(922368, 26681800448, 27977868074399744, 809350910719470226432) := by decide +kernel
private theorem source_29184 : moments 1048575 1801 29184=(50953176, 766174959900, 803391863193757908, 15649452272563561384086) := by
  calc
    _ = moments 1048575 1801 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [source_28672,block_source_28672]; rfl
private theorem block_source_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (29184+d))=(922368, 27154052864, 28473060151506944, 838253786396279720960) := by decide +kernel
private theorem source_29696 : moments 1048575 1801 29696=(51875544, 793329012764, 831864923345264852, 16487706058959841105046) := by
  calc
    _ = moments 1048575 1801 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [source_29184,block_source_29184]; rfl
private theorem block_source_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (29696+d))=(922368, 27626305280, 28968252228614144, 867663738760046988288) := by decide +kernel
private theorem source_30208 : moments 1048575 1801 30208=(52797912, 820955318044, 860833175573878996, 17355369797719888093334) := by
  calc
    _ = moments 1048575 1801 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [source_29696,block_source_29696]; rfl
private theorem block_source_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (30208+d))=(922368, 28098557696, 29463444305721344, 897580767810772028416) := by decide +kernel
private theorem source_30720 : moments 1048575 1801 30720=(53720280, 849053875740, 890296619879600340, 18252950565530660121750) := by
  calc
    _ = moments 1048575 1801 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [source_30208,block_source_30208]; rfl
private theorem block_source_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (30720+d))=(922368, 28570810112, 29958636382828544, 928004873548454841344) := by decide +kernel
private theorem source_31232 : moments 1048575 1801 31232=(54642648, 877624685852, 920255256262428884, 19180955439079114963094) := by
  calc
    _ = moments 1048575 1801 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [source_30720,block_source_30720]; rfl
private theorem block_source_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (31232+d))=(922368, 29043062528, 30453828459935744, 958936055973095427072) := by decide +kernel
private theorem source_31744 : moments 1048575 1801 31744=(55565016, 906667748380, 950709084722364628, 20139891495052210390166) := by
  calc
    _ = moments 1048575 1801 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [source_31232,block_source_31232]; rfl
private theorem block_source_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (31744+d))=(922368, 29515314944, 30949020537042944, 990374315084693785600) := by decide +kernel
private theorem source_32256 : moments 1048575 1801 32256=(56487384, 936183063324, 981658105259407572, 21130265810136904175766) := by
  calc
    _ = moments 1048575 1801 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [source_31744,block_source_31744]; rfl
private theorem block_source_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (32256+d))=(922368, 29987567360, 31444212614150144, 1022319650883249916928) := by decide +kernel
private theorem source_32768 : moments 1048575 1801 32768=(57409752, 966170630684, 1013102317873557716, 22152585461020154092694) := by
  calc
    _ = moments 1048575 1801 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [source_32256,block_source_32256]; rfl
private theorem block_source_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (32768+d))=(922368, 30459819776, 31939404691257344, 1054772063368763821056) := by decide +kernel
private theorem source_33280 : moments 1048575 1801 33280=(58332120, 996630450460, 1045041722564815060, 23207357524388917913750) := by
  calc
    _ = moments 1048575 1801 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [source_32768,block_source_32768]; rfl
private theorem block_source_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (33280+d))=(922368, 30932072192, 32434596768364544, 1087731552541235497984) := by decide +kernel
private theorem source_33792 : moments 1048575 1801 33792=(59254488, 1027562522652, 1077476319333179604, 24295089076930153411734) := by
  calc
    _ = moments 1048575 1801 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [source_33280,block_source_33280]; rfl
private theorem block_source_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (33792+d))=(922368, 31404324608, 32929788845471744, 1121198118400664947712) := by decide +kernel
private theorem source_34304 : moments 1048575 1801 34304=(60176856, 1058966847260, 1110406108178651348, 25416287195330818359446) := by
  calc
    _ = moments 1048575 1801 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [source_33792,block_source_33792]; rfl
private theorem block_source_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (34304+d))=(922368, 31876577024, 33424980922578944, 1155171760947052170240) := by decide +kernel
private theorem source_34816 : moments 1048575 1801 34816=(61099224, 1090843424284, 1143831089101230292, 26571458956277870529686) := by
  calc
    _ = moments 1048575 1801 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [source_34304,block_source_34304]; rfl
private theorem block_source_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (34816+d))=(922368, 32348829440, 33920172999686144, 1189652480180397165568) := by decide +kernel
private theorem source_35328 : moments 1048575 1801 35328=(62021592, 1123192253724, 1177751262100916436, 27761111436458267695254) := by
  calc
    _ = moments 1048575 1801 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [source_34816,block_source_34816]; rfl
private theorem block_source_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (35328+d))=(922368, 32821081856, 34415365076793344, 1224640276100699933696) := by decide +kernel
private theorem source_35840 : moments 1048575 1801 35840=(62943960, 1156013335580, 1212166627177709780, 28985751712558967628950) := by
  calc
    _ = moments 1048575 1801 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [source_35328,block_source_35328]; rfl
private theorem block_source_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (35840+d))=(922368, 33293334272, 34910557153900544, 1260135148707960474624) := by decide +kernel
private theorem source_36352 : moments 1048575 1801 36352=(63866328, 1189306669852, 1247077184331610324, 30245886861266928103574) := by
  calc
    _ = moments 1048575 1801 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [source_35840,block_source_35840]; rfl
private theorem block_source_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (36352+d))=(922368, 33765586688, 35405749231007744, 1296137098002178788352) := by decide +kernel
private theorem source_36864 : moments 1048575 1801 36864=(64788696, 1223072256540, 1282482933562618068, 31542023959269106891926) := by
  calc
    _ = moments 1048575 1801 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [source_36352,block_source_36352]; rfl
private theorem block_source_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (36864+d))=(922368, 34237839104, 35900941308114944, 1332646123983354874880) := by decide +kernel
private theorem source_37376 : moments 1048575 1801 37376=(65711064, 1257310095644, 1318383874870733012, 32874670083252461766806) := by
  calc
    _ = moments 1048575 1801 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [source_36864,block_source_36864]; rfl
private theorem block_source_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (37376+d))=(922368, 34710091520, 36396133385222144, 1369662226651488734208) := by decide +kernel
private theorem source_37888 : moments 1048575 1801 37888=(66633432, 1292020187164, 1354780008255955156, 34244332309903950501014) := by
  calc
    _ = moments 1048575 1801 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [source_37376,block_source_37376]; rfl
private theorem block_source_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (37888+d))=(922368, 35182343936, 36891325462329344, 1407185406006580366336) := by decide +kernel
private theorem source_38400 : moments 1048575 1801 38400=(67555800, 1327202531100, 1391671333718284500, 35651517715910530867350) := by
  calc
    _ = moments 1048575 1801 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [source_37888,block_source_37888]; rfl
private theorem block_source_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (38400+d))=(922368, 35654596352, 37386517539436544, 1445215662048629771264) := by decide +kernel
private theorem source_38912 : moments 1048575 1801 38912=(68478168, 1362857127452, 1429057851257721044, 37096733377959160638614) := by
  calc
    _ = moments 1048575 1801 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [source_38400,block_source_38400]; rfl
private theorem block_source_38912 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (38912+d))=(922368, 36126848768, 37881709616543744, 1483752994777636948992) := by decide +kernel
private theorem source_39424 : moments 1048575 1801 39424=(69400536, 1398983976220, 1466939560874264788, 38580486372736797587606) := by
  calc
    _ = moments 1048575 1801 38912 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (38912+d) := madd _ _ 38912 512
    _ = _ := by rw [source_38912,block_source_38912]; rfl
private theorem block_source_39424 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (39424+d))=(922368, 36599101184, 38376901693650944, 1522797404193601899520) := by decide +kernel
private theorem source_39936 : moments 1048575 1801 39936=(70322904, 1435583077404, 1505316462567915732, 40103283776930399487126) := by
  calc
    _ = moments 1048575 1801 39424 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (39424+d) := madd _ _ 39424 512
    _ = _ := by rw [source_39424,block_source_39424]; rfl
private theorem block_source_39936 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (39936+d))=(922368, 37071353600, 38872093770758144, 1562348890296524622848) := by decide +kernel
private theorem source_40448 : moments 1048575 1801 40448=(71245272, 1472654431004, 1544188556338673876, 41665632667226924109974) := by
  calc
    _ = moments 1048575 1801 39936 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (39936+d) := madd _ _ 39936 512
    _ = _ := by rw [source_39936,block_source_39936]; rfl
private theorem block_source_40448 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (40448+d))=(922368, 37543606016, 39367285847865344, 1602407453086405118976) := by decide +kernel
private theorem source_40960 : moments 1048575 1801 40960=(72167640, 1510198037020, 1583555842186539220, 43268040120313329228950) := by
  calc
    _ = moments 1048575 1801 40448 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (40448+d) := madd _ _ 40448 512
    _ = _ := by rw [source_40448,block_source_40448]; rfl
private theorem block_source_40960 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (40960+d))=(922368, 38015858432, 39862477924972544, 1642973092563243387904) := by decide +kernel
private theorem source_41472 : moments 1048575 1801 41472=(73090008, 1548213895452, 1623418320111511764, 44911013212876572616854) := by
  calc
    _ = moments 1048575 1801 40960 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (40960+d) := madd _ _ 40960 512
    _ = _ := by rw [source_40960,block_source_40960]; rfl
private theorem block_source_41472 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (41472+d))=(922368, 38488110848, 40357670002079744, 1684045808727039429632) := by decide +kernel
private theorem source_41984 : moments 1048575 1801 41984=(74012376, 1586702006300, 1663775990113591508, 46595059021603612046486) := by
  calc
    _ = moments 1048575 1801 41472 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (41472+d) := madd _ _ 41472 512
    _ = _ := by rw [source_41472,block_source_41472]; rfl
private theorem block_source_41984 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (41984+d))=(922368, 38960363264, 40852862079186944, 1725625601577793244160) := by decide +kernel
private theorem source_42496 : moments 1048575 1801 42496=(74934744, 1625662369564, 1704628852192778452, 48320684623181405290646) := by
  calc
    _ = moments 1048575 1801 41984 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (41984+d) := madd _ _ 41984 512
    _ = _ := by rw [source_41984,block_source_41984]; rfl
private theorem block_source_42496 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (42496+d))=(922368, 39432615680, 41348054156294144, 1767712471115504831488) := by decide +kernel
private theorem source_43008 : moments 1048575 1801 43008=(75857112, 1665094985244, 1745976906349072596, 50088397094296910122134) := by
  calc
    _ = moments 1048575 1801 42496 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (42496+d) := madd _ _ 42496 512
    _ = _ := by rw [source_42496,block_source_42496]; rfl
private theorem block_source_43008 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (43008+d))=(922368, 39904868096, 41843246233401344, 1810306417340174191616) := by decide +kernel
private theorem source_43520 : moments 1048575 1801 43520=(76779480, 1704999853340, 1787820152582473940, 51898703511637084313750) := by
  calc
    _ = moments 1048575 1801 43008 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (43008+d) := madd _ _ 43008 512
    _ = _ := by rw [source_43008,block_source_43008]; rfl
private theorem block_source_43520 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (43520+d))=(922368, 40377120512, 42338438310508544, 1853407440251801324544) := by decide +kernel
private theorem source_44032 : moments 1048575 1801 44032=(77701848, 1745376973852, 1830158590892982484, 53752110951888885638294) := by
  calc
    _ = moments 1048575 1801 43520 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (43520+d) := madd _ _ 43520 512
    _ = _ := by rw [source_43520,block_source_43520]; rfl
private theorem block_source_44032 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (44032+d))=(922368, 40849372928, 42833630387615744, 1897015539850386230272) := by decide +kernel
private theorem source_44544 : moments 1048575 1801 44544=(78624216, 1786226346780, 1872992221280598228, 55649126491739271868566) := by
  calc
    _ = moments 1048575 1801 44032 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (44032+d) := madd _ _ 44032 512
    _ = _ := by rw [source_44032,block_source_44032]; rfl
private theorem block_source_44544 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (44544+d))=(922368, 41321625344, 43328822464722944, 1941130716135928908800) := by decide +kernel
private theorem source_45056 : moments 1048575 1801 45056=(79546584, 1827547972124, 1916321043745321172, 57590257207875200777366) := by
  calc
    _ = moments 1048575 1801 44544 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (44544+d) := madd _ _ 44544 512
    _ = _ := by rw [source_44544,block_source_44544]; rfl
private theorem block_source_45056 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (45056+d))=(922368, 41793877760, 43824014541830144, 1985752969108429360128) := by decide +kernel
private theorem source_45568 : moments 1048575 1801 45568=(80468952, 1869341849884, 1960145058287151316, 59576010176983630137494) := by
  calc
    _ = moments 1048575 1801 45056 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (45056+d) := madd _ _ 45056 512
    _ = _ := by rw [source_45056,block_source_45056]; rfl
private theorem block_source_45568 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (45568+d))=(922368, 42266130176, 44319206618937344, 2030882298767887584256) := by decide +kernel
private theorem source_46080 : moments 1048575 1801 46080=(81391320, 1911607980060, 2004464264906088660, 61606892475751517721750) := by
  calc
    _ = moments 1048575 1801 45568 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (45568+d) := madd _ _ 45568 512
    _ = _ := by rw [source_45568,block_source_45568]; rfl
private theorem block_source_46080 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (46080+d))=(922368, 42738382592, 44814398696044544, 2076518705114303581184) := by decide +kernel
private theorem source_46592 : moments 1048575 1801 46592=(82313688, 1954346362652, 2049278663602133204, 63683411180865821302934) := by
  calc
    _ = moments 1048575 1801 46080 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (46080+d) := madd _ _ 46080 512
    _ = _ := by rw [source_46080,block_source_46080]; rfl
private theorem block_source_46592 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (46592+d))=(922368, 43210635008, 45309590773151744, 2122662188147677350912) := by decide +kernel
private theorem source_47104 : moments 1048575 1801 47104=(83236056, 1997556997660, 2094588254375284948, 65806073369013498653846) := by
  calc
    _ = moments 1048575 1801 46592 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (46592+d) := madd _ _ 46592 512
    _ = _ := by rw [source_46592,block_source_46592]; rfl
private theorem block_source_47104 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (47104+d))=(922368, 43682887424, 45804782850258944, 2169312747868008893440) := by decide +kernel
private theorem source_47616 : moments 1048575 1801 47616=(84158424, 2041239885084, 2140393037225543892, 67975386116881507547286) := by
  calc
    _ = moments 1048575 1801 47104 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (47104+d) := madd _ _ 47104 512
    _ = _ := by rw [source_47104,block_source_47104]; rfl
private theorem block_source_47616 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (47616+d))=(922368, 44155139840, 46299974927366144, 2216470384275298208768) := by decide +kernel
private theorem source_48128 : moments 1048575 1801 48128=(85080792, 2085395024924, 2186693012152910036, 70191856501156805756054) := by
  calc
    _ = moments 1048575 1801 47616 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (47616+d) := madd _ _ 47616 512
    _ = _ := by rw [source_47616,block_source_47616]; rfl
private theorem block_source_48128 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (48128+d))=(922368, 44627392256, 46795167004473344, 2264135097369545296896) := by decide +kernel
private theorem source_48640 : moments 1048575 1801 48640=(86003160, 2130022417180, 2233488179157383380, 72455991598526351052950) := by
  calc
    _ = moments 1048575 1801 48128 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (48128+d) := madd _ _ 48128 512
    _ = _ := by rw [source_48128,block_source_48128]; rfl
private theorem block_source_48640 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (48640+d))=(922368, 45099644672, 47290359081580544, 2312306887150750157824) := by decide +kernel
private theorem source_49152 : moments 1048575 1801 49152=(86925528, 2175122061852, 2280778538238963924, 74768298485677101210774) := by
  calc
    _ = moments 1048575 1801 48640 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (48640+d) := madd _ _ 48640 512
    _ = _ := by rw [source_48640,block_source_48640]; rfl
private theorem block_source_49152 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (49152+d))=(922368, 45571897088, 47785551158687744, 2360985753618912791552) := by decide +kernel
private theorem source_49664 : moments 1048575 1801 49664=(87847896, 2220693958940, 2328564089397651668, 77129284239296014002326) := by
  calc
    _ = moments 1048575 1801 49152 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (49152+d) := madd _ _ 49152 512
    _ = _ := by rw [source_49152,block_source_49152]; rfl
private theorem block_source_49664 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (49664+d))=(922368, 46044149504, 48280743235794944, 2410171696774033198080) := by decide +kernel
private theorem source_50176 : moments 1048575 1801 50176=(88770264, 2266738108444, 2376844832633446612, 79539455936070047200406) := by
  calc
    _ = moments 1048575 1801 49664 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (49664+d) := madd _ _ 49664 512
    _ = _ := by rw [source_49664,block_source_49664]; rfl
private theorem block_source_50176 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (50176+d))=(922368, 46516401920, 48775935312902144, 2459864716616111377408) := by decide +kernel
private theorem source_50688 : moments 1048575 1801 50688=(89692632, 2313254510364, 2425620767946348756, 81999320652686158577814) := by
  calc
    _ = moments 1048575 1801 50176 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (50176+d) := madd _ _ 50176 512
    _ = _ := by rw [source_50176,block_source_50176]; rfl
private theorem block_source_50688 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (50688+d))=(922368, 46988654336, 49271127390009344, 2510064813145147329536) := by decide +kernel
private theorem source_51200 : moments 1048575 1801 51200=(90615000, 2360243164700, 2474891895336358100, 84509385465831305907350) := by
  calc
    _ = moments 1048575 1801 50688 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (50688+d) := madd _ _ 50688 512
    _ = _ := by rw [source_50688,block_source_50688]; rfl
private theorem block_source_51200 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (51200+d))=(922368, 47460906752, 49766319467116544, 2560771986361141054464) := by decide +kernel
private theorem source_51712 : moments 1048575 1801 51712=(91537368, 2407704071452, 2524658214803474644, 87070157452192446961814) := by
  calc
    _ = moments 1048575 1801 51200 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (51200+d) := madd _ _ 51200 512
    _ = _ := by rw [source_51200,block_source_51200]; rfl
private theorem block_source_51712 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (51712+d))=(922368, 47933159168, 50261511544223744, 2611986236264092552192) := by decide +kernel
private theorem source_52224 : moments 1048575 1801 52224=(92459736, 2455637230620, 2574919726347698388, 89682143688456539514006) := by
  calc
    _ = moments 1048575 1801 51712 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (51712+d) := madd _ _ 51712 512
    _ = _ := by rw [source_51712,block_source_51712]; rfl
private theorem block_source_52224 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (52224+d))=(922368, 48405411584, 50756703621330944, 2663707562854001822720) := by decide +kernel
private theorem source_52736 : moments 1048575 1801 52736=(93382104, 2504042642204, 2625676429969029332, 92345851251310541336726) := by
  calc
    _ = moments 1048575 1801 52224 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (52224+d) := madd _ _ 52224 512
    _ = _ := by rw [source_52224,block_source_52224]; rfl
private theorem block_source_52736 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (52736+d))=(922368, 48877664000, 51251895698438144, 2715935966130868866048) := by decide +kernel
private theorem source_53248 : moments 1048575 1801 53248=(94304472, 2552920306204, 2676928325667467476, 95061787217441410202774) := by
  calc
    _ = moments 1048575 1801 52736 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (52736+d) := madd _ _ 52736 512
    _ = _ := by rw [source_52736,block_source_52736]; rfl
private theorem block_source_53248 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (53248+d))=(922368, 49349916416, 51747087775545344, 2768671446094693682176) := by decide +kernel
private theorem source_53760 : moments 1048575 1801 53760=(95226840, 2602270222620, 2728675413443012820, 97830458663536103884950) := by
  calc
    _ = moments 1048575 1801 53248 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (53248+d) := madd _ _ 53248 512
    _ = _ := by rw [source_53248,block_source_53248]; rfl
private theorem block_source_53760 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (53760+d))=(922368, 49822168832, 52242279852652544, 2821914002745476271104) := by decide +kernel
private theorem source_54272 : moments 1048575 1801 54272=(96149208, 2652092391452, 2780917693295665364, 100652372666281580156054) := by
  calc
    _ = moments 1048575 1801 53760 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (53760+d) := madd _ _ 53760 512
    _ = _ := by rw [source_53760,block_source_53760]; rfl
private theorem block_source_54272 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (54272+d))=(922368, 50294421248, 52737471929759744, 2875663636083216632832) := by decide +kernel
private theorem source_54784 : moments 1048575 1801 54784=(97071576, 2702386812700, 2833655165225425108, 103528036302364796788886) := by
  calc
    _ = moments 1048575 1801 54272 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (54272+d) := madd _ _ 54272 512
    _ = _ := by rw [source_54272,block_source_54272]; rfl
private theorem block_source_54784 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (54784+d))=(922368, 50766673664, 53232664006866944, 2929920346107914767360) := by decide +kernel
private theorem source_55296 : moments 1048575 1801 55296=(97993944, 2753153486364, 2886887829232292052, 106457956648472711556246) := by
  calc
    _ = moments 1048575 1801 54784 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (54784+d) := madd _ _ 54784 512
    _ = _ := by rw [source_54784,block_source_54784]; rfl
private theorem block_source_55296 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (55296+d))=(922368, 51238926080, 53727856083974144, 2984684132819570674688) := by decide +kernel
private theorem source_55808 : moments 1048575 1801 55808=(98916312, 2804392412444, 2940615685316266196, 109442640781292282230934) := by
  calc
    _ = moments 1048575 1801 55296 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (55296+d) := madd _ _ 55296 512
    _ = _ := by rw [source_55296,block_source_55296]; rfl
private theorem block_source_55808 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (55808+d))=(922368, 51711178496, 54223048161081344, 3039954996218184354816) := by decide +kernel
private theorem source_56320 : moments 1048575 1801 56320=(99838680, 2856103590940, 2994838733477347540, 112482595777510466585750) := by
  calc
    _ = moments 1048575 1801 55808 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (55808+d) := madd _ _ 55808 512
    _ = _ := by rw [source_55808,block_source_55808]; rfl
private theorem block_source_56320 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (56320+d))=(922368, 52183430912, 54718240238188544, 3095732936303755807744) := by decide +kernel
private theorem source_56832 : moments 1048575 1801 56832=(100761048, 2908287021852, 3049556973715536084, 115578328713814222393494) := by
  calc
    _ = moments 1048575 1801 56320 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (56320+d) := madd _ _ 56320 512
    _ = _ := by rw [source_56320,block_source_56320]; rfl
private theorem block_source_56832 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (56832+d))=(922368, 52655683328, 55213432315295744, 3152017953076285033472) := by decide +kernel
private theorem source_57344 : moments 1048575 1801 57344=(101683416, 2960942705180, 3104770406030831828, 118730346666890507426966) := by
  calc
    _ = moments 1048575 1801 56832 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (56832+d) := madd _ _ 56832 512
    _ = _ := by rw [source_56832,block_source_56832]; rfl
private theorem block_source_57344 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (57344+d))=(922368, 53127935744, 55708624392402944, 3208810046535772032000) := by decide +kernel
private theorem source_57856 : moments 1048575 1801 57856=(102605784, 3014070640924, 3160479030423234772, 121939156713426279458966) := by
  calc
    _ = moments 1048575 1801 57344 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (57344+d) := madd _ _ 57344 512
    _ = _ := by rw [source_57344,block_source_57344]; rfl
private theorem block_source_57856 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (57856+d))=(922368, 53600188160, 56203816469510144, 3266109216682216803328) := by decide +kernel
private theorem source_58368 : moments 1048575 1801 58368=(103528152, 3067670829084, 3216682846892744916, 125205265930108496262294) := by
  calc
    _ = moments 1048575 1801 57856 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (57856+d) := madd _ _ 57856 512
    _ = _ := by rw [source_57856,block_source_57856]; rfl
private theorem block_source_58368 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (58368+d))=(922368, 54072440576, 56699008546617344, 3323915463515619347456) := by decide +kernel
private theorem source_58880 : moments 1048575 1801 58880=(104450520, 3121743269660, 3273381855439362260, 128529181393624115609750) := by
  calc
    _ = moments 1048575 1801 58368 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (58368+d) := madd _ _ 58368 512
    _ = _ := by rw [source_58368,block_source_58368]; rfl
private theorem block_source_58880 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (58880+d))=(922368, 54544692992, 57194200623724544, 3382228787035979664384) := by decide +kernel
private theorem source_59392 : moments 1048575 1801 59392=(105372888, 3176287962652, 3330576056063086804, 131911410180660095274134) := by
  calc
    _ = moments 1048575 1801 58880 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (58880+d) := madd _ _ 58880 512
    _ = _ := by rw [source_58880,block_source_58880]; rfl
private theorem block_source_59392 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (59392+d))=(922368, 55016945408, 57689392700831744, 3441049187243297754112) := by decide +kernel
private theorem source_59904 : moments 1048575 1801 59904=(106295256, 3231304908060, 3388265448763918548, 135352459367903393028246) := by
  calc
    _ = moments 1048575 1801 59392 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (59392+d) := madd _ _ 59392 512
    _ = _ := by rw [source_59392,block_source_59392]; rfl
private theorem block_source_59904 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (59904+d))=(922368, 55489197824, 58184584777938944, 3500376664137573616640) := by decide +kernel
private theorem source_60416 : moments 1048575 1801 60416=(107217624, 3286794105884, 3446450033541857492, 138852836032040966644886) := by
  calc
    _ = moments 1048575 1801 59904 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (59904+d) := madd _ _ 59904 512
    _ = _ := by rw [source_59904,block_source_59904]; rfl
private theorem block_source_60416 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (60416+d))=(922368, 55961450240, 58679776855046144, 3560211217718807251968) := by decide +kernel
private theorem source_60928 : moments 1048575 1801 60928=(108139992, 3342755556124, 3505129810396903636, 142413047249759773896854) := by
  calc
    _ = moments 1048575 1801 60416 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (60416+d) := madd _ _ 60416 512
    _ = _ := by rw [source_60416,block_source_60416]; rfl
private theorem block_source_60928 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (60928+d))=(922368, 56433702656, 59174968932153344, 3620552847986998660096) := by decide +kernel
private theorem source_61440 : moments 1048575 1801 61440=(109062360, 3399189258780, 3564304779329056980, 146033600097746772556950) := by
  calc
    _ = moments 1048575 1801 60928 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (60928+d) := madd _ _ 60928 512
    _ = _ := by rw [source_60928,block_source_60928]; rfl
private theorem block_source_61440 : (∑ d∈Finset.range 512, momentsAt 1048575 1801 (61440+d))=(922368, 56905955072, 59670161009260544, 3681401554942147841024) := by decide +kernel
private theorem source_61952 : moments 1048575 1801 61952=(109984728, 3456095213852, 3623974940338317524, 149715001652688920397974) := by
  calc
    _ = moments 1048575 1801 61440 + ∑ d∈Finset.range 512, momentsAt 1048575 1801 (61440+d) := madd _ _ 61440 512
    _ = _ := by rw [source_61440,block_source_61440]; rfl
private theorem block_source_61952 : (∑ d∈Finset.range 246, momentsAt 1048575 1801 (61952+d))=(443169, 27509494152, 28845767431470477, 1790588937850706180625) := by decide +kernel
theorem source_moments : moments 1048575 1801 62198=(110427897, 3483604708004, 3652820707769788001, 151505590590539626578599) := by
  calc
    _ = moments 1048575 1801 61952 + ∑ d∈Finset.range 246, momentsAt 1048575 1801 (61952+d) := madd _ _ 61952 246
    _ = _ := by rw [source_61952,block_source_61952]; rfl
private theorem block_cofactor_0 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (0+d))=(131328, 44739072, 46912250052864, 17990847895273344) := by decide +kernel
private theorem cofactor_512 : moments 1048575 1800 512=(131328, 44739072, 46912250052864, 17990847895273344) := by
  simpa [moments] using block_cofactor_0
private theorem block_cofactor_512 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (512+d))=(393472, 313174528, 328386824110336, 270051191524982656) := by decide +kernel
private theorem cofactor_1024 : moments 1048575 1800 1024=(524800, 357913600, 375299074163200, 288042039420256000) := by
  calc
    _ = moments 1048575 1800 512 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (512+d) := madd _ _ 512 512
    _ = _ := by rw [cofactor_512,block_cofactor_512]; rfl
private theorem block_cofactor_1024 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (1024+d))=(655616, 850045440, 891335972225280, 1170488216496078720) := by decide +kernel
private theorem cofactor_1536 : moments 1048575 1800 1536=(1180416, 1207959040, 1266635046388480, 1458530255916334720) := by
  calc
    _ = moments 1048575 1800 1024 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (1024+d) := madd _ _ 1024 512
    _ = _ := by rw [cofactor_1024,block_cofactor_1024]; rfl
private theorem block_cofactor_1536 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (1536+d))=(887008, 1594929212, 1672402128692720, 3027049552467502430) := by decide +kernel
private theorem cofactor_2048 : moments 1048575 1800 2048=(2067424, 2802888252, 2939037175081200, 4485579808383837150) := by
  calc
    _ = moments 1048575 1800 1536 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (1536+d) := madd _ _ 1536 512
    _ = _ := by rw [cofactor_1536,block_cofactor_1536]; rfl
private theorem block_cofactor_2048 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (2048+d))=(921856, 2123495168, 2226643116345600, 5150188495956211200) := by decide +kernel
private theorem cofactor_2560 : moments 1048575 1800 2560=(2989280, 4926383420, 5165680291426800, 9635768304340048350) := by
  calc
    _ = moments 1048575 1800 2048 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (2048+d) := madd _ _ 2048 512
    _ = _ := by rw [cofactor_2048,block_cofactor_2048]; rfl
private theorem block_cofactor_2560 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (2560+d))=(921856, 2595485440, 2721560315808000, 7683669077892134400) := by decide +kernel
private theorem cofactor_3072 : moments 1048575 1800 3072=(3911136, 7521868860, 7887240607234800, 17319437382232182750) := by
  calc
    _ = moments 1048575 1800 2560 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (2560+d) := madd _ _ 2560 512
    _ = _ := by rw [cofactor_2560,block_cofactor_2560]; rfl
private theorem block_cofactor_3072 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (3072+d))=(921856, 3067475712, 3216477515270400, 10723944872077555200) := by decide +kernel
private theorem cofactor_3584 : moments 1048575 1800 3584=(4832992, 10589344572, 11103718122505200, 28043382254309737950) := by
  calc
    _ = moments 1048575 1800 3072 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (3072+d) := madd _ _ 3072 512
    _ = _ := by rw [cofactor_3072,block_cofactor_3072]; rfl
private theorem block_cofactor_3584 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (3584+d))=(921856, 3539465984, 3711394714732800, 14271015878512473600) := by decide +kernel
private theorem cofactor_4096 : moments 1048575 1800 4096=(5754848, 14128810556, 14815112837238000, 42314398132822211550) := by
  calc
    _ = moments 1048575 1800 3584 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (3584+d) := madd _ _ 3584 512
    _ = _ := by rw [cofactor_3584,block_cofactor_3584]; rfl
private theorem block_cofactor_4096 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (4096+d))=(921856, 4011456256, 4206311914195200, 18324882097196889600) := by decide +kernel
private theorem cofactor_4608 : moments 1048575 1800 4608=(6676704, 18140266812, 19021424751433200, 60639280230019101150) := by
  calc
    _ = moments 1048575 1800 4096 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (4096+d) := madd _ _ 4096 512
    _ = _ := by rw [cofactor_4096,block_cofactor_4096]; rfl
private theorem block_cofactor_4608 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (4608+d))=(921856, 4483446528, 4701229113657600, 22885543528130803200) := by decide +kernel
private theorem cofactor_5120 : moments 1048575 1800 5120=(7598560, 22623713340, 23722653865090800, 83524823758149904350) := by
  calc
    _ = moments 1048575 1800 4608 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (4608+d) := madd _ _ 4608 512
    _ = _ := by rw [cofactor_4608,block_cofactor_4608]; rfl
private theorem block_cofactor_5120 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (5120+d))=(921856, 4955436800, 5196146313120000, 27953000171314214400) := by decide +kernel
private theorem cofactor_5632 : moments 1048575 1800 5632=(8520416, 27579150140, 28918800178210800, 111477823929464118750) := by
  calc
    _ = moments 1048575 1800 5120 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (5120+d) := madd _ _ 5120 512
    _ = _ := by rw [cofactor_5120,block_cofactor_5120]; rfl
private theorem block_cofactor_5632 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (5632+d))=(921856, 5427427072, 5691063512582400, 33527252026747123200) := by decide +kernel
private theorem cofactor_6144 : moments 1048575 1800 6144=(9442272, 33006577212, 34609863690793200, 145005075956211241950) := by
  calc
    _ = moments 1048575 1800 5632 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (5632+d) := madd _ _ 5632 512
    _ = _ := by rw [cofactor_5632,block_cofactor_5632]; rfl
private theorem block_cofactor_6144 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (6144+d))=(921856, 5899417344, 6185980712044800, 39608299094429529600) := by decide +kernel
private theorem cofactor_6656 : moments 1048575 1800 6656=(10364128, 38905994556, 40795844402838000, 184613375050640771550) := by
  calc
    _ = moments 1048575 1800 6144 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (6144+d) := madd _ _ 6144 512
    _ = _ := by rw [cofactor_6144,block_cofactor_6144]; rfl
private theorem block_cofactor_6656 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (6656+d))=(921856, 6371407616, 6680897911507200, 46196141374361433600) := by decide +kernel
private theorem cofactor_7168 : moments 1048575 1800 7168=(11285984, 45277402172, 47476742314345200, 230809516425002205150) := by
  calc
    _ = moments 1048575 1800 6656 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (6656+d) := madd _ _ 6656 512
    _ = _ := by rw [cofactor_6656,block_cofactor_6656]; rfl
private theorem block_cofactor_7168 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (7168+d))=(921856, 6843397888, 7175815110969600, 53290778866542835200) := by decide +kernel
private theorem cofactor_7680 : moments 1048575 1800 7680=(12207840, 52120800060, 54652557425314800, 284100295291545040350) := by
  calc
    _ = moments 1048575 1800 7168 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (7168+d) := madd _ _ 7168 512
    _ = _ := by rw [cofactor_7168,block_cofactor_7168]; rfl
private theorem block_cofactor_7680 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (7680+d))=(921856, 7315388160, 7670732310432000, 60892211570973734400) := by decide +kernel
private theorem cofactor_8192 : moments 1048575 1800 8192=(13129696, 59436188220, 62323289735746800, 344992506862518774750) := by
  calc
    _ = moments 1048575 1800 7680 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (7680+d) := madd _ _ 7680 512
    _ = _ := by rw [cofactor_7680,block_cofactor_7680]; rfl
private theorem block_cofactor_8192 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (8192+d))=(921856, 7787378432, 8165649509894400, 69000439487654131200) := by decide +kernel
private theorem cofactor_8704 : moments 1048575 1800 8704=(14051552, 67223566652, 70488939245641200, 413992946350172905950) := by
  calc
    _ = moments 1048575 1800 8192 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (8192+d) := madd _ _ 8192 512
    _ = _ := by rw [cofactor_8192,block_cofactor_8192]; rfl
private theorem block_cofactor_8704 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (8704+d))=(921856, 8259368704, 8660566709356800, 77615462616584025600) := by decide +kernel
private theorem cofactor_9216 : moments 1048575 1800 9216=(14973408, 75482935356, 79149505954998000, 491608408966756931550) := by
  calc
    _ = moments 1048575 1800 8704 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (8704+d) := madd _ _ 8704 512
    _ = _ := by rw [cofactor_8704,block_cofactor_8704]; rfl
private theorem block_cofactor_9216 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (9216+d))=(921856, 8731358976, 9155483908819200, 86737280957763417600) := by decide +kernel
private theorem cofactor_9728 : moments 1048575 1800 9728=(15895264, 84214294332, 88304989863817200, 578345689924520349150) := by
  calc
    _ = moments 1048575 1800 9216 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (9216+d) := madd _ _ 9216 512
    _ = _ := by rw [cofactor_9216,block_cofactor_9216]; rfl
private theorem block_cofactor_9728 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (9728+d))=(921856, 9203349248, 9650401108281600, 96365894511192307200) := by decide +kernel
private theorem cofactor_10240 : moments 1048575 1800 10240=(16817120, 93417643580, 97955390972098800, 674711584435712656350) := by
  calc
    _ = moments 1048575 1800 9728 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (9728+d) := madd _ _ 9728 512
    _ = _ := by rw [cofactor_9728,block_cofactor_9728]; rfl
private theorem block_cofactor_10240 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (10240+d))=(921856, 9675339520, 10145318307744000, 106501303276870694400) := by decide +kernel
private theorem cofactor_10752 : moments 1048575 1800 10752=(17738976, 103092983100, 108100709279842800, 781212887712583350750) := by
  calc
    _ = moments 1048575 1800 10240 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (10240+d) := madd _ _ 10240 512
    _ = _ := by rw [cofactor_10240,block_cofactor_10240]; rfl
private theorem block_cofactor_10752 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (10752+d))=(921856, 10147329792, 10640235507206400, 117143507254798579200) := by decide +kernel
private theorem cofactor_11264 : moments 1048575 1800 11264=(18660832, 113240312892, 118740944787049200, 898356394967381929950) := by
  calc
    _ = moments 1048575 1800 10752 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (10752+d) := madd _ _ 10752 512
    _ = _ := by rw [cofactor_10752,block_cofactor_10752]; rfl
private theorem block_cofactor_11264 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (11264+d))=(921856, 10619320064, 11135152706668800, 128292506444975961600) := by decide +kernel
private theorem cofactor_11776 : moments 1048575 1800 11776=(19582688, 123859632956, 129876097493718000, 1026648901412357891550) := by
  calc
    _ = moments 1048575 1800 11264 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (11264+d) := madd _ _ 11264 512
    _ = _ := by rw [cofactor_11264,block_cofactor_11264]; rfl
private theorem block_cofactor_11776 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (11776+d))=(921856, 11091310336, 11630069906131200, 139948300847402841600) := by decide +kernel
private theorem cofactor_12288 : moments 1048575 1800 12288=(20504544, 134950943292, 141506167399849200, 1166597202259760733150) := by
  calc
    _ = moments 1048575 1800 11776 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (11776+d) := madd _ _ 11776 512
    _ = _ := by rw [cofactor_11776,block_cofactor_11776]; rfl
private theorem block_cofactor_12288 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (12288+d))=(921856, 11563300608, 12124987105593600, 152110890462079219200) := by decide +kernel
private theorem cofactor_12800 : moments 1048575 1800 12800=(21426400, 146514243900, 153631154505442800, 1318708092721839952350) := by
  calc
    _ = moments 1048575 1800 12288 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (12288+d) := madd _ _ 12288 512
    _ = _ := by rw [cofactor_12288,block_cofactor_12288]; rfl
private theorem block_cofactor_12800 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (12800+d))=(921856, 12035290880, 12619904305056000, 164780275289005094400) := by decide +kernel
private theorem cofactor_13312 : moments 1048575 1800 13312=(22348256, 158549534780, 166251058810498800, 1483488368010845046750) := by
  calc
    _ = moments 1048575 1800 12800 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (12800+d) := madd _ _ 12800 512
    _ = _ := by rw [cofactor_12800,block_cofactor_12800]; rfl
private theorem block_cofactor_13312 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (13312+d))=(921856, 12507281152, 13114821504518400, 177956455328180467200) := by decide +kernel
private theorem cofactor_13824 : moments 1048575 1800 13824=(23270112, 171056815932, 179365880315017200, 1661444823339025513950) := by
  calc
    _ = moments 1048575 1800 13312 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (13312+d) := madd _ _ 13312 512
    _ = _ := by rw [cofactor_13312,block_cofactor_13312]; rfl
private theorem block_cofactor_13824 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (13824+d))=(921856, 12979271424, 13609738703980800, 191639430579605337600) := by decide +kernel
private theorem cofactor_14336 : moments 1048575 1800 14336=(24191968, 184036087356, 192975619018998000, 1853084253918630851550) := by
  calc
    _ = moments 1048575 1800 13824 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (13824+d) := madd _ _ 13824 512
    _ = _ := by rw [cofactor_13824,block_cofactor_13824]; rfl
private theorem block_cofactor_14336 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (14336+d))=(921856, 13451261696, 14104655903443200, 205829201043279705600) := by decide +kernel
private theorem cofactor_14848 : moments 1048575 1800 14848=(25113824, 197487349052, 207080274922441200, 2058913454961910557150) := by
  calc
    _ = moments 1048575 1800 14336 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (14336+d) := madd _ _ 14336 512
    _ = _ := by rw [cofactor_14336,block_cofactor_14336]; rfl
private theorem block_cofactor_14848 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (14848+d))=(921856, 13923251968, 14599573102905600, 220525766719203571200) := by decide +kernel
private theorem cofactor_15360 : moments 1048575 1800 15360=(26035680, 211410601020, 221679848025346800, 2279439221681114128350) := by
  calc
    _ = moments 1048575 1800 14848 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (14848+d) := madd _ _ 14848 512
    _ = _ := by rw [cofactor_14848,block_cofactor_14848]; rfl
private theorem block_cofactor_15360 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (15360+d))=(921856, 14395242240, 15094490302368000, 235729127607376934400) := by decide +kernel
private theorem cofactor_15872 : moments 1048575 1800 15872=(26957536, 225805843260, 236774338327714800, 2515168349288491062750) := by
  calc
    _ = moments 1048575 1800 15360 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (15360+d) := madd _ _ 15360 512
    _ = _ := by rw [cofactor_15360,block_cofactor_15360]; rfl
private theorem block_cofactor_15872 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (15872+d))=(921856, 14867232512, 15589407501830400, 251439283707799795200) := by decide +kernel
private theorem cofactor_16384 : moments 1048575 1800 16384=(27879392, 240673075772, 252363745829545200, 2766607632996290857950) := by
  calc
    _ = moments 1048575 1800 15872 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (15872+d) := madd _ _ 15872 512
    _ = _ := by rw [cofactor_15872,block_cofactor_15872]; rfl
private theorem block_cofactor_16384 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (16384+d))=(921856, 15339222784, 16084324701292800, 267656235020472153600) := by decide +kernel
private theorem cofactor_16896 : moments 1048575 1800 16896=(28801248, 256012298556, 268448070530838000, 3034263868016763011550) := by
  calc
    _ = moments 1048575 1800 16384 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (16384+d) := madd _ _ 16384 512
    _ = _ := by rw [cofactor_16384,block_cofactor_16384]; rfl
private theorem block_cofactor_16896 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (16896+d))=(921856, 15811213056, 16579241900755200, 284379981545394009600) := by decide +kernel
private theorem cofactor_17408 : moments 1048575 1800 17408=(29723104, 271823511612, 285027312431593200, 3318643849562157021150) := by
  calc
    _ = moments 1048575 1800 16896 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (16896+d) := madd _ _ 16896 512
    _ = _ := by rw [cofactor_16896,block_cofactor_16896]; rfl
private theorem block_cofactor_17408 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (17408+d))=(921856, 16283203328, 17074159100217600, 301610523282565363200) := by decide +kernel
private theorem cofactor_17920 : moments 1048575 1800 17920=(30644960, 288106714940, 302101471531810800, 3620254372844722384350) := by
  calc
    _ = moments 1048575 1800 17408 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (17408+d) := madd _ _ 17408 512
    _ = _ := by rw [cofactor_17408,block_cofactor_17408]; rfl
private theorem block_cofactor_17920 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (17920+d))=(921856, 16755193600, 17569076299680000, 319347860231986214400) := by decide +kernel
private theorem cofactor_18432 : moments 1048575 1800 18432=(31566816, 304861908540, 319670547831490800, 3939602233076708598750) := by
  calc
    _ = moments 1048575 1800 17920 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (17920+d) := madd _ _ 17920 512
    _ = _ := by rw [cofactor_17920,block_cofactor_17920]; rfl
private theorem block_cofactor_18432 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (18432+d))=(921856, 17227183872, 18063993499142400, 337591992393656563200) := by decide +kernel
private theorem cofactor_18944 : moments 1048575 1800 18944=(32488672, 322089092412, 337734541330633200, 4277194225470365161950) := by
  calc
    _ = moments 1048575 1800 18432 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (18432+d) := madd _ _ 18432 512
    _ = _ := by rw [cofactor_18432,block_cofactor_18432]; rfl
private theorem block_cofactor_18944 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (18944+d))=(921856, 17699174144, 18558910698604800, 356342919767576409600) := by decide +kernel
private theorem cofactor_19456 : moments 1048575 1800 19456=(33410528, 339788266556, 356293452029238000, 4633537145237941571550) := by
  calc
    _ = moments 1048575 1800 18944 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (18944+d) := madd _ _ 18944 512
    _ = _ := by rw [cofactor_18944,block_cofactor_18944]; rfl
private theorem block_cofactor_19456 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (19456+d))=(921856, 18171164416, 19053827898067200, 375600642353745753600) := by decide +kernel
private theorem cofactor_19968 : moments 1048575 1800 19968=(34332384, 357959430972, 375347279927305200, 5009137787591687325150) := by
  calc
    _ = moments 1048575 1800 19456 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (19456+d) := madd _ _ 19456 512
    _ = _ := by rw [cofactor_19456,block_cofactor_19456]; rfl
private theorem block_cofactor_19968 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (19968+d))=(921856, 18643154688, 19548745097529600, 395365160152164595200) := by decide +kernel
private theorem cofactor_20480 : moments 1048575 1800 20480=(35254240, 376602585660, 394896025024834800, 5404502947743851920350) := by
  calc
    _ = moments 1048575 1800 19968 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (19968+d) := madd _ _ 19968 512
    _ = _ := by rw [cofactor_19968,block_cofactor_19968]; rfl
private theorem block_cofactor_20480 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (20480+d))=(921856, 19115144960, 20043662296992000, 415636473162832934400) := by decide +kernel
private theorem cofactor_20992 : moments 1048575 1800 20992=(36176096, 395717730620, 414939687321826800, 5820139420906684854750) := by
  calc
    _ = moments 1048575 1800 20480 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (20480+d) := madd _ _ 20480 512
    _ = _ := by rw [cofactor_20480,block_cofactor_20480]; rfl
private theorem block_cofactor_20992 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (20992+d))=(921856, 19587135232, 20538579496454400, 436414581385750771200) := by decide +kernel
private theorem cofactor_21504 : moments 1048575 1800 21504=(37097952, 415304865852, 435478266818281200, 6256554002292435625950) := by
  calc
    _ = moments 1048575 1800 20992 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (20992+d) := madd _ _ 20992 512
    _ = _ := by rw [cofactor_20992,block_cofactor_20992]; rfl
private theorem block_cofactor_21504 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (21504+d))=(921856, 20059125504, 21033496695916800, 457699484820918105600) := by decide +kernel
private theorem cofactor_22016 : moments 1048575 1800 22016=(38019808, 435363991356, 456511763514198000, 6714253487113353731550) := by
  calc
    _ = moments 1048575 1800 21504 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (21504+d) := madd _ _ 21504 512
    _ = _ := by rw [cofactor_21504,block_cofactor_21504]; rfl
private theorem block_cofactor_22016 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (22016+d))=(921856, 20531115776, 21528413895379200, 479491183468334937600) := by decide +kernel
private theorem cofactor_22528 : moments 1048575 1800 22528=(38941664, 455895107132, 478040177409577200, 7193744670581688669150) := by
  calc
    _ = moments 1048575 1800 22016 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (22016+d) := madd _ _ 22016 512
    _ = _ := by rw [cofactor_22016,block_cofactor_22016]; rfl
private theorem block_cofactor_22528 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (22528+d))=(921856, 21003106048, 22023331094841600, 501789677328001267200) := by decide +kernel
private theorem cofactor_23040 : moments 1048575 1800 23040=(39863520, 476898213180, 500063508504418800, 7695534347909689936350) := by
  calc
    _ = moments 1048575 1800 22528 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (22528+d) := madd _ _ 22528 512
    _ = _ := by rw [cofactor_22528,block_cofactor_22528]; rfl
private theorem block_cofactor_23040 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (23040+d))=(921856, 21475096320, 22518248294304000, 524594966399917094400) := by decide +kernel
private theorem cofactor_23552 : moments 1048575 1800 23552=(40785376, 498373309500, 522581756798722800, 8220129314309607030750) := by
  calc
    _ = moments 1048575 1800 23040 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (23040+d) := madd _ _ 23040 512
    _ = _ := by rw [cofactor_23040,block_cofactor_23040]; rfl
private theorem block_cofactor_23552 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (23552+d))=(921856, 21947086592, 23013165493766400, 547907050684082419200) := by decide +kernel
private theorem cofactor_24064 : moments 1048575 1800 24064=(41707232, 520320396092, 545594922292489200, 8768036364993689449950) := by
  calc
    _ = moments 1048575 1800 23552 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (23552+d) := madd _ _ 23552 512
    _ = _ := by rw [cofactor_23552,block_cofactor_23552]; rfl
private theorem block_cofactor_24064 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (24064+d))=(921856, 22419076864, 23508082693228800, 571725930180497241600) := by decide +kernel
private theorem cofactor_24576 : moments 1048575 1800 24576=(42629088, 542739472956, 569103004985718000, 9339762295174186691550) := by
  calc
    _ = moments 1048575 1800 24064 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (24064+d) := madd _ _ 24064 512
    _ = _ := by rw [cofactor_24064,block_cofactor_24064]; rfl
private theorem block_cofactor_24576 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (24576+d))=(921856, 22891067136, 24002999892691200, 596051604889161561600) := by decide +kernel
private theorem cofactor_25088 : moments 1048575 1800 25088=(43550944, 565630540092, 593106004878409200, 9935813900063348253150) := by
  calc
    _ = moments 1048575 1800 24576 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (24576+d) := madd _ _ 24576 512
    _ = _ := by rw [cofactor_24576,block_cofactor_24576]; rfl
private theorem block_cofactor_25088 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (25088+d))=(921856, 23363057408, 24497917092153600, 620884074810075379200) := by decide +kernel
private theorem cofactor_25600 : moments 1048575 1800 25600=(44472800, 588993597500, 617603921970562800, 10556697974873423632350) := by
  calc
    _ = moments 1048575 1800 25088 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (25088+d) := madd _ _ 25088 512
    _ = _ := by rw [cofactor_25088,block_cofactor_25088]; rfl
private theorem block_cofactor_25600 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (25600+d))=(921856, 23835047680, 24992834291616000, 646223339943238694400) := by decide +kernel
private theorem cofactor_26112 : moments 1048575 1800 26112=(45394656, 612828645180, 642596756262178800, 11202921314816662326750) := by
  calc
    _ = moments 1048575 1800 25600 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (25600+d) := madd _ _ 25600 512
    _ = _ := by rw [cofactor_25600,block_cofactor_25600]; rfl
private theorem block_cofactor_26112 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (26112+d))=(921856, 24307037952, 25487751491078400, 672069400288651507200) := by decide +kernel
private theorem cofactor_26624 : moments 1048575 1800 26624=(46316512, 637135683132, 668084507753257200, 11874990715105313833950) := by
  calc
    _ = moments 1048575 1800 26112 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (26112+d) := madd _ _ 26112 512
    _ = _ := by rw [cofactor_26112,block_cofactor_26112]; rfl
private theorem block_cofactor_26624 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (26624+d))=(921856, 24779028224, 25982668690540800, 698422255846313817600) := by decide +kernel
private theorem cofactor_27136 : moments 1048575 1800 27136=(47238368, 661914711356, 694067176443798000, 12573412970951627651550) := by
  calc
    _ = moments 1048575 1800 26624 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (26624+d) := madd _ _ 26624 512
    _ = _ := by rw [cofactor_26624,block_cofactor_26624]; rfl
private theorem block_cofactor_27136 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (27136+d))=(921856, 25251018496, 26477585890003200, 725281906616225625600) := by decide +kernel
private theorem cofactor_27648 : moments 1048575 1800 27648=(48160224, 687165729852, 720544762333801200, 13298694877567853277150) := by
  calc
    _ = moments 1048575 1800 27136 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (27136+d) := madd _ _ 27136 512
    _ = _ := by rw [cofactor_27136,block_cofactor_27136]; rfl
private theorem block_cofactor_27648 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (27648+d))=(921856, 25723008768, 26972503089465600, 752648352598386931200) := by decide +kernel
private theorem cofactor_28160 : moments 1048575 1800 28160=(49082080, 712888738620, 747517265423266800, 14051343230166240208350) := by
  calc
    _ = moments 1048575 1800 27648 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (27648+d) := madd _ _ 27648 512
    _ = _ := by rw [cofactor_27648,block_cofactor_27648]; rfl
private theorem block_cofactor_28160 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (28160+d))=(921856, 26194999040, 27467420288928000, 780521593792797734400) := by decide +kernel
private theorem cofactor_28672 : moments 1048575 1800 28672=(50003936, 739083737660, 774984685712194800, 14831864823959037942750) := by
  calc
    _ = moments 1048575 1800 28160 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (28160+d) := madd _ _ 28160 512
    _ = _ := by rw [cofactor_28160,block_cofactor_28160]; rfl
private theorem block_cofactor_28672 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (28672+d))=(921856, 26666989312, 27962337488390400, 808901630199458035200) := by decide +kernel
private theorem cofactor_29184 : moments 1048575 1800 29184=(50925792, 765750726972, 802947023200585200, 15640766454158495977950) := by
  calc
    _ = moments 1048575 1800 28672 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (28672+d) := madd _ _ 28672 512
    _ = _ := by rw [cofactor_28672,block_cofactor_28672]; rfl
private theorem block_cofactor_29184 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (29184+d))=(921856, 27138979584, 28457254687852800, 837788461818367833600) := by decide +kernel
private theorem cofactor_29696 : moments 1048575 1800 29696=(51847648, 792889706556, 831404277888438000, 16478554915976863811550) := by
  calc
    _ = moments 1048575 1800 29184 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (29184+d) := madd _ _ 29184 512
    _ = _ := by rw [cofactor_29184,block_cofactor_29184]; rfl
private theorem block_cofactor_29696 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (29696+d))=(921856, 27610969856, 28952171887315200, 867182088649527129600) := by decide +kernel
private theorem cofactor_30208 : moments 1048575 1800 30208=(52769504, 820500676412, 860356449775753200, 17345737004626390941150) := by
  calc
    _ = moments 1048575 1800 29696 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (29696+d) := madd _ _ 29696 512
    _ = _ := by rw [cofactor_29696,block_cofactor_29696]; rfl
private theorem block_cofactor_30208 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (30208+d))=(921856, 28082960128, 29447089086777600, 897082510692935923200) := by decide +kernel
private theorem cofactor_30720 : moments 1048575 1800 30720=(53691360, 848583636540, 889803538862530800, 18242819515319326864350) := by
  calc
    _ = moments 1048575 1800 30208 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (30208+d) := madd _ _ 30208 512
    _ = _ := by rw [cofactor_30208,block_cofactor_30208]; rfl
private theorem block_cofactor_30720 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (30720+d))=(921856, 28554950400, 29942006286240000, 927489727948594214400) := by decide +kernel
private theorem cofactor_31232 : moments 1048575 1800 31232=(54613216, 877138586940, 919745545148770800, 19170309243267921078750) := by
  calc
    _ = moments 1048575 1800 30720 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (30720+d) := madd _ _ 30720 512
    _ = _ := by rw [cofactor_30720,block_cofactor_30720]; rfl
private theorem block_cofactor_31232 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (31232+d))=(921856, 29026940672, 30436923485702400, 958403740416502003200) := by decide +kernel
private theorem cofactor_31744 : moments 1048575 1800 31744=(55535072, 906165527612, 950182468634473200, 20128712983684423081950) := by
  calc
    _ = moments 1048575 1800 31232 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (31232+d) := madd _ _ 31232 512
    _ = _ := by rw [cofactor_31232,block_cofactor_31232]; rfl
private theorem block_cofactor_31744 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (31744+d))=(921856, 29498930944, 30931840685164800, 989824548096659289600) := by decide +kernel
private theorem cofactor_32256 : moments 1048575 1800 32256=(56456928, 935664458556, 981114309319638000, 21118537531781082371550) := by
  calc
    _ = moments 1048575 1800 31744 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (31744+d) := madd _ _ 31744 512
    _ = _ := by rw [cofactor_31744,block_cofactor_31744]; rfl
private theorem block_cofactor_32256 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (32256+d))=(921856, 29970921216, 31426757884627200, 1021752150989066073600) := by decide +kernel
private theorem cofactor_32768 : moments 1048575 1800 32768=(57378784, 965635379772, 1012541067204265200, 22140289682770148445150) := by
  calc
    _ = moments 1048575 1800 32256 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (32256+d) := madd _ _ 32256 512
    _ = _ := by rw [cofactor_32256,block_cofactor_32256]; rfl
private theorem block_cofactor_32768 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (32768+d))=(921856, 30442911488, 31921675084089600, 1054186549093722355200) := by decide +kernel
private theorem cofactor_33280 : moments 1048575 1800 33280=(58300640, 996078291260, 1044462742288354800, 23194476231863870800350) := by
  calc
    _ = moments 1048575 1800 32768 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (32768+d) := madd _ _ 32768 512
    _ = _ := by rw [cofactor_32768,block_cofactor_32768]; rfl
private theorem block_cofactor_33280 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (33280+d))=(921856, 30914901760, 32416592283552000, 1087127742410628134400) := by decide +kernel
private theorem cofactor_33792 : moments 1048575 1800 33792=(59222496, 1026993193020, 1076879334571906800, 24281603974274498934750) := by
  calc
    _ = moments 1048575 1800 33280 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (33280+d) := madd _ _ 33280 512
    _ = _ := by rw [cofactor_33280,block_cofactor_33280]; rfl
private theorem block_cofactor_33792 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (33792+d))=(921856, 31386892032, 32911509483014400, 1120575730939783411200) := by decide +kernel
private theorem cofactor_34304 : moments 1048575 1800 34304=(60144352, 1058380085052, 1109790844054921200, 25402179705214282345950) := by
  calc
    _ = moments 1048575 1800 33792 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (33792+d) := madd _ _ 33792 512
    _ = _ := by rw [cofactor_33792,block_cofactor_33792]; rfl
private theorem block_cofactor_34304 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (34304+d))=(921856, 31858882304, 33406426682476800, 1154530514681188185600) := by decide +kernel
private theorem cofactor_34816 : moments 1048575 1800 34816=(61066208, 1090238967356, 1143197270737398000, 26556710219895470531550) := by
  calc
    _ = moments 1048575 1800 34304 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (34304+d) := madd _ _ 34304 512
    _ = _ := by rw [cofactor_34304,block_cofactor_34304]; rfl
private theorem block_cofactor_34816 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (34816+d))=(921856, 32330872576, 33901343881939200, 1188992093634842457600) := by decide +kernel
private theorem cofactor_35328 : moments 1048575 1800 35328=(61988064, 1122569839932, 1177098614619337200, 27745702313530312989150) := by
  calc
    _ = moments 1048575 1800 34816 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (34816+d) := madd _ _ 34816 512
    _ = _ := by rw [cofactor_34816,block_cofactor_34816]; rfl
private theorem block_cofactor_35328 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (35328+d))=(921856, 32802862848, 34396261081401600, 1223960467800746227200) := by decide +kernel
private theorem cofactor_35840 : moments 1048575 1800 35840=(62909920, 1155372702780, 1211494875700738800, 28969662781331059216350) := by
  calc
    _ = moments 1048575 1800 35328 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (35328+d) := madd _ _ 35328 512
    _ = _ := by rw [cofactor_35328,block_cofactor_35328]; rfl
private theorem block_cofactor_35840 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (35840+d))=(921856, 33274853120, 34891178280864000, 1259435637178899494400) := by decide +kernel
private theorem cofactor_36352 : moments 1048575 1800 36352=(63831776, 1188647555900, 1246386053981602800, 30229098418509958710750) := by
  calc
    _ = moments 1048575 1800 35840 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (35840+d) := madd _ _ 35840 512
    _ = _ := by rw [cofactor_35840,block_cofactor_35840]; rfl
private theorem block_cofactor_36352 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (36352+d))=(921856, 33746843392, 35386095480326400, 1295417601769302259200) := by decide +kernel
private theorem cofactor_36864 : moments 1048575 1800 36864=(64753632, 1222394399292, 1281772149461929200, 31524516020279260969950) := by
  calc
    _ = moments 1048575 1800 36352 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (36352+d) := madd _ _ 36352 512
    _ = _ := by rw [cofactor_36352,block_cofactor_36352]; rfl
private theorem block_cofactor_36864 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (36864+d))=(921856, 34218833664, 35881012679788800, 1331906361571954521600) := by decide +kernel
private theorem cofactor_37376 : moments 1048575 1800 37376=(65675488, 1256613232956, 1317653162141718000, 32856422381851215491550) := by
  calc
    _ = moments 1048575 1800 36864 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (36864+d) := madd _ _ 36864 512
    _ = _ := by rw [cofactor_36864,block_cofactor_36864]; rfl
private theorem block_cofactor_37376 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (37376+d))=(921856, 34690823936, 36375929879251200, 1368901916586856281600) := by decide +kernel
private theorem cofactor_37888 : moments 1048575 1800 37888=(66597344, 1291304056892, 1354029092020969200, 34225324298438071773150) := by
  calc
    _ = moments 1048575 1800 37376 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (37376+d) := madd _ _ 37376 512
    _ = _ := by rw [cofactor_37376,block_cofactor_37376]; rfl
private theorem block_cofactor_37888 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (37888+d))=(921856, 35162814208, 36870847078713600, 1406404266814007539200) := by decide +kernel
private theorem cofactor_38400 : moments 1048575 1800 38400=(67519200, 1326466871100, 1390899939099682800, 35631728565252079312350) := by
  calc
    _ = moments 1048575 1800 37888 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (37888+d) := madd _ _ 37888 512
    _ = _ := by rw [cofactor_37888,block_cofactor_37888]; rfl
private theorem block_cofactor_38400 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (38400+d))=(921856, 35634804480, 37365764278176000, 1444413412253408294400) := by decide +kernel
private theorem cofactor_38912 : moments 1048575 1800 38912=(68441056, 1362101675580, 1428265703377858800, 37076141977505487606750) := by
  calc
    _ = moments 1048575 1800 38400 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (38400+d) := madd _ _ 38400 512
    _ = _ := by rw [cofactor_38400,block_cofactor_38400]; rfl
private theorem block_cofactor_38912 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (38912+d))=(921856, 36106794752, 37860681477638400, 1482929352905058547200) := by decide +kernel
private theorem cofactor_39424 : moments 1048575 1800 39424=(69362912, 1398208470332, 1466126384855497200, 38559071330410546153950) := by
  calc
    _ = moments 1048575 1800 38912 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (38912+d) := madd _ _ 38912 512
    _ = _ := by rw [cofactor_38912,block_cofactor_38912]; rfl
private theorem block_cofactor_39424 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (39424+d))=(921856, 36578785024, 38355598677100800, 1521952088768958297600) := by decide +kernel
private theorem cofactor_39936 : moments 1048575 1800 39936=(70284768, 1434787255356, 1504481983532598000, 40081023419179504451550) := by
  calc
    _ = moments 1048575 1800 39424 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (39424+d) := madd _ _ 39424 512
    _ = _ := by rw [cofactor_39424,block_cofactor_39424]; rfl
private theorem block_cofactor_39936 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (39936+d))=(921856, 37050775296, 38850515876563200, 1561481619845107545600) := by decide +kernel
private theorem cofactor_40448 : moments 1048575 1800 40448=(71206624, 1471838030652, 1543332499409161200, 41642505039024611997150) := by
  calc
    _ = moments 1048575 1800 39936 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (39936+d) := madd _ _ 39936 512
    _ = _ := by rw [cofactor_39936,block_cofactor_39936]; rfl
private theorem block_cofactor_40448 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (40448+d))=(921856, 37522765568, 39345433076025600, 1601517946133506291200) := by decide +kernel
private theorem cofactor_40960 : moments 1048575 1800 40960=(72128480, 1509360796220, 1582677932485186800, 43244022985158118288350) := by
  calc
    _ = moments 1048575 1800 40448 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (40448+d) := madd _ _ 40448 512
    _ = _ := by rw [cofactor_40448,block_cofactor_40448]; rfl
private theorem block_cofactor_40960 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (40960+d))=(921856, 37994755840, 39840350275488000, 1642061067634154534400) := by decide +kernel
private theorem cofactor_41472 : moments 1048575 1800 41472=(73050336, 1547355552060, 1622518282760674800, 44886084052792272822750) := by
  calc
    _ = moments 1048575 1800 40960 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (40960+d) := madd _ _ 40960 512
    _ = _ := by rw [cofactor_40960,block_cofactor_40960]; rfl
private theorem block_cofactor_41472 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (41472+d))=(921856, 38466746112, 40335267474950400, 1683110984347052275200) := by decide +kernel
private theorem cofactor_41984 : moments 1048575 1800 41984=(73972192, 1585822298172, 1662853550235625200, 46569195037139325097950) := by
  calc
    _ = moments 1048575 1800 41472 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (41472+d) := madd _ _ 41472 512
    _ = _ := by rw [cofactor_41472,block_cofactor_41472]; rfl
private theorem block_cofactor_41984 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (41984+d))=(921856, 38938736384, 40830184674412800, 1724667696272199513600) := by decide +kernel
private theorem cofactor_42496 : moments 1048575 1800 42496=(74894048, 1624761034556, 1703683734910038000, 48293862733411524611550) := by
  calc
    _ = moments 1048575 1800 41984 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (41984+d) := madd _ _ 41984 512
    _ = _ := by rw [cofactor_41984,block_cofactor_41984]; rfl
private theorem block_cofactor_42496 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (42496+d))=(921856, 39410726656, 41325101873875200, 1766731203409596249600) := by decide +kernel
private theorem cofactor_43008 : moments 1048575 1800 43008=(75815904, 1664171761212, 1745008836783913200, 50060593936821120861150) := by
  calc
    _ = moments 1048575 1800 42496 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (42496+d) := madd _ _ 42496 512
    _ = _ := by rw [cofactor_42496,block_cofactor_42496]; rfl
private theorem block_cofactor_43008 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (43008+d))=(921856, 39882716928, 41820019073337600, 1809301505759242483200) := by decide +kernel
private theorem cofactor_43520 : moments 1048575 1800 43520=(76737760, 1704054478140, 1786828855857250800, 51869895442580363344350) := by
  calc
    _ = moments 1048575 1800 43008 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (43008+d) := madd _ _ 43008 512
    _ = _ := by rw [cofactor_43008,block_cofactor_43008]; rfl
private theorem block_cofactor_43520 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (43520+d))=(921856, 40354707200, 42314936272800000, 1852378603321138214400) := by decide +kernel
private theorem cofactor_44032 : moments 1048575 1800 44032=(77659616, 1744409185340, 1829143792130050800, 53722274045901501558750) := by
  calc
    _ = moments 1048575 1800 43520 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (43520+d) := madd _ _ 43520 512
    _ = _ := by rw [cofactor_43520,block_cofactor_43520]; rfl
private theorem block_cofactor_44032 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (44032+d))=(921856, 40826697472, 42809853472262400, 1895962496095283443200) := by decide +kernel
private theorem cofactor_44544 : moments 1048575 1800 44544=(78581472, 1785235882812, 1871953645602313200, 55618236541996785001950) := by
  calc
    _ = moments 1048575 1800 44032 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (44032+d) := madd _ _ 44032 512
    _ = _ := by rw [cofactor_44032,block_cofactor_44032]; rfl
private theorem block_cofactor_44544 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (44544+d))=(921856, 41298687744, 43304770671724800, 1940053184081678169600) := by decide +kernel
private theorem cofactor_45056 : moments 1048575 1800 45056=(79503328, 1826534570556, 1915258416274038000, 57558289726078463171550) := by
  calc
    _ = moments 1048575 1800 44544 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (44544+d) := madd _ _ 44544 512
    _ = _ := by rw [cofactor_44544,block_cofactor_44544]; rfl
private theorem block_cofactor_45056 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (45056+d))=(921856, 41770678016, 43799687871187200, 1984650667280322393600) := by decide +kernel
private theorem cofactor_45568 : moments 1048575 1800 45568=(80425184, 1868305248572, 1959058104145225200, 59542940393358785565150) := by
  calc
    _ = moments 1048575 1800 45056 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (45056+d) := madd _ _ 45056 512
    _ = _ := by rw [cofactor_45056,block_cofactor_45056]; rfl
private theorem block_cofactor_45568 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (45568+d))=(921856, 42242668288, 44294605070649600, 2029754945691216115200) := by decide +kernel
private theorem cofactor_46080 : moments 1048575 1800 46080=(81347040, 1910547916860, 2003352709215874800, 61572695339050001680350) := by
  calc
    _ = moments 1048575 1800 45568 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (45568+d) := madd _ _ 45568 512
    _ = _ := by rw [cofactor_45568,block_cofactor_45568]; rfl
private theorem block_cofactor_46080 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (46080+d))=(921856, 42714658560, 44789522270112000, 2075366019314359334400) := by decide +kernel
private theorem cofactor_46592 : moments 1048575 1800 46592=(82268896, 1953262575420, 2048142231485986800, 63648061358364361014750) := by
  calc
    _ = moments 1048575 1800 46080 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (46080+d) := madd _ _ 46080 512
    _ = _ := by rw [cofactor_46080,block_cofactor_46080]; rfl
private theorem block_cofactor_46592 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (46592+d))=(921856, 43186648832, 45284439469574400, 2121483888149752051200) := by decide +kernel
private theorem cofactor_47104 : moments 1048575 1800 47104=(83190752, 1996449224252, 2093426670955561200, 65769545246514113065950) := by
  calc
    _ = moments 1048575 1800 46592 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (46592+d) := madd _ _ 46592 512
    _ = _ := by rw [cofactor_46592,block_cofactor_46592]; rfl
private theorem block_cofactor_47104 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (47104+d))=(921856, 43658639104, 45779356669036800, 2168108552197394265600) := by decide +kernel
private theorem cofactor_47616 : moments 1048575 1800 47616=(84112608, 2040107863356, 2139206027624598000, 67937653798711507331550) := by
  calc
    _ = moments 1048575 1800 47104 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (47104+d) := madd _ _ 47104 512
    _ = _ := by rw [cofactor_47104,block_cofactor_47104]; rfl
private theorem block_cofactor_47616 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (47616+d))=(921856, 44130629376, 46274273868499200, 2215240011457285977600) := by decide +kernel
private theorem cofactor_48128 : moments 1048575 1800 48128=(85034464, 2084238492732, 2185480301493097200, 70152893810168793309150) := by
  calc
    _ = moments 1048575 1800 47616 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (47616+d) := madd _ _ 47616 512
    _ = _ := by rw [cofactor_47616,block_cofactor_47616]; rfl
private theorem block_cofactor_48128 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (48128+d))=(921856, 44602619648, 46769191067961600, 2262878265929427187200) := by decide +kernel
private theorem cofactor_48640 : moments 1048575 1800 48640=(85956320, 2128841112380, 2232249492561058800, 72415772076098220496350) := by
  calc
    _ = moments 1048575 1800 48128 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (48128+d) := madd _ _ 48128 512
    _ = _ := by rw [cofactor_48128,block_cofactor_48128]; rfl
private theorem block_cofactor_48640 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (48640+d))=(921856, 45074609920, 47264108267424000, 2311023315613817894400) := by decide +kernel
private theorem cofactor_49152 : moments 1048575 1800 49152=(86878176, 2173915722300, 2279513600828482800, 74726795391712038390750) := by
  calc
    _ = moments 1048575 1800 48640 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (48640+d) := madd _ _ 48640 512
    _ = _ := by rw [cofactor_48640,block_cofactor_48640]; rfl
private theorem block_cofactor_49152 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (49152+d))=(921856, 45546600192, 47759025466886400, 2359675160510458099200) := by decide +kernel
private theorem cofactor_49664 : moments 1048575 1800 49664=(87800032, 2219462322492, 2327272626295369200, 77086470552222496489950) := by
  calc
    _ = moments 1048575 1800 49152 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (49152+d) := madd _ _ 49152 512
    _ = _ := by rw [cofactor_49152,block_cofactor_49152]; rfl
private theorem block_cofactor_49664 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (49664+d))=(921856, 46018590464, 48253942666348800, 2408833800619347801600) := by decide +kernel
private theorem cofactor_50176 : moments 1048575 1800 50176=(88721888, 2265480912956, 2375526568961718000, 79495304352841844291550) := by
  calc
    _ = moments 1048575 1800 49664 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (49664+d) := madd _ _ 49664 512
    _ = _ := by rw [cofactor_49664,block_cofactor_49664]; rfl
private theorem block_cofactor_50176 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (50176+d))=(921856, 46490580736, 48748859865811200, 2458499235940487001600) := by decide +kernel
private theorem cofactor_50688 : moments 1048575 1800 50688=(89643744, 2311971493692, 2424275428827529200, 81953803588782331293150) := by
  calc
    _ = moments 1048575 1800 50176 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (50176+d) := madd _ _ 50176 512
    _ = _ := by rw [cofactor_50176,block_cofactor_50176]; rfl
private theorem block_cofactor_50688 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (50688+d))=(921856, 46962571008, 49243777065273600, 2508671466473875699200) := by decide +kernel
private theorem cofactor_51200 : moments 1048575 1800 51200=(90565600, 2358934064700, 2473519205892802800, 84462475055256206992350) := by
  calc
    _ = moments 1048575 1800 50688 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (50688+d) := madd _ _ 50688 512
    _ = _ := by rw [cofactor_50688,block_cofactor_50688]; rfl
private theorem block_cofactor_51200 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (51200+d))=(921856, 47434561280, 49738694264736000, 2559350492219513894400) := by decide +kernel
private theorem cofactor_51712 : moments 1048575 1800 51712=(91487456, 2406368625980, 2523257900157538800, 87021825547475720886750) := by
  calc
    _ = moments 1048575 1800 51200 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (51200+d) := madd _ _ 51200 512
    _ = _ := by rw [cofactor_51200,block_cofactor_51200]; rfl
private theorem block_cofactor_51712 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (51712+d))=(921856, 47906551552, 50233611464198400, 2610536313177401587200) := by decide +kernel
private theorem cofactor_52224 : moments 1048575 1800 52224=(92409312, 2454275177532, 2573491511621737200, 89632361860653122473950) := by
  calc
    _ = moments 1048575 1800 51712 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (51712+d) := madd _ _ 51712 512
    _ = _ := by rw [cofactor_51712,block_cofactor_51712]; rfl
private theorem block_cofactor_52224 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (52224+d))=(921856, 48378541824, 50728528663660800, 2662228929347538777600) := by decide +kernel
private theorem cofactor_52736 : moments 1048575 1800 52736=(93331168, 2502653719356, 2624220040285398000, 92294590790000661251550) := by
  calc
    _ = moments 1048575 1800 52224 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (52224+d) := madd _ _ 52224 512
    _ = _ := by rw [cofactor_52224,block_cofactor_52224]; rfl
private theorem block_cofactor_52736 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (52736+d))=(921856, 48850532096, 51223445863123200, 2714428340729925465600) := by decide +kernel
private theorem cofactor_53248 : moments 1048575 1800 53248=(94253024, 2551504251452, 2675443486148521200, 95009019130730586717150) := by
  calc
    _ = moments 1048575 1800 52736 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (52736+d) := madd _ _ 52736 512
    _ = _ := by rw [cofactor_52736,block_cofactor_52736]; rfl
private theorem block_cofactor_53248 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (53248+d))=(921856, 49322522368, 51718363062585600, 2767134547324561651200) := by decide +kernel
private theorem cofactor_53760 : moments 1048575 1800 53760=(95174880, 2600826773820, 2727161849211106800, 97776153678055148368350) := by
  calc
    _ = moments 1048575 1800 53248 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (53248+d) := madd _ _ 53248 512
    _ = _ := by rw [cofactor_53248,block_cofactor_53248]; rfl
private theorem block_cofactor_53760 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (53760+d))=(921856, 49794512640, 52213280262048000, 2820347549131447334400) := by decide +kernel
private theorem cofactor_54272 : moments 1048575 1800 54272=(96096736, 2650621286460, 2779375129473154800, 100596501227186595702750) := by
  calc
    _ = moments 1048575 1800 53760 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (53760+d) := madd _ _ 53760 512
    _ = _ := by rw [cofactor_53760,block_cofactor_53760]; rfl
private theorem block_cofactor_54272 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (54272+d))=(921856, 50266502912, 52708197461510400, 2874067346150582515200) := by decide +kernel
private theorem cofactor_54784 : moments 1048575 1800 54784=(97018592, 2700887789372, 2832083326934665200, 103470568573337178217950) := by
  calc
    _ = moments 1048575 1800 54272 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (54272+d) := madd _ _ 54272 512
    _ = _ := by rw [cofactor_54272,block_cofactor_54272]; rfl
private theorem block_cofactor_54784 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (54784+d))=(921856, 50738493184, 53203114660972800, 2928293938381967193600) := by decide +kernel
private theorem cofactor_55296 : moments 1048575 1800 55296=(97940448, 2751626282556, 2885286441595638000, 106398862511719145411550) := by
  calc
    _ = moments 1048575 1800 54784 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (54784+d) := madd _ _ 54784 512
    _ = _ := by rw [cofactor_54784,block_cofactor_54784]; rfl
private theorem block_cofactor_55296 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (55296+d))=(921856, 51210483456, 53698031860435200, 2983027325825601369600) := by decide +kernel
private theorem cofactor_55808 : moments 1048575 1800 55808=(98862304, 2802836766012, 2938984473456073200, 109381889837544746781150) := by
  calc
    _ = moments 1048575 1800 55296 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (55296+d) := madd _ _ 55296 512
    _ = _ := by rw [cofactor_55296,block_cofactor_55296]; rfl
private theorem block_cofactor_55808 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (55808+d))=(921856, 51682473728, 54192949059897600, 3038267508481485043200) := by decide +kernel
private theorem cofactor_56320 : moments 1048575 1800 56320=(99784160, 2854519239740, 2993177422515970800, 112420157346026231824350) := by
  calc
    _ = moments 1048575 1800 55808 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (55808+d) := madd _ _ 55808 512
    _ = _ := by rw [cofactor_55808,block_cofactor_55808]; rfl
private theorem block_cofactor_56320 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (56320+d))=(921856, 52154464000, 54687866259360000, 3094014486349618214400) := by decide +kernel
private theorem cofactor_56832 : moments 1048575 1800 56832=(100706016, 2906673703740, 3047865288775330800, 115514171832375850038750) := by
  calc
    _ = moments 1048575 1800 56320 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (56320+d) := madd _ _ 56320 512
    _ = _ := by rw [cofactor_56320,block_cofactor_56320]; rfl
private theorem block_cofactor_56832 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (56832+d))=(921856, 52626454272, 55182783458822400, 3150268259430000883200) := by decide +kernel
private theorem cofactor_57344 : moments 1048575 1800 57344=(101627872, 2959300158012, 3103048072234153200, 118664440091805850921950) := by
  calc
    _ = moments 1048575 1800 56832 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (56832+d) := madd _ _ 56832 512
    _ = _ := by rw [cofactor_56832,block_cofactor_56832]; rfl
private theorem block_cofactor_57344 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (57344+d))=(921856, 53098444544, 55677700658284800, 3207028827722633049600) := by decide +kernel
private theorem cofactor_57856 : moments 1048575 1800 57856=(102549728, 3012398602556, 3158725772892438000, 121871468919528483971550) := by
  calc
    _ = moments 1048575 1800 57344 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (57344+d) := madd _ _ 57344 512
    _ = _ := by rw [cofactor_57344,block_cofactor_57344]; rfl
private theorem block_cofactor_57856 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (57856+d))=(921856, 53570434816, 56172617857747200, 3264296191227514713600) := by decide +kernel
private theorem cofactor_58368 : moments 1048575 1800 58368=(103471584, 3065969037372, 3214898390750185200, 125135765110755998685150) := by
  calc
    _ = moments 1048575 1800 57856 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (57856+d) := madd _ _ 57856 512
    _ = _ := by rw [cofactor_57856,block_cofactor_57856]; rfl
private theorem block_cofactor_58368 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (58368+d))=(921856, 54042425088, 56667535057209600, 3322070349944645875200) := by decide +kernel
private theorem cofactor_58880 : moments 1048575 1800 58880=(104393440, 3120011462460, 3271565925807394800, 128457835460700644560350) := by
  calc
    _ = moments 1048575 1800 58368 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (58368+d) := madd _ _ 58368 512
    _ = _ := by rw [cofactor_58368,block_cofactor_58368]; rfl
private theorem block_cofactor_58880 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (58880+d))=(921856, 54514415360, 57162452256672000, 3380351303874026534400) := by decide +kernel
private theorem cofactor_59392 : moments 1048575 1800 59392=(105315296, 3174525877820, 3328728378064066800, 131838186764574671094750) := by
  calc
    _ = moments 1048575 1800 58880 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (58880+d) := madd _ _ 58880 512
    _ = _ := by rw [cofactor_58880,block_cofactor_58880]; rfl
private theorem block_cofactor_59392 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (59392+d))=(921856, 54986405632, 57657369456134400, 3439139053015656691200) := by decide +kernel
private theorem cofactor_59904 : moments 1048575 1800 59904=(106237152, 3229512283452, 3386385747520201200, 135277325817590327785950) := by
  calc
    _ = moments 1048575 1800 59392 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (59392+d) := madd _ _ 59392 512
    _ = _ := by rw [cofactor_59392,block_cofactor_59392]; rfl
private theorem block_cofactor_59904 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (59904+d))=(921856, 55458395904, 58152286655596800, 3498433597369536345600) := by decide +kernel
private theorem cofactor_60416 : moments 1048575 1800 60416=(107159008, 3284970679356, 3444538034175798000, 138775759414959864131550) := by
  calc
    _ = moments 1048575 1800 59904 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (59904+d) := madd _ _ 59904 512
    _ = _ := by rw [cofactor_59904,block_cofactor_59904]; rfl
private theorem block_cofactor_60416 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (60416+d))=(921856, 55930386176, 58647203855059200, 3558234936935665497600) := by decide +kernel
private theorem cofactor_60928 : moments 1048575 1800 60928=(108080864, 3340901065532, 3503185238030857200, 142333994351895529629150) := by
  calc
    _ = moments 1048575 1800 60416 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (60416+d) := madd _ _ 60416 512
    _ = _ := by rw [cofactor_60416,block_cofactor_60416]; rfl
private theorem block_cofactor_60928 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (60928+d))=(921856, 56402376448, 59142121054521600, 3618543071714044147200) := by decide +kernel
private theorem cofactor_61440 : moments 1048575 1800 61440=(109002720, 3397303441980, 3562327359085378800, 145952537423609573776350) := by
  calc
    _ = moments 1048575 1800 60928 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (60928+d) := madd _ _ 60928 512
    _ = _ := by rw [cofactor_60928,block_cofactor_60928]; rfl
private theorem block_cofactor_61440 : (∑ d∈Finset.range 512, momentsAt 1048575 1800 (61440+d))=(921856, 56874366720, 59637038253984000, 3679358001704672294400) := by decide +kernel
private theorem cofactor_61952 : moments 1048575 1800 61952=(109924576, 3454177808700, 3621964397339362800, 149631895425314246070750) := by
  calc
    _ = moments 1048575 1800 61440 + ∑ d∈Finset.range 512, momentsAt 1048575 1800 (61440+d) := madd _ _ 61440 512
    _ = _ := by rw [cofactor_61440,block_cofactor_61440]; rfl
private theorem block_cofactor_61952 : (∑ d∈Finset.range 241, momentsAt 1048575 1800 (61952+d))=(433921, 26934344312, 28242679696534500, 1753081816322133450000) := by decide +kernel
theorem cofactor_moments : moments 1048575 1800 62193=(110358497, 3481112153012, 3650207077035897300, 151384977241636379520750) := by
  calc
    _ = moments 1048575 1800 61952 + ∑ d∈Finset.range 241, momentsAt 1048575 1800 (61952+d) := madd _ _ 61952 241
    _ = _ := by rw [cofactor_61952,block_cofactor_61952]; rfl
end ProximityPrize.SubmissionBinaryLower.B6412FlatH16Moments
