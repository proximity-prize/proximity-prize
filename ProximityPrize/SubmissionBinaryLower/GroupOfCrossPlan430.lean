import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAQU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcW:affineMoments 1048575 2858 21079 2859 = ![4088370,7789707640,0,8168088793759180,0xf30139c6aa929d0d,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDcD:affineMoments 1048575 2858 21079 21079 = ![56170240,631131573290,0,0x92f255394cd1582,0x1faed468157cd4abf33,0,0,0]:=udB_m uDcW (by decide +kernel)
private lemma uDcE:affineMoments 1048575 2858 21079 21080 = ![56173098,631191817072,0,0x92f5ec785578a5f,0x1faffc12acae5c7404e,0,0,0]:=udB_s uDcD (by decide +kernel)
lemma ufc:affineMoments 1048575 2858 21079 23938 = ![60257180,721172991900,3892810350,0xa7e936d04faed34,0x26bcb93f62bc0d414bc,0x4fb0ae44024de040b,87620348049520,5563798681870]:=udB_t uDcE (by decide +kernel)
private lemma uBfI:affineMoments 1048575 2857 21075 2858 = ![4085511,7781536618,0,8159520868451041,0xf2aa3adc4db9597f,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBey:affineMoments 1048575 2857 21075 21076 = ![56143446,630732820350,0,0x92da90be5a6e368,0x1fa888b3f8f6458136a,0,0,0]:=udB_m uBfI (by decide +kernel)
private lemma uBe7:affineMoments 1048575 2857 21075 23932 = ![60224670,720633342418,3888726268,0xa7c90c6cd158d64,0x26b34cd8005a4de0f3c,0x4f97340bbc532271e,87510923243352,5556017145252]:=udB_t uBey (by decide +kernel)
lemma ufa:affineMoments 1048575 2857 21075 23933 = ![60224670,720633342418,3888726268,0xa7c90c6cd158d64,0x26b34cd8005a4de0f3c,0x4f97340bbc532271e,87510923243352,5556017145252]:=udB_s uBe7 (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,913,11047170721,201,145,427940,9375198684,(if q=1 then 20420272253 else 36154059915),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7144 32511 34695012711 238650224 q (633066790*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA7Q:rankKerD 7144 2858=120612808705/\localMoment 7144 2858=697625524789970:=
 ubt.ubs' (by decide +kernel)
lemma uA7P:rankKerD 7144 2857=120578099724/\localMoment 7144 2857=697378546730202:=
 ubt.ubs' (by decide +kernel)
lemma uA7R:rankKerD 7145 2858=120649571159/\localMoment 7145 2858=697917346737441:=
 ubt.ubs' (by decide +kernel)
lemma uA7O:rankKerD 7143 2857=120541354417/\localMoment 7143 2857=697086908529269:=
 ubt.ubs' (by decide +kernel)
lemma uA79:rankKerD 8483 2858=174958971758/\localMoment 8483 2858=0x4249502b00b2f:=
 ubt.ubs' (by decide +kernel)
lemma uA78:rankKerD 8481 2857=174818374078/\localMoment 8481 2857=0x42375e1c683b7:=
 ubt.ubs' (by decide +kernel)
lemma uA8L:rankKerD 9135 2858=205132488884/\localMoment 9135 2858=0x52bc5f673c43b:=
 ubt.ubs' (by decide +kernel)
lemma uA8K:rankKerD 9132 2857=204926702230/\localMoment 9132 2857=0x52a01b7e57a4a:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQU
namespace ProximityPrize.SubmissionBinaryLower.uAQX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uAmE:affineMoments 1048575 2664 10097 2665 = ![3552445,6309142320,0,6615605753622840,0xb7759342ff54ef5e,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2664 10097 10097 = ![23355009,132659403780,0,0x1ee31b7fd356b64,0x33b9448e3e37a71676,0,0,0]:=udB_m uAmE (by decide +kernel)
private lemma ulY:affineMoments 1048575 2664 10097 10098 = ![23357673,132686302188,0,0x1ee4b5ef9e4db90,0x33bd3851727b2e4de2,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2664 10097 12762 = ![26906121,171667777248,3152795604,0x27f82f61e0930e0,0x4c29272c16487409f4,0x20c5d4a6b503ce3c2,36034088713128,4200311499540]:=udB_t ulY (by decide +kernel)
private lemma uAa0:affineMoments 1048575 2663 10093 2664 = ![3549780,6302042760,0,6608161336045620,0xb72f1e3a564e5dbe,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2663 10093 10094 = ![23339585,132531315810,0,0x1edb7908c884f87,0x33a8846e73d7edd1f8,0,0,0]:=udB_m uAa0 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2663 10093 12756 = ![26885369,171468160878,3149247156,0x27ec497b541e9cb,0x4c0ad47bc52f8f9b96,0x20b916a10ba1abeaa,35979361002288,4194009456780]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2663 10093 12757 = ![26885369,171468160878,3149247156,0x27ec497b541e9cb,0x4c0ad47bc52f8f9b96,0x20b916a10ba1abeaa,35979361002288,4194009456780]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,851,10961285214,131,145,427940,8741597764,(if q=1 then 19700785826 else 35031864139),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 3397 20753 22436489007 222490024 q (678999158*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4H:rankKerD 3397 2664=21848758207/\localMoment 3397 2664=71741415929618:=
 ubt.ubs' (by decide +kernel)
lemma uA4G:rankKerD 3397 2663=21842717693/\localMoment 3397 2663=71712126040162:=
 ubt.ubs' (by decide +kernel)
lemma uA4I:rankKerD 3398 2664=21863316369/\localMoment 3398 2664=71802932158372:=
 ubt.ubs' (by decide +kernel)
lemma uA4F:rankKerD 3396 2663=21828168990/\localMoment 3396 2663=71650669091722:=
 ubt.ubs' (by decide +kernel)
lemma uA4v:rankKerD 4541 2664=41987374419/\localMoment 4541 2664=0x9933777dba42:=
 ubt.ubs' (by decide +kernel)
lemma uA4u:rankKerD 4539 2663=41934019050/\localMoment 4539 2663=0x98f110f13f7a:=
 ubt.ubs' (by decide +kernel)
lemma uA4V:rankKerD 3856 2664=29091091084/\localMoment 3856 2664=0x5e8bd76be2d6:=
 ubt.ubs' (by decide +kernel)
lemma uA4U:rankKerD 3853 2663=29031978353/\localMoment 3853 2663=0x5e4aec408892:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQX
namespace ProximityPrize.SubmissionBinaryLower.uAQb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcb:affineMoments 1048575 3400 15505 3401 = ![5785101,13112895600,0,0x30d969f29da358,0x1e6a1dbb12ae07766,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbn:affineMoments 1048575 3400 15505 15505 = ![46944753,402174509156,0,0x5da371091fa9264,0xef834da117a26282fe,0,0,0]:=udB_m uDcb (by decide +kernel)
private lemma uDbo:affineMoments 1048575 3400 15505 15506 = ![46948153,402227226156,0,0x5da6956eafe0120,0xef8f3297ccdb484b7a,0,0,0]:=udB_s uDbn (by decide +kernel)
lemma ufc:affineMoments 1048575 3400 15505 18906 = ![52728153,498399682256,6553556100,0x740ae7104044af0,0x14abb209f304fa78d84,0x668cec5bdce82b33a,0x668cf3b7d888,0xa225baa09c4]:=udB_t uDbo (by decide +kernel)
private lemma uBfN:affineMoments 1048575 3399 15501 3400 = ![5781700,13101332200,0,0x30ce62db264da4,0x1e60f658181f638c6,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeV:affineMoments 1048575 3399 15501 15502 = ![46922449,401901983650,0,0x5d9332a19955a37,0xef4dbf018b99103d30,0,0,0]:=udB_m uBfN (by decide +kernel)
private lemma uBel:affineMoments 1048575 3399 15501 18900 = ![52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc]:=udB_t uBeV (by decide +kernel)
lemma ufa:affineMoments 1048575 3399 15501 18901 = ![52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc]:=udB_s uBel (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1085,10837083972,185,124,427961,11144671794,(if q=1 then 21979658614 else 38388089656),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5200 29105 31326068403 283798824 q (532555545*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5R:rankKerD 5200 3400=68453028700/\localMoment 5200 3400=324353179903550:=
 ubt.ubs' (by decide +kernel)
lemma uA5Q:rankKerD 5200 3399=68437885200/\localMoment 5200 3399=324252878672550:=
 ubt.ubs' (by decide +kernel)
lemma uA5S:rankKerD 5201 3400=68482619001/\localMoment 5201 3400=324537120090450:=
 ubt.ubs' (by decide +kernel)
lemma uA5P:rankKerD 5199 3399=68408308700/\localMoment 5199 3399=324069063289050:=
 ubt.ubs' (by decide +kernel)
lemma uA61:rankKerD 6760 3400=122884050280/\localMoment 6760 3400=705915924011030:=
 ubt.ubs' (by decide +kernel)
lemma uA60:rankKerD 6758 3399=122775192539/\localMoment 6758 3399=705082188603032:=
 ubt.ubs' (by decide +kernel)
lemma uA6l:rankKerD 6500 3400=112662844350/\localMoment 6500 3400=628177232166450:=
 ubt.ubs' (by decide +kernel)
lemma uA6k:rankKerD 6497 3399=112521684347/\localMoment 6497 3399=627126188951858:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQb
namespace ProximityPrize.SubmissionBinaryLower.uAQY
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcd:affineMoments 1048575 3600 16487 3601 = ![6485401,15564962400,0,0x39fbe236624870,0x2639b14ce222c8f5c,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbr:affineMoments 1048575 3600 16487 16487 = ![52881444,481543623492,0,0x701e343d513c48c,0x130e9a881a23a5e712c,0,0,0]:=udB_m uDcd (by decide +kernel)
private lemma uDbs:affineMoments 1048575 3600 16487 16488 = ![52885044,481602976692,0,0x7021bde582742a4,0x130f7e5e891d6bc2cd4,0,0,0]:=udB_s uDbr (by decide +kernel)
lemma ufc:affineMoments 1048575 3600 16487 20088 = ![59365044,596217976092,7779239400,0x8ad1521a01876e4,0x1a4782b91d6f4e93648,0x8162a8d36df1103b4,0x8162b21b3b40,0xcbcb1b69ae8]:=udB_t uDbs (by decide +kernel)
private lemma uBfP:affineMoments 1048575 3599 16483 3600 = ![6481800,15551998800,0,0x39ef85468aff08,0x262ed39e15eb448dc,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeY:affineMoments 1048575 3599 16483 16484 = ![52857758,481236184278,0,0x700be1184733798,0x130a971e3dd5881c726,0,0,0]:=udB_m uBfP (by decide +kernel)
private lemma uBeo:affineMoments 1048575 3599 16483 20082 = ![59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98]:=udB_t uBeY (by decide +kernel)
lemma ufa:affineMoments 1048575 3599 16483 20083 = ![59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98]:=udB_s uBeo (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1148,11327372619,189,119,427966,11797658657,(if q=1 then 23122934124 else 40348151298),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5600 30887 33451277603 300458824 q (503069451*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5k:rankKerD 5600 3600=84409762200/\localMoment 5600 3600=428567734765100:=
 ubt.ubs' (by decide +kernel)
lemma uA5j:rankKerD 5600 3599=84392078400/\localMoment 5600 3599=428442867754300:=
 ubt.ubs' (by decide +kernel)
lemma uA5l:rankKerD 5601 3600=84443613201/\localMoment 5601 3600=428793604932500:=
 ubt.ubs' (by decide +kernel)
lemma uA5i:rankKerD 5599 3599=84358242200/\localMoment 5599 3599=428217140950500:=
 ubt.ubs' (by decide +kernel)
lemma uA7Z:rankKerD 7220 3600=148691703210/\localMoment 7220 3600=910447663608560:=
 ubt.ubs' (by decide +kernel)
lemma uA7Y:rankKerD 7218 3599=148568091429/\localMoment 7218 3599=909438606967962:=
 ubt.ubs' (by decide +kernel)
lemma uA7J:rankKerD 7000 3600=138853102900/\localMoment 7000 3600=830354200591300:=
 ubt.ubs' (by decide +kernel)
lemma uA7I:rankKerD 6997 3599=138691094897/\localMoment 6997 3599=829059920252908:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQY
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma u8s:affineMoments 1048575 2800 12959 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbf:affineMoments 1048575 2800 12959 12959 = ![32371680,231477088520,0,0x35e51810baa1128,0x732d17c67498f5fb3c,0,0,0]:=udB_m u8s (by decide +kernel)
private lemma uDbg:affineMoments 1048575 2800 12959 12960 = ![32374480,231513373720,0,0x35e741bba449b10,0x7333ef7aa139e0f254,0,0,0]:=udB_s uDbf (by decide +kernel)
lemma ufc:affineMoments 1048575 2800 12959 15760 = ![36294480,285973279920,3660626200,0x4295510e18ebb50,0x9e4ec873ee2568e6a0,0x2fce75f5d0a316c8c,52563846272000,5125791346200]:=udB_t uDbg (by decide +kernel)
private lemma u6V:affineMoments 1048575 2799 12955 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeO:affineMoments 1048575 2799 12955 12956 = ![32353122,231288224994,0,0x35d9d63d6f131b0,0x730e2058cc045d02a2,0,0,0]:=udB_m u6V (by decide +kernel)
private lemma uBeW:affineMoments 1048575 2799 12955 15754 = ![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=udB_t uBeO (by decide +kernel)
lemma ufa:affineMoments 1048575 2799 12955 15755 = ![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=udB_s uBeW (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,894,11308523742,148,141,427944,9185667153,(if q=1 then 20492093743 else 36392452365),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4400 24159 26151062803 233818824 q (646159156*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA4k:rankKerD 4400 2800=40634508400/\localMoment 4400 2800=0x92fced5173a4:=
 ubt.ubs' (by decide +kernel)
lemma uA4j:rankKerD 4400 2799=40623545400/\localMoment 4400 2799=0x92eed9d606f4:=
 ubt.ubs' (by decide +kernel)
lemma uA4l:rankKerD 4401 2800=40655237001/\localMoment 4401 2800=0x93162e459dcc:=
 ubt.ubs' (by decide +kernel)
lemma uA4i:rankKerD 4399 2799=40602828400/\localMoment 4399 2799=0x92d59e20adbc:=
 ubt.ubs' (by decide +kernel)
lemma uA5t:rankKerD 5660 2800=71195090830/\localMoment 5660 2800=341108654595680:=
 ubt.ubs' (by decide +kernel)
lemma uA5s:rankKerD 5658 2799=71119441089/\localMoment 5658 2799=340625487270682:=
 ubt.ubs' (by decide +kernel)
lemma uA5d:rankKerD 5500 2800=66821493950/\localMoment 5500 2800=313202919438400:=
 ubt.ubs' (by decide +kernel)
lemma uA5c:rankKerD 5497 2799=66722108947/\localMoment 5497 2799=312580488727708:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQZ
namespace ProximityPrize.SubmissionBinaryLower.uAQa
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcY:affineMoments 1048575 3000 14235 3001 = ![4504501,9009002000,0,9446609767649000,0x12700dd5c4ae796ca,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbj:affineMoments 1048575 3000 14235 14235 = ![38212118,299484394306,0,0x45baa40a7c80176,0xa3978c113345cc5672,0,0,0]:=udB_m uDcY (by decide +kernel)
private lemma uDbk:affineMoments 1048575 3000 14235 14236 = ![38215118,299527099306,0,0x45bd2faab77bcca,0xa3a064b09e4271ce4e,0,0,0]:=udB_s uDbj (by decide +kernel)
lemma ufc:affineMoments 1048575 3000 14235 17236 = ![42715118,368086848806,4502249500,0x55b3a94b44bdf5a,0xdf2134c451b56e0bbc,0x406ea418a871e603e,70844020882000,6754499249500]:=udB_t uDbk (by decide +kernel)
private lemma uBfK:affineMoments 1048575 2999 14231 3000 = ![4501500,8999999000,0,9437169451425500,0x1269c3f9b95b28a2a,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBeT:affineMoments 1048575 2999 14231 14232 = ![38191884,299259505160,0,0x45ad3c8245fa1fc,0xa36f293bd4616a97fa,0,0,0]:=udB_m uBfK (by decide +kernel)
private lemma uBed:affineMoments 1048575 2999 14231 17230 = ![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=udB_t uBeT (by decide +kernel)
lemma ufa:affineMoments 1048575 2999 14231 17231 = ![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=udB_s uBed (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,958,10901653036,166,135,427950,9838679858,(if q=1 then 20738235742 else 36558234064),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4800 26235 28276272003 250478824 q (603263547*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA43:rankKerD 4800 3000=52038721900/\localMoment 4800 3000=0xcc494de04a62:=
 ubt.ubs' (by decide +kernel)
lemma uA42:rankKerD 4800 2999=52025578600/\localMoment 4800 2999=0xcc371688b61a:=
 ubt.ubs' (by decide +kernel)
lemma uA45:rankKerD 4801 3000=52063031201/\localMoment 4801 3000=0xcc6980fb111e:=
 ubt.ubs' (by decide +kernel)
lemma uA4z:rankKerD 4799 2999=52001281900/\localMoment 4799 2999=0xcc16e99c0316:=
 ubt.ubs' (by decide +kernel)
lemma uA6J:rankKerD 6180 3000=91295568790/\localMoment 6180 3000=475537296877190:=
 ubt.ubs' (by decide +kernel)
lemma uA6I:rankKerD 6178 2999=91206267069/\localMoment 6178 2999=474917337023392:=
 ubt.ubs' (by decide +kernel)
lemma uA57:rankKerD 6000 3000=85527002500/\localMoment 6000 3000=435471746623250:=
 ubt.ubs' (by decide +kernel)
lemma uA55:rankKerD 5997 2999=85410029497/\localMoment 5997 2999=434675651528758:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQa
namespace ProximityPrize.SubmissionBinaryLower.uACy
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uDcI:affineMoments 1048575 2600 17917 2601 = ![3383901,5865428400,0,6150338651815800,0xa675ba3d75d3b3ee,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDbw:affineMoments 1048575 2600 17917 17917 = ![43213159,414453875422,0,0x607f596f213dbca,0x11b2ada93ef93b945d2,0,0,0]:=udB_m uDcI (by decide +kernel)
private lemma uDbx:affineMoments 1048575 2600 17917 17918 = ![43215759,414500459622,0,0x608220407997c36,0x11b36ffe28add05ec8e,0,0,0]:=udB_s uDbw (by decide +kernel)
lemma ufc:affineMoments 1048575 2600 17917 20518 = ![46595759,477990942522,2931022900,0x6f4a7320f516f06,0x15f144c2265e07382e0,0x333a73948ce308ec2,56326199402200,3811062102900]:=udB_t uDbx (by decide +kernel)
private lemma uBe3:affineMoments 1048575 2599 17913 2600 = ![3381300,5858665800,0,6143247561902100,0xa6343a0995d9244e,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBee:affineMoments 1048575 2599 17913 17914 = ![43190043,414157042208,0,0x606da81fadf59e3,0x11aea9eb18ba4c15c9a,0,0,0]:=udB_m uBe3 (by decide +kernel)
private lemma uBep:affineMoments 1048575 2599 17913 20512 = ![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=udB_t uBee (by decide +kernel)
lemma ufa:affineMoments 1048575 2599 17913 20513 = ![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=udB_s uBep (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1601,11331021357,173,90,427995,16450211895,(if q=1 then 27779136100 else 47334273248),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6200 28317 30629275999 419168400 q (360779254*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6M:rankKerD 6200 2600=81944616000/\localMoment 6200 2600=415104864363150:=
 ubt.ubs' (by decide +kernel)
lemma uA6L:rankKerD 6200 2599=81918911100/\localMoment 6200 2599=414943036959750:=
 ubt.ubs' (by decide +kernel)
lemma uA6K:rankKerD 6199 2599=81890056000/\localMoment 6199 2599=414743216254850:=
 ubt.ubs' (by decide +kernel)
lemma uA6r:rankKerD 6550 2600=92366802425/\localMoment 6550 2600=489104791669700:=
 ubt.ubs' (by decide +kernel)
lemma uA6q:rankKerD 6548 2599=92276200374/\localMoment 6548 2599=488468537024202:=
 ubt.ubs' (by decide +kernel)
lemma uA7b:rankKerD 7300 2600=116845471550/\localMoment 7300 2600=676353078219450:=
 ubt.ubs' (by decide +kernel)
lemma uA7a:rankKerD 7298 2599=116738632749/\localMoment 7298 2599=675536824246452:=
 ubt.ubs' (by decide +kernel)
lemma uA7p:rankKerD 7750 2600=132936943025/\localMoment 7750 2600=808923538149300:=
 ubt.ubs' (by decide +kernel)
lemma uA7o:rankKerD 7747 2599=132782919022/\localMoment 7747 2599=807673826773658:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uACy
namespace ProximityPrize.SubmissionBinaryLower.uAQU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private def _cfg:UgZCore.Cfg :=
  ⟨7144,2858,1339,1991,1,21079,32511,34695012711,238650224,632946754,633066790,0x52619e72dbac8000,false,0,3,⟨true,913,11047170721,201,145,427940,9375198684,20420272253,0,0⟩,⟨true,913,11047170721,201,145,427940,9375198684,36154059915,0,0⟩,60257180,721172991900,3892810350,0xa7e936d04faed34,0x26bcb93f62bc0d414bc,0x4fb0ae44024de040b,87620348049520,5563798681870,60224670,720633342418,3888726268,0xa7c90c6cd158d64,0x26b34cd8005a4de0f3c,0x4f97340bbc532271e,87510923243352,5556017145252,120612808705,697625524789970,120578099724,697378546730202,120541354417,697086908529269,120649571159,697917346737441,120541354417,697086908529269,174958971758,0x4249502b00b2f,174818374078,0x42375e1c683b7,205132488884,0x52bc5f673c43b,204926702230,0x52a01b7e57a4a⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA7Q,uA7P,uA7O,uA7R,uA7O,uA79,uA78,uA8L,uA8K⟩
private lemma _aw : _cfg.checkAW 25099739775 2858 25094496900 2857 26714691135 (-2678) 1304 (-2676) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x269a9a427e58ae26a82) 0x876c61a6431472 93023583455603398 0xa53b40fbc5137c (-0x93cda4378aaa4e) 5667816302402 (-0x92ef7c3d78caa) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x269b0ac76a12aaac49c) 0x876c612171b99c 93023983104772254 0xa53b9eaaca6ba2 (-0x93cae28236d7a6) 6069576782648 (-0x92f1943edf116) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x269b83fbfbc1f1671e7) 0x876c3fa15b5530 93024387780121306 0xa53bfce35235de (-0x93cb10633cbd16) 6473949909632 (-0x92ed63abf62c4) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x4d353483f6ca644d862) 76236576965735494 0x294f8e9967340c6 93017042816922344 (-83205853467532276) 0xa4f485aafd0 (-5169832931674082) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x4d36158dce3e5d58c96) 76236572509109914 0x294f9a3b057fc76 93017847553565492 (-83199791479305892) 0xb0a5def87bc (-5170120697417914) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x4d3707f6f19ceace72c) 76236284743366082 0x294fa60216790ee 93018656904263596 (-83200185576882564) 0xbc6aaf8064c (-5169544863708182) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:299369*1000000<=1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
