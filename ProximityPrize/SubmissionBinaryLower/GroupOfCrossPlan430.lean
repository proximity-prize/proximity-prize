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
private theorem uDcW:affineMoments 1048575 2858 21079 2859 = ![4088370,7789707640,0,8168088793759180,17510340351621242125,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDcD:affineMoments 1048575 2858 21079 21079 = ![56170240,631131573290,0,661788711155733890,9351149996546498150195,0,0,0]:=by
 apply udB 1048575 2858 21079 2859 9110 0 2858 0 2859 0 0 (by decide) _ _ uDcW
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDcE:affineMoments 1048575 2858 21079 21080 = ![56173098,631191817072,0,661851881275361887,9352481559498136698958,0,0,0]:=by
 rw[show (21080:ℕ)=21079+1 by decide,momentsNext,uDcD]
 decide +kernel
theorem ufc:affineMoments 1048575 2858 21079 23938 = ![60257180,721172991900,3892810350,756203883889093940,11433203920705267438780,91876498112272794635,87620348049520,5563798681870]:=by
 apply udB 1048575 2858 21079 21080 1429 1 2858 2 2856 2 (-2) (by decide) _ _ uDcE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfI:affineMoments 1048575 2857 21075 2858 = ![4085511,7781536618,0,8159520868451041,17485853221090580863,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBey:affineMoments 1048575 2857 21075 21076 = ![56143446,630732820350,0,661370588855985000,9343891528993050465130,0,0,0]:=by
 apply udB 1048575 2857 21075 2858 9109 0 2857 0 2858 0 0 (by decide) _ _ uBfI
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe7:affineMoments 1048575 2857 21075 23932 = ![60224670,720633342418,3888726268,755638021010066788,11422339419648139595580,91761758007815448350,87510923243352,5556017145252]:=by
 apply udB 1048575 2857 21075 21076 1428 1 2856 2 2856 2 (-2) (by decide) _ _ uBey
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2857 21075 23933 = ![60224670,720633342418,3888726268,755638021010066788,11422339419648139595580,91761758007815448350,87510923243352,5556017145252]:=by
 rw[show (23933:ℕ)=23932+1 by decide,momentsNext,uBe7]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,882,10719749482,207,150,428175,9055692065,(if q=1 then 19773344395 else 35019957465),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 7144 32511 34671782495 230627076 q (655405980*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA7Q:rankKerD 7144 2858=120612808705∧localMoment 7144 2858=697625524789970:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7P:rankKerD 7144 2857=120578099724∧localMoment 7144 2857=697378546730202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7R:rankKerD 7145 2858=120649571159∧localMoment 7145 2858=697917346737441:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7O:rankKerD 7143 2857=120541354417∧localMoment 7143 2857=697086908529269:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA79:rankKerD 8483 2858=174958971758∧localMoment 8483 2858=1166122320661295:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA78:rankKerD 8481 2857=174818374078∧localMoment 8481 2857=1164889112871863:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8L:rankKerD 9135 2858=205132488884∧localMoment 9135 2858=1455504126886971:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8K:rankKerD 9132 2857=204926702230∧localMoment 9132 2857=1453561752156746:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem uAmE:affineMoments 1048575 2664 10097 2665 = ![3552445,6309142320,0,6615605753622840,13219634197176840030,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2664 10097 10097 = ![23355009,132659403780,0,139103304791976804,954133899352492938870,0,0,0]:=by
 apply udB 1048575 2664 10097 2665 3716 0 2664 0 2665 0 0 (by decide) _ _ uAmE
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2664 10097 10098 = ![23357673,132686302188,0,139131509786598288,954418685183186062818,0,0,0]:=by
 rw[show (10098:ℕ)=10097+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2664 10097 12762 = ![26906121,171667777248,3152795604,180006503695593696,1404917936955789150708,37784438273476453314,36034088713128,4200311499540]:=by
 apply udB 1048575 2664 10097 10098 1332 1 2664 2 2662 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAa0:affineMoments 1048575 2663 10093 2664 = ![3549780,6302042760,0,6608161336045620,13199802268751125950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2663 10093 10094 = ![23339585,132531315810,0,138968994979270535,952926899698307813880,0,0,0]:=by
 apply udB 1048575 2663 10093 2664 3715 0 2663 0 2664 0 0 (by decide) _ _ uAa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2663 10093 12756 = ![26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780]:=by
 apply udB 1048575 2663 10093 10094 1331 1 2662 2 2662 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2663 10093 12757 = ![26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780]:=by
 rw[show (12757:ℕ)=12756+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,822,10709372745,134,150,428175,8443723153,(if q=1 then 19150998746 else 34081227259),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3397 20753 22422930483 215010076 q (702954431*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4H:rankKerD 3397 2664=21848758207∧localMoment 3397 2664=71741415929618:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4G:rankKerD 3397 2663=21842717693∧localMoment 3397 2663=71712126040162:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4I:rankKerD 3398 2664=21863316369∧localMoment 3398 2664=71802932158372:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4F:rankKerD 3396 2663=21828168990∧localMoment 3396 2663=71650669091722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4v:rankKerD 4541 2664=41987374419∧localMoment 4541 2664=168446327110210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4u:rankKerD 4539 2663=41934019050∧localMoment 4539 2663=168161138786170:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4V:rankKerD 3856 2664=29091091084∧localMoment 3856 2664=103954707636950:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4U:rankKerD 3853 2663=29031978353∧localMoment 3853 2663=103675884243090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem uDcb:affineMoments 1048575 3400 15505 3401 = ![5785101,13112895600,0,13749847947322200,35065549727658440550,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbn:affineMoments 1048575 3400 15505 15505 = ![46944753,402174509156,0,421710059420684900,4418233229131638801150,0,0,0]:=by
 apply udB 1048575 3400 15505 3401 6052 0 3400 0 3401 0 0 (by decide) _ _ uDcb
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbo:affineMoments 1048575 3400 15505 15506 = ![46948153,402227226156,0,421765337143181600,4419090310218950134650,0,0,0]:=by
 rw[show (15506:ℕ)=15505+1 by decide,momentsNext,uDbn]
 decide +kernel
theorem ufc:affineMoments 1048575 3400 15505 18906 = ![52728153,498399682256,6553556100,522609357196905200,6100909496638342925700,118232655486408373050,112755570366600,11142683036100]:=by
 apply udB 1048575 3400 15505 15506 1700 1 3400 2 3398 2 (-2) (by decide) _ _ uDbo
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfN:affineMoments 1048575 3399 15501 3400 = ![5781700,13101332200,0,13737722860948900,35024324433989220550,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeV:affineMoments 1048575 3399 15501 15502 = ![46922449,401901983650,0,421424296046713399,4414374031777135082800,0,0,0]:=by
 apply udB 1048575 3399 15501 3400 6051 0 3399 0 3400 0 0 (by decide) _ _ uBfN
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBel:affineMoments 1048575 3399 15501 18900 = ![52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900]:=by
 apply udB 1048575 3399 15501 15502 1699 1 3398 2 3398 2 (-2) (by decide) _ _ uBeV
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3399 15501 18901 = ![52699049,497992836350,6547776100,522182748826840299,6094328290623164297750,118097482301282138050,112626659030000,11129581703900]:=by
 rw[show (18901:ℕ)=18900+1 by decide,momentsNext,uBel]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1048,11130377922,180,127,428198,10764698135,(if q=1 then 21892978905 else 38404717026),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5200 29105 31304239603 274258076 q (551354764*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5R:rankKerD 5200 3400=68453028700∧localMoment 5200 3400=324353179903550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5Q:rankKerD 5200 3399=68437885200∧localMoment 5200 3399=324252878672550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5S:rankKerD 5201 3400=68482619001∧localMoment 5201 3400=324537120090450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5P:rankKerD 5199 3399=68408308700∧localMoment 5199 3399=324069063289050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA61:rankKerD 6760 3400=122884050280∧localMoment 6760 3400=705915924011030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA60:rankKerD 6758 3399=122775192539∧localMoment 6758 3399=705082188603032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6l:rankKerD 6500 3400=112662844350∧localMoment 6500 3400=628177232166450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6k:rankKerD 6497 3399=112521684347∧localMoment 6497 3399=627126188951858:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem uDcd:affineMoments 1048575 3600 16487 3601 = ![6485401,15564962400,0,16321022666098800,44070841454133284700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbr:affineMoments 1048575 3600 16487 16487 = ![52881444,481543623492,0,504934513719362700,5624647048148392243500,0,0,0]:=by
 apply udB 1048575 3600 16487 3601 6443 0 3600 0 3601 0 0 (by decide) _ _ uDcd
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbs:affineMoments 1048575 3600 16487 16488 = ![52885044,481602976692,0,504996749994574500,5625673137617809190100,0,0,0]:=by
 rw[show (16488:ℕ)=16487+1 by decide,momentsNext,uDbr]
 decide +kernel
theorem ufc:affineMoments 1048575 3600 16487 20088 = ![59365044,596217976092,7779239400,625179157438428900,7756291686018979542600,149171196874342859700,142260894907200,14004574919400]:=by
 apply udB 1048575 3600 16487 16488 1800 1 3600 2 3598 2 (-2) (by decide) _ _ uDbs
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfP:affineMoments 1048575 3599 16483 3600 = ![6481800,15551998800,0,16307429365710600,44021905572735764700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeY:affineMoments 1048575 3599 16483 16484 = ![52857758,481236184278,0,504612140711360408,5620019989012293994278,0,0,0]:=by
 apply udB 1048575 3599 16483 3600 6442 0 3599 0 3600 0 0 (by decide) _ _ uBfP
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeo:affineMoments 1048575 3599 16483 20082 = ![59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600]:=by
 apply udB 1048575 3599 16483 16484 1799 1 3598 2 3598 2 (-2) (by decide) _ _ uBeY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3599 16483 20083 = ![59334158,595759444878,7772759400,624698353155963008,7748411291605411139778,149010262868732489700,142107416110800,13989022920600]:=by
 rw[show (20083:ℕ)=20082+1 by decide,momentsNext,uBeo]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1109,11027819742,194,123,428202,11395413538,(if q=1 then 22421136128 else 39145677822),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5600 30887 33428047203 290358076 q (520829979*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5k:rankKerD 5600 3600=84409762200∧localMoment 5600 3600=428567734765100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5j:rankKerD 5600 3599=84392078400∧localMoment 5600 3599=428442867754300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5l:rankKerD 5601 3600=84443613201∧localMoment 5601 3600=428793604932500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5i:rankKerD 5599 3599=84358242200∧localMoment 5599 3599=428217140950500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7Z:rankKerD 7220 3600=148691703210∧localMoment 7220 3600=910447663608560:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7Y:rankKerD 7218 3599=148568091429∧localMoment 7218 3599=909438606967962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7J:rankKerD 7000 3600=138853102900∧localMoment 7000 3600=830354200591300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7I:rankKerD 6997 3599=138691094897∧localMoment 6997 3599=829059920252908:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem u8s:affineMoments 1048575 2800 12959 2801 = ![3924201,7325175200,0,7680991922752400,16132003285760728100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbf:affineMoments 1048575 2800 12959 12959 = ![32371680,231477088520,0,242721044612911400,2124624852336854301500,0,0,0]:=by
 apply udB 1048575 2800 12959 2801 5079 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbg:affineMoments 1048575 2800 12959 12960 = ![32374480,231513373720,0,242759092362582800,2125117913124845974100,0,0,0]:=by
 rw[show (12960:ℕ)=12959+1 by decide,momentsNext,uDbf]
 decide +kernel
theorem ufc:affineMoments 1048575 2800 12959 15760 = ![36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200]:=by
 apply udB 1048575 2800 12959 12960 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDbg
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 2799 12955 2800 = ![3921400,7317332400,0,7672768162663800,16108976757512648100,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeO:affineMoments 1048575 2799 12955 12956 = ![32353122,231288224994,0,242523007081329072,2122393479625653944994,0,0,0]:=by
 apply udB 1048575 2799 12955 2800 5078 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBeW:affineMoments 1048575 2799 12955 15754 = ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800]:=by
 apply udB 1048575 2799 12955 12956 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBeO
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2799 12955 15755 = ![36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800]:=by
 rw[show (15755:ℕ)=15754+1 by decide,momentsNext,uBeW]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,864,10860414844,154,146,428179,8872630817,(if q=1 then 19730948509 else 35026680029),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4400 24159 26132939203 225958076 q (668958985*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA4k:rankKerD 4400 2800=40634508400∧localMoment 4400 2800=161615010952100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4j:rankKerD 4400 2799=40623545400∧localMoment 4400 2799=161554554554100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4l:rankKerD 4401 2800=40655237001∧localMoment 4401 2800=161723474877900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4i:rankKerD 4399 2799=40602828400∧localMoment 4399 2799=161446178631100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5t:rankKerD 5660 2800=71195090830∧localMoment 5660 2800=341108654595680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5s:rankKerD 5658 2799=71119441089∧localMoment 5658 2799=340625487270682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5d:rankKerD 5500 2800=66821493950∧localMoment 5500 2800=313202919438400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA5c:rankKerD 5497 2799=66722108947∧localMoment 5497 2799=312580488727708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem uDcY:affineMoments 1048575 3000 14235 3001 = ![4504501,9009002000,0,9446609767649000,21257233629652162250,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbj:affineMoments 1048575 3000 14235 14235 = ![38212118,299484394306,0,314031793701912950,3017739406123035547250,0,0,0]:=by
 apply udB 1048575 3000 14235 3001 5617 0 3000 0 3001 0 0 (by decide) _ _ uDcY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbk:affineMoments 1048575 3000 14235 14236 = ![38215118,299527099306,0,314076573092789450,3018376840752162524750,0,0,0]:=by
 rw[show (14236:ℕ)=14235+1 by decide,momentsNext,uDbj]
 decide +kernel
theorem ufc:affineMoments 1048575 3000 14235 17236 = ![42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500]:=by
 apply udB 1048575 3000 14235 14236 1500 1 3000 2 2998 2 (-2) (by decide) _ _ uDbk
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfK:affineMoments 1048575 2999 14231 3000 = ![4501500,8999999000,0,9437169451425500,21228912680981662250,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeT:affineMoments 1048575 2999 14231 14232 = ![38191884,299259505160,0,313795980612837884,3014829283210265532410,0,0,0]:=by
 apply udB 1048575 2999 14231 3000 5616 0 2999 0 3000 0 0 (by decide) _ _ uBfK
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBed:affineMoments 1048575 2999 14231 17230 = ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500]:=by
 apply udB 1048575 2999 14231 14232 1499 1 2998 2 2998 2 (-2) (by decide) _ _ uBeT
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2999 14231 17231 = ![42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500]:=by
 rw[show (17231:ℕ)=17230+1 by decide,momentsNext,uBed]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,926,10894174036,166,139,428186,9503325313,(if q=1 then 20395402197 else 36040244209),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4800 26235 28256746803 242058076 q (624553164*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA43:rankKerD 4800 3000=52038721900∧localMoment 4800 3000=224615211223650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA42:rankKerD 4800 2999=52025578600∧localMoment 4800 2999=224536973325850:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA45:rankKerD 4801 3000=52063031201∧localMoment 4801 3000=224753507569950:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4z:rankKerD 4799 2999=52001281900∧localMoment 4799 2999=224398780662550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6J:rankKerD 6180 3000=91295568790∧localMoment 6180 3000=475537296877190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6I:rankKerD 6178 2999=91206267069∧localMoment 6178 2999=474917337023392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA57:rankKerD 6000 3000=85527002500∧localMoment 6000 3000=435471746623250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA55:rankKerD 5997 2999=85410029497∧localMoment 5997 2999=434675651528758:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem uDcI:affineMoments 1048575 2600 17917 2601 = ![3383901,5865428400,0,6150338651815800,11994697955703763950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbw:affineMoments 1048575 2600 17917 17917 = ![43213159,414453875422,0,434585917719829450,5223516516011503863250,0,0,0]:=by
 apply udB 1048575 2600 17917 2601 7658 0 2600 0 2601 0 0 (by decide) _ _ uDcI
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbx:affineMoments 1048575 2600 17917 17918 = ![43215759,414500459622,0,434634764743965750,5224391708142953950350,0,0,0]:=by
 rw[show (17918:ℕ)=17917+1 by decide,momentsNext,uDbw]
 decide +kernel
theorem ufc:affineMoments 1048575 2600 17917 20518 = ![46595759,477990942522,2931022900,501209291992166150,6476269751671993893600,59062238823033376450,56326199402200,3811062102900]:=by
 apply udB 1048575 2600 17917 17918 1300 1 2600 2 2598 2 (-2) (by decide) _ _ uDbx
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBe3:affineMoments 1048575 2599 17913 2600 = ![3381300,5858665800,0,6143247561902100,11976261121928143950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBee:affineMoments 1048575 2599 17913 17914 = ![43190043,414157042208,0,434274665882409443,5218887974050611682458,0,0,0]:=by
 apply udB 1048575 2599 17913 2600 7657 0 2599 0 2600 0 0 (by decide) _ _ uBe3
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBep:affineMoments 1048575 2599 17913 20512 = ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100]:=by
 apply udB 1048575 2599 17913 17914 1299 1 2598 2 2598 2 (-2) (by decide) _ _ uBee
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2599 17913 20513 = ![46567443,477584051308,2927642900,500782636097533543,6469225559547073167208,58980315032943481450,56248070704800,3805203437100]:=by
 rw[show (20513:ℕ)=20512+1 by decide,momentsNext,uBep]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1546,11067938874,177,93,428232,15871401576,(if q=1 then 26937243298 else 45939892767),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6200 28317 30609806199 404626600 q (373938842*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA6M:rankKerD 6200 2600=81944616000∧localMoment 6200 2600=415104864363150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6L:rankKerD 6200 2599=81918911100∧localMoment 6200 2599=414943036959750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6K:rankKerD 6199 2599=81890056000∧localMoment 6199 2599=414743216254850:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6r:rankKerD 6550 2600=92366802425∧localMoment 6550 2600=489104791669700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6q:rankKerD 6548 2599=92276200374∧localMoment 6548 2599=488468537024202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7b:rankKerD 7300 2600=116845471550∧localMoment 7300 2600=676353078219450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7a:rankKerD 7298 2599=116738632749∧localMoment 7298 2599=675536824246452:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7p:rankKerD 7750 2600=132936943025∧localMoment 7750 2600=808923538149300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7o:rankKerD 7747 2599=132782919022∧localMoment 7747 2599=807673826773658:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1))=2859:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*(i:ℤ)+23937+5*i+1))=68438742:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 2858 23937 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2858 23937 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(5718*((T:ℤ)+1)+68438742*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2858 23937 T H i.val).card:ℤ)-(auxBox 2858 23937 T H 2 i.val).card)) ≤
    5718*((T:ℤ)+1)+68438742*H:=by
  have hsum:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23937+5*(i:ℤ)+1)*H)) =
    5718*((T:ℤ)+1)+68438742*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23937+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*(i:ℤ)+23937+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤23937+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2858:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2858 23937 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2858 23937 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2858 23937 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2858 23937 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(7144*A+1339*(regular f).card+1991*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 7144+(if i∈regular f then 1339 else 0)+(if i∈three f then 1991 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1339 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (26718120255:ℤ)-2678*(n₀+n₁)+1304*n₃-2676*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2858:ℤ)*(T+1)-q*(localMoment m 2858) -
  ((rankKerD (m-k) 2857:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2857))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=655285944*q
 (W+1)*((T+1)*60257180-q*721172991900-h*3892810350) -
  (T+1)*756203883889093940+q*11433203920705267438780+h*91876498112272794635 -
  tau*((T+1)*3892810350-q*87620348049520-h*5563798681870)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=655285944*q
 (W-WF+2)*((T-H+1)*60224670-q*720633342418-h*3888726268) -
  (T-H+1)*755638021010066788+q*11422339419648139595580+h*91761758007815448350 -
  tau*((T-H+1)*3888726268-q*87510923243352-h*5556017145252)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=655285944*q
 n₀*localCost q T H 7144 0 +
 n₁*localCost q T H 7144 1 +
 nₑ*localCost q T H 7145 2 +
 nᵣ*localCost q T H 8483 2 +
 n₃*localCost q T H 9135 3 +
 nᵣ*(feeRows 8483 2858 1339 21079)*((T:ℤ)+2858*H+1) +
 nₑ*(5718*((T:ℤ)+1)+68438742*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(21079+2858)+2858*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(21079+2858-5)+2857*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤525071) (ec:E+3*n₃≤279038)
  (tight42:1000*t+1317*(n₀+n₁)≤320561000+1145*n₃) (upper:t≤422515) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294060*1000000)
  (row:297500*1000000≤1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA7Q.1,uA7Q.2,
    uA7P.1,uA7P.2,
    uA7R.1,uA7R.2,
    uA7O.1,uA7O.2,
    uA79.1,uA79.2,
    uA78.1,uA78.2,
    uA8L.1,uA8L.2,
    uA8K.1,uA8K.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(7144*1476900+1339*nr+1991*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(7144*1476900+1339*nr+1991*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*7144 else 0) +
    (if i∈regular f then 2*1339 else 0) +
    (if i∈three f then 2*1991 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476900:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476900≤a)=>
  (by omega:2*(7144*1476900+1339*r+1991*t+1*e)-1 <
   a*(2*7144)+r*(2*1339)+t*(2*1991)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (7144+r+t+e) k 2858≤l+2*r):
  (2*7144:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2858*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5665389) (h2:ne+3*nt≤279038)
  (h3:w+2*1339*nr≤2*(7144*1476900+1339*nr+1991*nt+1*ne)-1+2858*(wf-1048574)):
  w≤34671782495:=by
 omega
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5665389) (charge:(excTwo f).card+3*(three f).card≤279038)
  (wt:ubm Q wY+2*1339*(regular f).card≤weight f+2858*(f.WF-(wY-1))):
  ubm Q wY≤34671782495:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤279038)
  (wt:ubm Q wY+2*1339*(regular f).card≤weight f+2858*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2858≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2678 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7144:ℤ)*((Az.card:ℤ)-(A:ℤ))≤230627076:=by
 classical
 have site (i:I):
   (14288:ℤ)+(if i∈three f then (3982:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2858*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1339 else 0) (if i∈three f then 1991 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2678*((regular f).card:ℤ) ≤
   2*(7144*1476900+1339*((regular f).card:ℤ)+1991*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2858*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(7144*1476900+1339*(regular f).card+1991*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(7144*1476900+1339*r+1991*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(7144*1476900+1339*((regular f).card:ℤ)+1991*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤279038:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(7144:ℤ)*((Az.card:ℤ)-(1476900:ℕ))≤(230627076:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 7144 0 +
   (count f.k 1:ℤ)*localCost q T H 7144 1 +
   (exceptionalCount f:ℤ)*localCost q T H 7145 2 +
   ((regular f).card:ℤ)*localCost q T H 8483 2 +
   (count f.k 3:ℤ)*localCost q T H 9135 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 7144 0 else 0) +
   (if i∈s1 then localCost q T H 7144 1 else 0) +
   (if i∈s2e then localCost q T H 7145 2 else 0) +
   (if i∈s2r then localCost q T H 8483 2 else 0) +
   (if i∈s3 then localCost q T H 9135 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=8483∧missDepth f i=1339:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤10475:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤655285944*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5665389):
  wf≤2*(7144*1476900+1339*r+1991*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(21079+2858)+h*2858≤655285944*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(21079+2858-5)+h*2857≤655285944*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤10475):
  q*(2858+2*pd)≤655285944*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤10475):
  q*(2857+2*(pd-k))≤655285944*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤655285944*q+2858*H):d≤655405980*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5665389) (n3:(three f).card≤93013)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=655285944*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤279038:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(21079+2858)+2858*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(21079+2858-5)+2857*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(21079+2858)+h*2858≤T+1:=ugw hq height hseed
 have cr:q*(21079+2858-5)+h*2857≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2858 q T 21079 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 2858 q T 21079 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2858 q T 21079 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2858 q T 21079 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2858 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2857 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2858+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(2857+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2858 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2857 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 8483 2858 1339 21079)*((T:ℤ)+2858*H+1) +
    (exceptionalCount f:ℤ)*(5718*((T:ℤ)+1)+68438742*H)) <
   rectangleDimension 1048575 (weight f) 2858 q T 21079 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 8483 2858 1339 21079 (T+2858*H)):ℤ) =
   (feeRows 8483 2858 1339 21079:ℤ)*((T:ℤ)+2858*H+1):=by
  rw[ubo.card_tests 8483 2858 1339 21079 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2858 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 8483 2858 1339 21079 (T+2858*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2858 q T 21079 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2857 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2858 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2858 1339 21079 (T+2858*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2857 q (T-mixed q f.F) 21075 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2858 q T 21079 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2857 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2858 23937 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2858 1339 21079 (T+2858*H))) =
    (regular f).card*Fintype.card (ubo.Tests 8483 2858 1339 21079 (T+2858*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2857 q (T-mixed q f.F) 21075 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2857 q (T-H) 21075 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1339:ℕ)=1339:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1339=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=21079) (JB:=23937) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1339 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1339) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤655405980*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤279038:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤34671782495:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7144:ℤ)*((Az z).card-(A:ℤ))≤230627076:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 7144 32511 (655405980*q) 34671782495 230627076
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
