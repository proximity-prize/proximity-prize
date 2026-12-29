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
 ⟨true,891,11041244441,201,148,428097,9147214614,(if q=1 then 20186361903 else 35800231214),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 7144 32511 34676467605 232920406 q (648846633*q)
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
 ⟨true,830,11125375104,129,148,428097,8529051875,(if q=1 then 19652329827 else 35041225063),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 3397 20753 22424592773 217148206 q (695920397*q)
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
 ⟨true,1059,11070181806,181,126,428119,10873544492,(if q=1 then 21941629146 else 38447594337),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5200 29105 31307872603 276985006 q (545835246*q)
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
 ⟨true,1120,11029030469,194,122,428123,11510645315,(if q=1 then 22537578632 else 39320946948),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5600 30887 33431933203 293245006 q (515615458*q)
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
 ⟨true,873,11301948887,148,144,428101,8962300746,(if q=1 then 20262152481 else 36044253014),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4400 24159 26135980203 228205006 q (662264311*q)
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
 ⟨true,935,10830145009,167,138,428107,9599401378,(if q=1 then 20427449235 else 36056300259),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 4800 26235 28260040803 244465006 q (618302030*q)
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
 ⟨true,1556,10824641225,181,93,428152,16050912464,(if q=1 then 26873456537 else 45722563808),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 6200 28317 30613512699 409132100 q (369756602*q)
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
private def _cfg : UgZCore.Cfg :=
  ⟨7144, 2858, 1339, 1991, 1, 21079, 32511, 34676467605, 232920406, 648726597, 648846633, 5936200000000000000, false, 0, 3,
   ⟨true,891,11041244441,201,148,428097,9147214614,20186361903,0,0⟩, ⟨true,891,11041244441,201,148,428097,9147214614,35800231214,0,0⟩,
   60257180, 721172991900, 3892810350, 756203883889093940, 11433203920705267438780, 91876498112272794635, 87620348049520, 5563798681870,
   60224670, 720633342418, 3888726268, 755638021010066788, 11422339419648139595580, 91761758007815448350, 87510923243352, 5556017145252,
   120612808705, 697625524789970, 120578099724, 697378546730202, 120541354417, 697086908529269, 120649571159, 697917346737441, 120541354417, 697086908529269, 174958971758, 1166122320661295, 174818374078, 1164889112871863, 205132488884, 1455504126886971, 204926702230, 1453561752156746⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA7Q, uA7P, uA7O, uA7R, uA7O, uA79, uA78, uA8L, uA8K⟩
private theorem _aw : _cfg.checkAW 25099739775 2858 25094496900 2857 26716977215 (-2678) 1304 (-2676) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-11629654118240448901224) 39068624350306892 95342743793785112 47668011432488876 (-42640147334747206) 5791845868382 (-2649362640638208) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-11630155765664971677314) 39068622121994102 95343143442953968 47668413800810450 (-42637116340634014) 6193606348628 (-2649506523510124) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-11630701971476844920781) 39068478239122186 95343548118303020 47668818476159502 (-42637313389422350) 6597979475612 (-2649218606655258) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-23259308218557434634286) 78137248640389114 190685487440600426 95336022791498568 (-85280294603763684) 11583691728904 (-5298725277192334) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-23260311513406480186466) 78137244183763534 190686286738938138 95336827528141716 (-85274232615537300) 12387212689396 (-5299013042936166) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-23261403925030226673400) 78136956418019702 190687096089636242 95337636878839820 (-85274626713113972) 13195958943364 (-5298437209226434) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294648*1000000)
  (row:298123*1000000≤1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
