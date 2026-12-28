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
private theorem a7:JrG 1048575 2858 21069 2859 = ![4088370,7789707640,0,8168088793759180,0xf30139c6aa929d0d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a8:JrG 1048575 2858 21069 21069 = ![56141655,630529187290,0,0x92ce6d8d623f246,0x1fa348c4beb7d4d5280,0,0,0]:=by
 apply udB 1048575 2858 21069 2859 9105 0 2858 0 2859 0 0 (by decide) _ _ a7
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem a9:JrG 1048575 2858 21069 21070 = ![56144513,630589402492,0,0x92d2045cc6ed6c7,0x1fa470278958f055f4d,0,0,0]:=by
 rw[show (21070:ℕ)=21069+1 by decide,JrM,a8]
 decide +kernel
theorem ufc:JrG 1048575 2858 21069 23928 = ![60228595,720529736500,3892810350,0xa7c2df867416810,0x26af8a6ac73434e3099,0x4fa79df8db069bc57,87581419946020,5563798681870]:=by
 apply udB 1048575 2858 21069 21070 1429 1 2858 2 2856 2 (-2) (by decide) _ _ a9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ab:JrG 1048575 2857 21065 2858 = ![4085511,7781536618,0,8159520868451041,0xf2aa3adc4db9597f,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ai:JrG 1048575 2857 21065 21066 = ![56114871,630130730810,0,0x92b6ad987b8ca81,0x1f9cfef0ac0e89ff51f,0,0,0]:=by
 apply udB 1048575 2857 21065 2858 9104 0 2857 0 2858 0 0 (by decide) _ _ ab
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aj:JrG 1048575 2857 21065 23922 = ![60196095,719990440638,3888726268,0xa7a2ba88496334d,0x26a6208b5c224e2e041,0x4f8e262fc358eb0f6,87472035980672,5556017145252]:=by
 apply udB 1048575 2857 21065 21066 1428 1 2856 2 2856 2 (-2) (by decide) _ _ ai
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2857 21065 23923 = ![60196095,719990440638,3888726268,0xa7a2ba88496334d,0x26a6208b5c224e2e041,0x4f8e262fc358eb0f6,87472035980672,5556017145252]:=by
 rw[show (23923:ℕ)=23922+1 by decide,JrM,aj]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,882,11616772740,191,148,428177,9055649766,(if q=1 then 20670325354 else 36813940526),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7144 32501 34668924495 230627076 q (655405856*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem zqE:Jcl 7144 2858=120612808705/\JQS 7144 2858=697625524789970:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqF:Jcl 7144 2857=120578099724/\JQS 7144 2857=697378546730202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqG:Jcl 7145 2858=120649571159/\JQS 7145 2858=697917346737441:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqH:Jcl 7143 2857=120541354417/\JQS 7143 2857=697086908529269:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqI:Jcl 8483 2858=174958971758/\JQS 8483 2858=0x4249502b00b2f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqJ:Jcl 8481 2857=174818374078/\JQS 8481 2857=0x42375e1c683b7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqK:Jcl 9135 2858=205132488884/\JQS 9135 2858=0x52bc5f673c43b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem zqL:Jcl 9132 2857=204926702230/\JQS 9132 2857=0x52a01b7e57a4a:=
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
private theorem ak:JrG 1048575 2664 10089 2665 = ![3552445,6309142320,0,6615605753622840,0xb7759342ff54ef5e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aY:JrG 1048575 2664 10089 10089 = ![23333693,132444272048,0,0x1ed648da6793ab8,0x3399ac2675899c5a5e,0,0,0]:=by
 apply udB 1048575 2664 10089 2665 3712 0 2664 0 2665 0 0 (by decide) _ _ ak
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aZ:JrG 1048575 2664 10089 10090 = ![23336357,132471149144,0,0x1ed7e2f6f28fe24,0x339d9e4f63a078f5aa,0,0,0]:=by
 rw[show (10090:ℕ)=10089+1 by decide,JrM,aY]
 decide +kernel
theorem ufc:JrG 1048575 2664 10089 12754 = ![26884805,171424236620,3152795604,0x27e9ab404fe7c74,0x4c007a891de0e396dc,0x20bff5485459ba262,36008866348296,4200311499540]:=by
 apply udB 1048575 2664 10089 10090 1332 1 2664 2 2662 2 (-2) (by decide) _ _ aZ
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem al:JrG 1048575 2663 10085 2664 = ![3549780,6302042760,0,6608161336045620,0xb72f1e3a564e5dbe,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem a_:JrG 1048575 2663 10085 10086 = ![23318277,132316328742,0,0x1ecea8987499687,0x3388f3de226387ad14,0,0,0]:=by
 apply udB 1048575 2663 10085 2664 3711 0 2663 0 2664 0 0 (by decide) _ _ al
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem b7:JrG 1048575 2663 10085 12748 = ![26864061,171224807538,3149247156,0x27ddc8355b4068b,0x4be233f360485ecef2,0x20b338f3d3dc8544a,35954167025040,4194009456780]:=by
 apply udB 1048575 2663 10085 10086 1331 1 2662 2 2662 2 (-2) (by decide) _ _ a_
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2663 10085 12749 = ![26864061,171224807538,3149247156,0x27ddc8355b4068b,0x4be233f360485ecef2,0x20b338f3d3dc8544a,35954167025040,4194009456780]:=by
 rw[show (12749:ℕ)=12748+1 by decide,JrM,b7]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,822,10104846308,142,151,428174,8443742858,(if q=1 then 18546492014 else 32872203938),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3397 20745 22420266483 215010076 q (702954303*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kEA:Jcl 3397 2664=21848758207/\JQS 3397 2664=71741415929618:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kEG:Jcl 3397 2663=21842717693/\JQS 3397 2663=71712126040162:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kEV:Jcl 3398 2664=21863316369/\JQS 3398 2664=71802932158372:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kEW:Jcl 3396 2663=21828168990/\JQS 3396 2663=71650669091722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kEX:Jcl 4541 2664=41987374419/\JQS 4541 2664=0x9933777dba42:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kEY:Jcl 4539 2663=41934019050/\JQS 4539 2663=0x98f110f13f7a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kEZ:Jcl 3856 2664=29091091084/\JQS 3856 2664=0x5e8bd76be2d6:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kF7:Jcl 3853 2663=29031978353/\JQS 3853 2663=0x5e4aec408892:=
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
private theorem am:JrG 1048575 3400 15505 3401 = ![5785101,13112895600,0,0x30d969f29da358,0x1e6a1dbb12ae07766,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ao:JrG 1048575 3400 15505 15505 = ![46944753,402174509156,0,0x5da371091fa9264,0xef834da117a26282fe,0,0,0]:=by
 apply udB 1048575 3400 15505 3401 6052 0 3400 0 3401 0 0 (by decide) _ _ am
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aq:JrG 1048575 3400 15505 15506 = ![46948153,402227226156,0,0x5da6956eafe0120,0xef8f3297ccdb484b7a,0,0,0]:=by
 rw[show (15506:ℕ)=15505+1 by decide,JrM,ao]
 decide +kernel
theorem ufc:JrG 1048575 3400 15505 18906 = ![52728153,498399682256,6553556100,0x740ae7104044af0,0x14abb209f304fa78d84,0x668cec5bdce82b33a,0x668cf3b7d888,0xa225baa09c4]:=by
 apply udB 1048575 3400 15505 15506 1700 1 3400 2 3398 2 (-2) (by decide) _ _ aq
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem av:JrG 1048575 3399 15501 3400 = ![5781700,13101332200,0,0x30ce62db264da4,0x1e60f658181f638c6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aw:JrG 1048575 3399 15501 15502 = ![46922449,401901983650,0,0x5d9332a19955a37,0xef4dbf018b99103d30,0,0,0]:=by
 apply udB 1048575 3399 15501 3400 6051 0 3399 0 3400 0 0 (by decide) _ _ av
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aA:JrG 1048575 3399 15501 18900 = ![52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc]:=by
 apply udB 1048575 3399 15501 15502 1699 1 3398 2 3398 2 (-2) (by decide) _ _ aw
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 3399 15501 18901 = ![52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc]:=by
 rw[show (18901:ℕ)=18900+1 by decide,JrM,aA]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1048,11129166234,180,127,428198,10764698122,(if q=1 then 21891767204 else 38402293624),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5200 29105 31300839603 274258076 q (551354769*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kF8:Jcl 5200 3400=68453028700/\JQS 5200 3400=324353179903550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kF9:Jcl 5200 3399=68437885200/\JQS 5200 3399=324252878672550:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFa:Jcl 5201 3400=68482619001/\JQS 5201 3400=324537120090450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFb:Jcl 5199 3399=68408308700/\JQS 5199 3399=324069063289050:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFc:Jcl 6760 3400=122884050280/\JQS 6760 3400=705915924011030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFd:Jcl 6758 3399=122775192539/\JQS 6758 3399=705082188603032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFe:Jcl 6500 3400=112662844350/\JQS 6500 3400=628177232166450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFf:Jcl 6497 3399=112521684347/\JQS 6497 3399=627126188951858:=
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
private theorem aB:JrG 1048575 3600 16487 3601 = ![6485401,15564962400,0,0x39fbe236624870,0x2639b14ce222c8f5c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aC:JrG 1048575 3600 16487 16487 = ![52881444,481543623492,0,0x701e343d513c48c,0x130e9a881a23a5e712c,0,0,0]:=by
 apply udB 1048575 3600 16487 3601 6443 0 3600 0 3601 0 0 (by decide) _ _ aB
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aD:JrG 1048575 3600 16487 16488 = ![52885044,481602976692,0,0x7021bde582742a4,0x130f7e5e891d6bc2cd4,0,0,0]:=by
 rw[show (16488:ℕ)=16487+1 by decide,JrM,aC]
 decide +kernel
theorem ufc:JrG 1048575 3600 16487 20088 = ![59365044,596217976092,7779239400,0x8ad1521a01876e4,0x1a4782b91d6f4e93648,0x8162a8d36df1103b4,0x8162b21b3b40,0xcbcb1b69ae8]:=by
 apply udB 1048575 3600 16487 16488 1800 1 3600 2 3598 2 (-2) (by decide) _ _ aD
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aF:JrG 1048575 3599 16483 3600 = ![6481800,15551998800,0,0x39ef85468aff08,0x262ed39e15eb448dc,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aG:JrG 1048575 3599 16483 16484 = ![52857758,481236184278,0,0x700be1184733798,0x130a971e3dd5881c726,0,0,0]:=by
 apply udB 1048575 3599 16483 3600 6442 0 3599 0 3600 0 0 (by decide) _ _ aF
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aH:JrG 1048575 3599 16483 20082 = ![59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98]:=by
 apply udB 1048575 3599 16483 16484 1799 1 3598 2 3598 2 (-2) (by decide) _ _ aG
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 3599 16483 20083 = ![59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98]:=by
 rw[show (20083:ℕ)=20082+1 by decide,JrM,aH]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1110,11026609015,194,123,428202,11395413524,(if q=1 then 22419925387 else 39143256340),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5600 30887 33424447203 290358076 q (520829984*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kFg:Jcl 5600 3600=84409762200/\JQS 5600 3600=428567734765100:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFh:Jcl 5600 3599=84392078400/\JQS 5600 3599=428442867754300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFi:Jcl 5601 3600=84443613201/\JQS 5601 3600=428793604932500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFj:Jcl 5599 3599=84358242200/\JQS 5599 3599=428217140950500:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFk:Jcl 7220 3600=148691703210/\JQS 7220 3600=910447663608560:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFl:Jcl 7218 3599=148568091429/\JQS 7218 3599=909438606967962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFm:Jcl 7000 3600=138853102900/\JQS 7000 3600=830354200591300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFn:Jcl 6997 3599=138691094897/\JQS 6997 3599=829059920252908:=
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
private theorem b9:JrG 1048575 2800 12959 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aI:JrG 1048575 2800 12959 12959 = ![32371680,231477088520,0,0x35e51810baa1128,0x732d17c67498f5fb3c,0,0,0]:=by
 apply udB 1048575 2800 12959 2801 5079 0 2800 0 2801 0 0 (by decide) _ _ b9
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aJ:JrG 1048575 2800 12959 12960 = ![32374480,231513373720,0,0x35e741bba449b10,0x7333ef7aa139e0f254,0,0,0]:=by
 rw[show (12960:ℕ)=12959+1 by decide,JrM,aI]
 decide +kernel
theorem ufc:JrG 1048575 2800 12959 15760 = ![36294480,285973279920,3660626200,0x4295510e18ebb50,0x9e4ec873ee2568e6a0,0x2fce75f5d0a316c8c,52563846272000,5125791346200]:=by
 apply udB 1048575 2800 12959 12960 1400 1 2800 2 2798 2 (-2) (by decide) _ _ aJ
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ba:JrG 1048575 2799 12955 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aK:JrG 1048575 2799 12955 12956 = ![32353122,231288224994,0,0x35d9d63d6f131b0,0x730e2058cc045d02a2,0,0,0]:=by
 apply udB 1048575 2799 12955 2800 5078 0 2799 0 2800 0 0 (by decide) _ _ ba
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aL:JrG 1048575 2799 12955 15754 = ![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=by
 apply udB 1048575 2799 12955 12956 1399 1 2798 2 2798 2 (-2) (by decide) _ _ aK
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2799 12955 15755 = ![36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800]:=by
 rw[show (15755:ℕ)=15754+1 by decide,JrM,aL]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,864,10859216471,154,146,428179,8872630806,(if q=1 then 19729750125 else 35024283261),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4400 24159 26130139203 225958076 q (668958990*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kFo:Jcl 4400 2800=40634508400/\JQS 4400 2800=0x92fced5173a4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFp:Jcl 4400 2799=40623545400/\JQS 4400 2799=0x92eed9d606f4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFq:Jcl 4401 2800=40655237001/\JQS 4401 2800=0x93162e459dcc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFr:Jcl 4399 2799=40602828400/\JQS 4399 2799=0x92d59e20adbc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFs:Jcl 5660 2800=71195090830/\JQS 5660 2800=341108654595680:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFt:Jcl 5658 2799=71119441089/\JQS 5658 2799=340625487270682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFu:Jcl 5500 2800=66821493950/\JQS 5500 2800=313202919438400:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFv:Jcl 5497 2799=66722108947/\JQS 5497 2799=312580488727708:=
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
private theorem aM:JrG 1048575 3000 14235 3001 = ![4504501,9009002000,0,9446609767649000,0x12700dd5c4ae796ca,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aN:JrG 1048575 3000 14235 14235 = ![38212118,299484394306,0,0x45baa40a7c80176,0xa3978c113345cc5672,0,0,0]:=by
 apply udB 1048575 3000 14235 3001 5617 0 3000 0 3001 0 0 (by decide) _ _ aM
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aO:JrG 1048575 3000 14235 14236 = ![38215118,299527099306,0,0x45bd2faab77bcca,0xa3a064b09e4271ce4e,0,0,0]:=by
 rw[show (14236:ℕ)=14235+1 by decide,JrM,aN]
 decide +kernel
theorem ufc:JrG 1048575 3000 14235 17236 = ![42715118,368086848806,4502249500,0x55b3a94b44bdf5a,0xdf2134c451b56e0bbc,0x406ea418a871e603e,70844020882000,6754499249500]:=by
 apply udB 1048575 3000 14235 14236 1500 1 3000 2 2998 2 (-2) (by decide) _ _ aO
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aP:JrG 1048575 2999 14231 3000 = ![4501500,8999999000,0,9437169451425500,0x1269c3f9b95b28a2a,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aQ:JrG 1048575 2999 14231 14232 = ![38191884,299259505160,0,0x45ad3c8245fa1fc,0xa36f293bd4616a97fa,0,0,0]:=by
 apply udB 1048575 2999 14231 3000 5616 0 2999 0 3000 0 0 (by decide) _ _ aP
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aR:JrG 1048575 2999 14231 17230 = ![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=by
 apply udB 1048575 2999 14231 14232 1499 1 2998 2 2998 2 (-2) (by decide) _ _ aQ
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2999 14231 17231 = ![42688884,367754061660,4497749500,0x559fd35ef1fd718,0xdedd28552c2c427114,0x405971305e80f8196,70752972385000,6745499250500]:=by
 rw[show (17231:ℕ)=17230+1 by decide,JrM,aR]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,926,10392135422,174,140,428185,9503347491,(if q=1 then 19893385761 else 35036200241),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4800 26235 28253746803 242058076 q (624553093*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kFw:Jcl 4800 3000=52038721900/\JQS 4800 3000=0xcc494de04a62:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFx:Jcl 4800 2999=52025578600/\JQS 4800 2999=0xcc371688b61a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFy:Jcl 4801 3000=52063031201/\JQS 4801 3000=0xcc6980fb111e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFz:Jcl 4799 2999=52001281900/\JQS 4799 2999=0xcc16e99c0316:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFA:Jcl 6180 3000=91295568790/\JQS 6180 3000=475537296877190:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFB:Jcl 6178 2999=91206267069/\JQS 6178 2999=474917337023392:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFC:Jcl 6000 3000=85527002500/\JQS 6000 3000=435471746623250:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFD:Jcl 5997 2999=85410029497/\JQS 5997 2999=434675651528758:=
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
private theorem aS:JrG 1048575 2600 17917 2601 = ![3383901,5865428400,0,6150338651815800,0xa675ba3d75d3b3ee,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aT:JrG 1048575 2600 17917 17917 = ![43213159,414453875422,0,0x607f596f213dbca,0x11b2ada93ef93b945d2,0,0,0]:=by
 apply udB 1048575 2600 17917 2601 7658 0 2600 0 2601 0 0 (by decide) _ _ aS
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aU:JrG 1048575 2600 17917 17918 = ![43215759,414500459622,0,0x608220407997c36,0x11b36ffe28add05ec8e,0,0,0]:=by
 rw[show (17918:ℕ)=17917+1 by decide,JrM,aT]
 decide +kernel
theorem ufc:JrG 1048575 2600 17917 20518 = ![46595759,477990942522,2931022900,0x6f4a7320f516f06,0x15f144c2265e07382e0,0x333a73948ce308ec2,56326199402200,3811062102900]:=by
 apply udB 1048575 2600 17917 17918 1300 1 2600 2 2598 2 (-2) (by decide) _ _ aU
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aV:JrG 1048575 2599 17913 2600 = ![3381300,5858665800,0,6143247561902100,0xa6343a0995d9244e,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem aW:JrG 1048575 2599 17913 17914 = ![43190043,414157042208,0,0x606da81fadf59e3,0x11aea9eb18ba4c15c9a,0,0,0]:=by
 apply udB 1048575 2599 17913 2600 7657 0 2599 0 2600 0 0 (by decide) _ _ aV
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem aX:JrG 1048575 2599 17913 20512 = ![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=by
 apply udB 1048575 2599 17913 17914 1299 1 2598 2 2598 2 (-2) (by decide) _ _ aW
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:JrG 1048575 2599 17913 20513 = ![46567443,477584051308,2927642900,0x6f323277e46f667,0x15eb28a22fb68f27f68,0x332842c08073a526a,56248070704800,3805203437100]:=by
 rw[show (20513:ℕ)=20512+1 by decide,JrM,aX]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1546,10149520252,193,95,428230,15871475681,(if q=1 then 26018898781 else 44103166676),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 6200 28317 30607206199 404626600 q (373938734*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem kFE:Jcl 6200 2600=81944616000/\JQS 6200 2600=415104864363150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFF:Jcl 6200 2599=81918911100/\JQS 6200 2599=414943036959750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFG:Jcl 6199 2599=81890056000/\JQS 6199 2599=414743216254850:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFH:Jcl 6550 2600=92366802425/\JQS 6550 2600=489104791669700:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFI:Jcl 6548 2599=92276200374/\JQS 6548 2599=488468537024202:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFJ:Jcl 7300 2600=116845471550/\JQS 7300 2600=676353078219450:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFK:Jcl 7298 2599=116738632749/\JQS 7298 2599=675536824246452:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFL:Jcl 7750 2600=132936943025/\JQS 7750 2600=808923538149300:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kFM:Jcl 7747 2599=132782919022/\JQS 7747 2599=807673826773658:=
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
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have be:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[be]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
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
  (∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*(i:ℤ)+23927+5*i+1))=68410152:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (yRD (Fin n) 2858 23927 T H (fun _=> 1)):ℤ) -
   Fintype.card (yR7 (Fin n) 2858 23927 T H (fun _=> 1) (fun _=> 2))<=
   n*(5718*((T:ℤ)+1)+68410152*H):=by
 have single:
   (∑ i:Fin 1,(((YNd 2858 23927 T H i.val).card:ℤ)-(YNf 2858 23927 T H 2 i.val).card))<=
    5718*((T:ℤ)+1)+68410152*H:=by
  have bf:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23927+5*(i:ℤ)+1)*H)) =
    5718*((T:ℤ)+1)+68410152*H:=by
   have be:(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(23927+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2858:ℤ)+3*i+1)*(2*(i:ℤ)+23927+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[be,ufr,uf7];ring
  rw[← bf,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold YNd YNf;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=23927+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2858:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (yRD (Fin n) 2858 23927 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((YNd 2858 23927 T H i.val).card:ℤ)):=by
  simp only[yRD,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (yR7 (Fin n) 2858 23927 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((YNf 2858 23927 T H 2 i.val).card:ℤ)):=by
  simp only[yR7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(7144*A+1339*(regular f).card+1991*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 7144+(if i∈regular f then 1339 else 0)+(if i∈three f then 1991 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1339 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (26718120255:ℤ)-2678*(n₀+n₁)+1304*n₃-2676*E
def localCost (q T H m k:ℕ):ℤ:=
 (Jcl m 2858:ℤ)*(T+1)-q*(JQS m 2858) -
  ((Jcl (m-k) 2857:ℤ)*((T:ℤ)-H+1)-q*(JQS (m-k) 2857))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=655285820*q
 (W+1)*((T+1)*60228595-q*720529736500-h*3892810350) -
  (T+1)*0xa7c2df867416810+q*0x26af8a6ac73434e3099+h*0x4fa79df8db069bc57 -
  tau*((T+1)*3892810350-q*87581419946020-h*5563798681870)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=655285820*q
 (W-WF+2)*((T-H+1)*60196095-q*719990440638-h*3888726268) -
  (T-H+1)*0xa7a2ba88496334d+q*0x26a6208b5c224e2e041+h*0x4f8e262fc358eb0f6 -
  tau*((T-H+1)*3888726268-q*87472035980672-h*5556017145252)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=655285820*q
 n₀*localCost q T H 7144 0 +
 n₁*localCost q T H 7144 1 +
 nₑ*localCost q T H 7145 2 +
 nᵣ*localCost q T H 8483 2 +
 n₃*localCost q T H 9135 3 +
 nᵣ*(feeRows 8483 2858 1339 21069)*((T:ℤ)+2858*H+1) +
 nₑ*(5718*((T:ℤ)+1)+68410152*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(21069+2858)+2858*tau<=affineWeight n₀ n₁ n₃ E/\
 1048575*(21069+2858-5)+2857*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874)/\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau/\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] Jcl JQS in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (be:0<=n₀) (bf:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=525066) (ec:E+3*n₃<=279038)
  (tight42:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃) (upper:t<=423126) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<294060*1000000)
  (row:297598*1000000<=1000000*t+2436490*n₀+1218181*n₁-1087331*n₃-67688*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[row,be,bf,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 ·unfold affineWeight
  linarith only[row,be,bf,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.JR5,
    zqE.1,zqE.2,
    zqF.1,zqF.2,
    zqG.1,zqG.2,
    zqH.1,zqH.2,
    zqI.1,zqI.2,
    zqJ.1,zqJ.2,
    zqK.1,zqK.2,
    zqL.1,zqL.2] <;>
   linarith only[row,be,bf,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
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
 have qp:0<q:=by rcases hq with rfl|rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(7144*1476900+1339*nr+1991*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(7144*1476900+1339*nr+1991*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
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
 exact (fun a r t e (ha:1476900<=a)=>
  (by omega:2*(7144*1476900+1339*r+1991*t+1*e)-1 <
   a*(2*7144)+r*(2*1339)+t*(2*1991)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (7144+r+t+e) k 2858<=l+2*r):
  (2*7144:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2858*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5666000) (h2:ne+3*nt<=279038)
  (h3:w+2*1339*nr<=2*(7144*1476900+1339*nr+1991*nt+1*ne)-1+2858*(wf-1048574)):
  w<=34668924495:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  (hi:f.WF<=5666000) (charge:(excTwo f).card+3*(three f).card<=279038)
  (wt:ubm Q wY+2*1339*(regular f).card<=weight f+2858*(f.WF-(wY-1))):
  ubm Q wY<=34668924495:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476900:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:Jas (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (bl:(excTwo f).card<=279038)
  (wt:ubm Q wY+2*1339*(regular f).card<=weight f+2858*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2858<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2678 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7144:ℤ)*((Az.card:ℤ)-(A:ℤ))<=230627076:=by
 classical
 have site (i:I):
   (14288:ℤ)+(if i∈three f then (3982:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2858*(2*(f.k i:ℤ)-1)<=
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
 have wI:(ubm Q wY:ℤ)+2678*((regular f).card:ℤ)<=
   2*(7144*1476900+1339*((regular f).card:ℤ)+1991*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2858*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have bj:=f.lower;rw[hw] at h bj
  have bf:1<=2*(7144*1476900+1339*(regular f).card+1991*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(7144*1476900+1339*r+1991*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(7144*1476900+1339*((regular f).card:ℤ)+1991*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476900:=rfl;rw[hA];zify [bf]
  push_cast [Nat.cast_sub bj] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=80500:=by omega
 have bm:((excTwo f).card:ℤ)<=279038:=by exact_mod_cast bl
 have be:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(7144:ℤ)*((Az.card:ℤ)-(1476900:ℕ))<=(230627076:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,bm,be]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 7144 0 +
   (count f.k 1:ℤ)*localCost q T H 7144 1 +
   (exceptionalCount f:ℤ)*localCost q T H 7145 2 +
   ((regular f).card:ℤ)*localCost q T H 8483 2 +
   (count f.k 3:ℤ)*localCost q T H 9135 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let be:=excTwo f
 let bf:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have bj: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 7144 0 else 0) +
   (if i∈s1 then localCost q T H 7144 1 else 0) +
   (if i∈be then localCost q T H 7145 2 else 0) +
   (if i∈bf then localCost q T H 8483 2 else 0) +
   (if i∈s3 then localCost q T H 9135 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,be,bf,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,be,bf,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,be,bf,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,be,bf,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,be,bf,s3,hki,nr,ne,ht,primaryDepth]
 simp only[bj,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,be,bf,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2/\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=8483/\missDepth f i=1339:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
  ∃ L:YN4 K,L≠0/\Bounds L 0 2 H/\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:YN4 K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=10475:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have be:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs be
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=655285820*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5666000):
 wf<=2*(7144*1476900+1339*r+1991*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(21069+2858)+h*2858<=655285820*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(21069+2858-5)+h*2857<=655285820*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=10475):
  q*(2858+2*pd)<=655285820*q+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=10475):
  q*(2857+2*(pd-k))<=655285820*q-H+1:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=655285820*q+2858*H):d<=655405856*q:=by
 rcases hq with rfl|rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (yR4 w W₁ s q T J d h₀) =
 Fintype.card (yR4 w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5666000) (n3:(three f).card<=93013)
  (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  YNB u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=YPr d
 let T:=655285820*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have be:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have bt:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) be
 have bq:(excTwo f).card<=279038:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have bf:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476900:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(21069+2858)+2858*d.natDegree<=weight f:=by
  have:=pass.1;rw[← bf] at this;exact_mod_cast this
 have bj:f.WF<=weight f:=by
  unfold weight;have hA:A=1476900:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(21069+2858-5)+2857*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[← bf] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub bj];linarith only[this]
 have sr:q*(21069+2858)+h*2858<=T+1:=ugw hq height be
 have cr:q*(21069+2858-5)+h*2857<=T-H+1:=ugv hq height be
 have lowG:JrJ 1048575 (weight f) 2858 q T 21069 d.natDegree h 1<=
   2*(Fintype.card (yR4 wY (weight f) 2858 q T 21069 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2858 q T 21069 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have bo:2*(Fintype.card (yR4 wY (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h):ℤ)<=
   JrJ 1048575 (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:JrJ 1048575 (weight f) 2858 q T 21069 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:JrJ 1048575 (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub bj,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq bt height be _ _ _ _ _ _ pass
 have bu:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (YMB (primaryDepth f i) 2858 q T):ℤ) -
    Fintype.card (YMB (primaryDepth f i-f.k i) 2857 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2858+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2857+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2858 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2857 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:JrJ 1048575 (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 8483 2858 1339 21069)*((T:ℤ)+2858*H+1) +
    (exceptionalCount f:ℤ)*(5718*((T:ℤ)+1)+68410152*H)) <
   JrJ 1048575 (weight f) 2858 q T 21069 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← bf,← bu] at pos
  have bm:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[bm] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 8483 2858 1339 21069 (T+2858*H)):ℤ) =
   (feeRows 8483 2858 1339 21069:ℤ)*((T:ℤ)+2858*H+1):=by
  rw[ubo.card_tests 8483 2858 1339 21069 _ (by decide) (by decide)]
  norm_num[uf4.JR5,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2858 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 8483 2858 1339 21069 (T+2858*H)) +
    Fintype.card (yRD (Fin (excTwo f).card) 2858 23927 T H (fun _=> 1)) +
    Fintype.card (yR4 wY (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2858 q T 21069 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2857 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2858 23927 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,bo,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (YMB (primaryDepth f i) 2858 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2858 1339 21069 (T+2858*H))) +
    Fintype.card (yRD (Fin (excTwo f).card) 2858 23927 T H (fun _=> 1)) +
    Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2857 q (T-mixed q f.F) 21065 d.natDegree h) <
   Fintype.card (yR4 wY (weight f) 2858 q T 21069 d.natDegree h) +
    (∑ i,Fintype.card (YMB (primaryDepth f i-f.k i) 2857 q (T-H))) +
    Fintype.card (yR7 (Fin (excTwo f).card) 2858 23927 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2858 1339 21069 (T+2858*H))) =
    (regular f).card*Fintype.card (ubo.Tests 8483 2858 1339 21069 (T+2858*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (yR4 wY (weight f-wdeg wY f.F) 2857 q (T-mixed q f.F) 21065 d.natDegree h) =
    Fintype.card (yR4 wY (weight f-f.WF) 2857 q (T-H) 21065 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1339:ℕ)=1339:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1339=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=21069) (JB:=23927) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1339 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1339) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=655405856*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=279038:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=34668924495:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have bl:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z bl
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:Jsy (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z bl))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7144:ℤ)*((Az z).card-(A:ℤ))<=230627076:=by
  have bl:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z bl) bq wt ordQ (gap z bl)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 7144 32501 (655405856*q) 34668924495 230627076
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
