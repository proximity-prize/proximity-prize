import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private lemma uwF:affineMoments 1048575 2770 13965 2771 = ![3840606,7092319080,0,7436824933151460,0xd6700b891268a9ff,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2770 13965 13965 = ![34853583,266593406926,0,0x3e12300179143ca,0x8eac95fc6f86fb5252,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2770 13965 13966 = ![34856353,266632089976,0,0x3e147e42fa87d67,0x8eb4726b25b1ed2bcb,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2770 13965 16736 = ![38692803,323752354156,3544239930,0x4b611f63bff53b8,0xbf23f79aa974d6aae5,0x317b214f8a5e05e7d,54404968505580,4909657883130]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2769 13961 2770 = ![3837835,7084643410,0,7428776421319045,0xd620d6eabe983411,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2769 13961 13962 = ![34834079,266383725390,0,0x3e05b085e995b2d,0x8e87e854c3f52de9a9,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2769 13961 16730 = ![38667759,323446135350,3540403480,0x4b4ededde180965,0xbee742b36fdce81c5d,0x3169b58f5f42f26bc,54330146224000,4902573239720]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2769 13961 16731 = ![38667759,323446135350,3540403480,0x4b4ededde180965,0xbee742b36fdce81c5d,0x3169b58f5f42f26bc,54330146224000,4902573239720]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,885,11118391775,154,143,427942,9087740537,(if q=1 then 20204035160 else 35865299656),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4676 25045 26753787963 231319824 q (653119809*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uqL:rankKerD 4676 2770=46186476111/\localMoment 4676 2770=0xadfe494ed6e4:=
 ubt.ubs' (by decide +kernel)
lemma uqK:rankKerD 4676 2769=46173723914/\localMoment 4676 2769=0xaded96f2c704:=
 ubt.ubs' (by decide +kernel)
lemma uqM:rankKerD 4677 2770=46208553533/\localMoment 4677 2770=0xae1a80698493:=
 ubt.ubs' (by decide +kernel)
lemma uqJ:rankKerD 4675 2769=46151658615/\localMoment 4675 2769=0xadd16589f767:=
 ubt.ubs' (by decide +kernel)
lemma uqQ:rankKerD 5951 2770=78835450836/\localMoment 5951 2770=391731396932745:=
 ubt.ubs' (by decide +kernel)
lemma uqP:rankKerD 5949 2769=78754430180/\localMoment 5949 2769=391195144667105:=
 ubt.ubs' (by decide +kernel)
lemma uqO:rankKerD 5393 2770=63438284811/\localMoment 5393 2770=292178418698223:=
 ubt.ubs' (by decide +kernel)
lemma uqN:rankKerD 5390 2769=63342204845/\localMoment 5390 2769=291587257995500:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQh
namespace ProximityPrize.SubmissionBinaryLower.uAQh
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
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def ugzCfg:UgZCore.Cfg :=
  ⟨4676,2770,1281,718,1,13965,25045,26753787963,231319824,653003469,653119809,0x52619e72dbac8000,true,171573227399,3,
   ⟨true,885,11118391775,154,143,427942,9087740537,20204035160,0,0⟩,⟨true,885,11118391775,154,143,427942,9087740537,35865299656,0,0⟩,
   38692803,323752354156,3544239930,0x4b611f63bff53b8,0xbf23f79aa974d6aae5,0x317b214f8a5e05e7d,54404968505580,4909657883130,
   38667759,323446135350,3540403480,0x4b4ededde180965,0xbee742b36fdce81c5d,0x3169b58f5f42f26bc,54330146224000,4902573239720,
   46186476111,0xadfe494ed6e4,46173723914,0xaded96f2c704,46151658615,0xadd16589f767,46208553533,0xae1a80698493,46151658615,0xadd16589f767,79010387133,392909994604947,78929245175,392372525553255,63464335130,292339609350580,63368230529,291748211267675⟩
abbrev affineWeight:=ugzCfg.affineWeight
abbrev rawMargin:=ugzCfg.rawMargin
abbrev udx:=ugzCfg.udx
private lemma _cert:UgZCore.Cert ugzCfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
lemma ugzAw:ugzCfg.checkAW 17547902625 2770 17542659750 2769 19182627743 (-2562) (-1126) (-2560) = true:=by decide +kernel
lemma ugzRm10:ugzCfg.checkRM 1 5 0 (-0x187fe2c251d666b1532) 0x59b49c7eeda471 0xccbba02e635afe 0x665a8affac3762 (-0x629399e6194efa) 2445741629802 (-0x8e66d8f366b68) = true:=by decide +kernel
lemma ugzRm11:ugzCfg.checkRM 1 42 0 (-0x188082ccaac0ba0601e) 0x59b49c29a6c8e6 0xccbbf42991b0e2 0x665adf5c2d97c4 (-0x62928fd20355c8) 2807500495778 (-0x8e68c0f1e67e0) = true:=by decide +kernel
lemma ugzRm12:ugzCfg.checkRM 1 42 37 (-0x1880f3570d33faa0a31) 0x59b47da9becc6e 0xccbc48d622c2b6 0x665b3408bea998 (-0x62926a9b274c8c) 3170889039778 (-0x8e64f06d87806) = true:=by decide +kernel
lemma ugzRm20:ugzCfg.checkRM 2 10 0 (-0x30ffc584028adbe7708) 0xb36938fb8d42f3 0x199774057841ef6 0xccb515fcb738e4 (-0xc52733c9aa3f82) 4891483255924 (-5010316080598190) = true:=by decide +kernel
lemma ugzRm21:ugzCfg.checkRM 2 84 0 (-0x31010598b45f8290ce0) 0xb3693850ff8bdd 0x19977e84de0cabe 0xccb5beb5b9f9a8 (-0xc5251fa17e4d1e) 5615000987876 (-5010578070455710) = true:=by decide +kernel
lemma ugzRm22:ugzCfg.checkRM 2 84 74 (-0x3101e6ad794603c6106) 0xb368fb512f92ed 0x1997891a702ee66 0xccb6680edc1d50 (-0xc524d533c63aa6) 6341778075876 (-5010053806843370) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:286831199304<=1000000*t+2277384*n₀+1138549*n₁-1095446*n₃-99008*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check ugzAw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check ugzAw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check ugzRm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check ugzRm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check ugzRm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check ugzRm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
