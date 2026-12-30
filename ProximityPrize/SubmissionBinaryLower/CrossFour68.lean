import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQf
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
private lemma uwF:affineMoments 1048575 2770 14285 2771 = ![3840606,7092319080,0,7436824933151460,0xd6700b891268a9ff,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2770 14285 14285 = ![35740143,279115623726,0,0x40fc91aba02bbea,0x98ba7dc4cf368294f2,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2770 14285 14286 = ![35742913,279155193176,0,0x40feed73a0c6f07,0x98c2b77c43d3c23e2b,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2770 14285 17056 = ![39579363,337503121356,3544239930,0x4e94bb3a5369ad8,0xcb4bed57ecd0ce9185,0x3283324211cdd55fd,55539125283180,4909657883130]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2769 14281 2770 = ![3837835,7084643410,0,7428776421319045,0xd620d6eabe983411,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2769 14281 14282 = ![35720319,278898763630,0,0x40efa4a6d85e26d,0x9893ca846b8bbd4369,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2769 14281 17050 = ![39553999,337187951190,3540403480,0x4e81f21e3e56ca5,0xcb0c4a915a0fcb9a1d,0x32717d5540c58c8bc,55463075337600,4902573239720]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2769 14281 17051 = ![39553999,337187951190,3540403480,0x4e81f21e3e56ca5,0xcb0c4a915a0fcb9a1d,0x32717d5540c58c8bc,55463075337600,4902573239720]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,885,10716291376,162,144,427941,9087763187,(if q=1 then 19801957411 else 35061133542),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4802 25365 27125713343 231319824 q (653118147*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uqL:rankKerD 4802 2770=49011866658/\localMoment 4802 2770=0xbc4147fddf34:=
 ubt.ubs' (by decide +kernel)
lemma uqK:rankKerD 4802 2769=48998269127/\localMoment 4802 2769=0xbc2f4443191c:=
 ubt.ubs' (by decide +kernel)
lemma uqM:rankKerD 4803 2770=49034642246/\localMoment 4803 2770=0xbc5f098ded5d:=
 ubt.ubs' (by decide +kernel)
lemma uqJ:rankKerD 4801 2769=48975505914/\localMoment 4801 2769=0xbc11889ea85d:=
 ubt.ubs' (by decide +kernel)
lemma uqQ:rankKerD 6067 2770=82252904158/\localMoment 6067 2770=414941248362317:=
 ubt.ubs' (by decide +kernel)
lemma uqP:rankKerD 6065 2769=82169525570/\localMoment 6065 2769=414381177303725:=
 ubt.ubs' (by decide +kernel)
lemma uqO:rankKerD 5519 2770=66764260380/\localMoment 5519 2770=312962786511705:=
 ubt.ubs' (by decide +kernel)
lemma uqN:rankKerD 5516 2769=66665060654/\localMoment 5516 2769=312341282975300:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQf
namespace ProximityPrize.SubmissionBinaryLower.uAQf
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
private def _cfg:UgZCore.Cfg :=
  ⟨4802,2770,1271,717,1,14285,25365,27125713343,231319824,653001807,653118147,0x52619e72dbac8000,true,174626947850,3,
   ⟨true,885,10716291376,162,144,427941,9087763187,19801957411,0,0⟩,⟨true,885,10716291376,162,144,427941,9087763187,35061133542,0,0⟩,
   39579363,337503121356,3544239930,0x4e94bb3a5369ad8,0xcb4bed57ecd0ce9185,0x3283324211cdd55fd,55539125283180,4909657883130,
   39553999,337187951190,3540403480,0x4e81f21e3e56ca5,0xcb0c4a915a0fcb9a1d,0x32717d5540c58c8bc,55463075337600,4902573239720,
   49011866658,0xbc4147fddf34,48998269127,0xbc2f4443191c,48975505914,0xbc11889ea85d,49034642246,0xbc5f098ded5d,48975505914,0xbc11889ea85d,82431696991,416166217023383,82348195709,415604897020755,66764260380,312962786511705,66665060654,312341282975300⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 17883446625 2770 17878203750 2769 19512803023 (-2542) (-1108) (-2540) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x191fca623ffaa1ecbda) 0x5bc2e139dd5f4f 0xd3357008a3a3ba 0x699772f3b9411a (-0x6597158eb5bf10) 2534740407318 (-0x8e66bc9fcf82c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1920635514a7108a456) 0x5bc2e0e2a22a64 0xd335c354881b0c 0x6997c6a404cfae (-0x65960a04db6926) 2893610029504 (-0x8e68a49e4f4a4) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1920d3b425579049cc9) 0x5bc2c262ba2dec 0xd3361757e1e298 0x69981aa75e973a (-0x6595e5664abc5e) 3254159600504 (-0x8e64d419f04ca) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x323f94c3dab7978ef18) 0xb785c2715f32cf 0x1a66ae00bda1786 0xd32ee5e4bbffe0 (-0xcb2e2b1acf4cf0) 5069480810820 (-5010300872910390) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x3240c6a9841074ca010) 0xb785c1c2e8c8f9 0x1a66b86a3a3062a 0xd32f8d45531d08 (-0xcb2c14071aa11c) 5787220055192 (-5010562862767910) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x3241a767a57174490f6) 0xb78584c318d009 0x1a66c2eaa569542 0xd330354c06ac20 (-0xcb2bcac9f9478c) 6508319197192 (-5010038599155570) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:287576*1000000<=1000000*t+2294668*n₀+1147192*n₁-1103801*n₃-96674*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
