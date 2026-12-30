import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQe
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
private lemma uDcQ:affineMoments 1048575 2758 15305 2759 = ![3807420,7000576240,0,7340625730569880,0xd2bf394f080668d2,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2758 15305 15305 = ![38415561,319564004818,0,0x4a677a588e61692,0xbb175fd9c793f44cbb,0,0,0]:=udB_m uDcQ (by decide +kernel)
private lemma ulY:affineMoments 1048575 2758 15305 15306 = ![38418319,319606216008,0,0x4a69fe6fd87fbed,0xbb20c68b0d76ed5a2e,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2758 15305 18064 = ![42221601,381313832118,3498385100,0x58c80cef5884216,0xf42176d87e6b707255,0x3515d41272c208ef6,58367931128920,4825147173420]:=udB_t ulY (by decide +kernel)
private lemma uBfC:affineMoments 1048575 2757 15301 2758 = ![3804661,6992966918,0,7332646789558391,0xd2710b0aac9d814c,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2757 15301 15302 = ![38394741,319324097414,0,0x4a592da7530b577,0xbae9e59987bdecad4c,0,0,0]:=udB_m uBfC (by decide +kernel)
private lemma ulT:affineMoments 1048575 2757 15301 18058 = ![42195265,380970496956,3494581818,0x58b3960fdcb1e99,0xf3d836095796bd389f,0x3503648cd23c2ce29,58288750603720,4818154206502]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2757 15301 18059 = ![42195265,380970496956,3494581818,0x58b3960fdcb1e99,0xf3d836095796bd389f,0x3503648cd23c2ce29,58288750603720,4818154206502]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,881,11411480058,158,144,427941,9048578354,(if q=1 then 20457961260 else 36392735652),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5147 26337 28172290651 230320224 q (655941174*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5J:rankKerD 5147 2758=57005194718/\localMoment 5147 2758=0xe64430d04022:=
 ubt.ubs' (by decide +kernel)
lemma uA5I:rankKerD 5147 2757=56989091485/\localMoment 5147 2757=0xe62e35a22abc:=
 ubt.ubs' (by decide +kernel)
lemma uA5K:rankKerD 5148 2758=57029791573/\localMoment 5148 2758=0xe6663a33ce7b:=
 ubt.ubs' (by decide +kernel)
lemma uA5H:rankKerD 5146 2757=56964507683/\localMoment 5146 2757=0xe60c32c98863:=
 ubt.ubs' (by decide +kernel)
lemma uA6Z:rankKerD 6406 2758=92341608150/\localMoment 6406 2758=485873383415007:=
 ubt.ubs' (by decide +kernel)
lemma uA6X:rankKerD 6404 2757=92251381894/\localMoment 6404 2757=485242115822807:=
 ubt.ubs' (by decide +kernel)
lemma uA6S:rankKerD 6295 2758=88874655684/\localMoment 6295 2758=461175468915366:=
 ubt.ubs' (by decide +kernel)
lemma uA6R:rankKerD 6292 2757=88755853550/\localMoment 6292 2757=460350329335351:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQe
namespace ProximityPrize.SubmissionBinaryLower.uAQe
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
  ⟨5147,2758,1259,1148,1,15305,26337,28172290651,230320224,655825338,655941174,0x52619e72dbac8000,false,0,3,⟨true,881,11411480058,158,144,427941,9048578354,20457961260,0,0⟩,⟨true,881,11411480058,158,144,427941,9048578354,36392735652,0,0⟩,42221601,381313832118,3498385100,0x58c80cef5884216,0xf42176d87e6b707255,0x3515d41272c208ef6,58367931128920,4825147173420,42195265,380970496956,3494581818,0x58b3960fdcb1e99,0xf3d836095796bd389f,0x3503648cd23c2ce29,58288750603720,4818154206502,57005194718,0xe64430d04022,56989091485,0xe62e35a22abc,56964507683,0xe60c32c98863,57029791573,0xe6663a33ce7b,56964507683,0xe60c32c98863,92341608150,485873383415007,92251381894,485242115822807,88874655684,461175468915366,88755853550,460350329335351⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA5J,uA5I,uA5H,uA5K,uA5H,uA6Z,uA6X,uA6S,uA6R⟩
private lemma _aw : _cfg.checkAW 18940410225 2758 18935167350 2757 20481366775 (-2518) (-222) (-2516) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1b1f37e54379ba80144) 0x624fd9622e597a 0xe5173e34624d22 0x7288863ad4685c (-0x6c968c87762dfc) 3373455117366 (-0x8dc7c7a490538) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1b1fc563906eca16cc6) 0x624fd9051ff315 0xe5178fedb935a6 0x7288d8609a2024 (-0x6c951b8804b70a) 3725710545256 (-0x8dc9a95233b9a) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1b2031c3b46403867a7) 0x624fbaea45bcb3 0xe517e26dd43362 0x72892ae0b51de0 (-0x6c951441f5ba7e) 4079765673200 (-0x8dc5e570b91bc) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x363e6fc9d55b6c65744) 0xc49fb2c1d8d9b3 0x1ca2e7c62e84b72 0xe5110c72babeda (-0xd92d190c2534a0) 6746910230232 (-4988453994889694) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x363f8ac66f458b92e48) 0xc49fb207bc0ce9 0x1ca2f1fd5961c7a 0xe511b0be462e6a (-0xd92a370d4246bc) 7451421086012 (-4988712593944226) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x36406386b72ffe7240a) 0xc49f75d207a025 0x1ca2fc4d5cc17f2 0xe51255be7c29e2 (-0xd92a2881244da4) 8159531341900 (-4988195114392294) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:289770*1000000<=1000000*t+2325379*n₀+1162566*n₁-1100485*n₃-89951*tau+135*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
