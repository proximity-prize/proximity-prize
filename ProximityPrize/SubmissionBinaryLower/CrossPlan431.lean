import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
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
private def _cfg:UgZCore.Cfg :=
  ⟨3397,2664,1144,459,1,10097,20753,22436489007,222490024,678887270,678999158,0x52619e72dbac8000,false,0,3,
   ⟨true,851,10961285214,131,145,427940,8741597764,19700785826,0,0⟩,⟨true,851,10961285214,131,145,427940,8741597764,35031864139,0,0⟩,
   26906121,171667777248,3152795604,0x27f82f61e0930e0,0x4c29272c16487409f4,0x20c5d4a6b503ce3c2,36034088713128,4200311499540,
   26885369,171468160878,3149247156,0x27ec497b541e9cb,0x4c0ad47bc52f8f9b96,0x20b916a10ba1abeaa,35979361002288,4194009456780,
   21848758207,71741415929618,21842717693,71712126040162,21828168990,71650669091722,21863316369,71802932158372,21828168990,71650669091722,41987374419,0x9933777dba42,41934019050,0x98f110f13f7a,29091091084,0x5e8bd76be2d6,29031978353,0x5e4aec408892⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA4H,uA4G,uA4F,uA4I,uA4F,uA4v,uA4u,uA4V,uA4U⟩
private lemma _aw : _cfg.checkAW 13380865575 2664 13375622700 2663 14830711815 (-2288) (-1370) (-2286) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x114c8c61c1ffcfe0c70) 0x40d8105640dee4 0x8c5577bcca8594 0x46278cc9bc5a88 (-0x45b9f58d78b018) 1094422261062 (-0x88eef0e09b4ec) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x114d265f7989b62c2f4) 0x40d8101af60ee7 0x8c55bd39b90366 0x4627d286d684d0 (-0x45b9575040d890) 1393420336356 (-0x88f0a2f4c88f0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x114d86ea47e6b8f0760) 0x40d7f4f9b33ae3 0x8c56032acdc966 0x46281877eb4ad0 (-0x45b92d6f1dce50) 1693555165092 (-0x88ed3e4f38348) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x229918c31691a2eef7c) 0x81b020aae780cf 79000938934516042 0x8c4f1991bce0f0 (-0x8b73eb19383ebc) 2188844520852 (-4817914391512248) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x229a4cbe85a56f85c84) 0x81b0203451e0d5 79001535832012014 0x8c4fa50bf13580 (-0x8b72ae9ec88fac) 2786840671440 (-4818147435801792) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x229b0dd4225f750e55c) 0x81afe9f1cc38cd 79002136626839790 0x8c5030ee1ac180 (-0x8b725adc827b2c) 3387110328912 (-4817681084637552) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:280163*1000000<=1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
