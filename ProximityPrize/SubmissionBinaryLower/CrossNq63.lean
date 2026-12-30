import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQN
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
private lemma uDcU:affineMoments 1048575 2840 17911 2841 = ![4037061,7643502160,0,8014781455670920,0xecf1370e14018f32,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2840 17911 17911 = ![46843396,451780634720,0,0x693031e4b8d22b8,0x134eb18ac8bcadb3116,0,0,0]:=udB_m uDcU (by decide +kernel)
private lemma ulY:affineMoments 1048575 2840 17911 17912 = ![46846236,451831501960,0,0x69333a10ac772fc,0x134f85ab83d03c0f6b2,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2840 17911 20752 = ![50879036,527882716020,3819733260,0x7ae83a47d6a858c,0x18698c9ce67c848b5c8,0x43283f4f135300626,73840218077920,5424975658060]:=udB_t ulY (by decide +kernel)
private lemma uBfG:affineMoments 1048575 2839 17907 2840 = ![4034220,7635433720,0,8006321095232140,0xec9bda3d90b5db92,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2839 17907 17908 = ![46819806,451471713858,0,0x691dc823f5c60f4,0x134a7948d033e602970,0,0,0]:=udB_m uBfG (by decide +kernel)
private lemma ulT:affineMoments 1048575 2839 17907 20746 = ![50849766,527451908038,3815700460,0x7ace8cae0362da0,0x1862fb25b943eae8fd2,0x4312192459d66c31e,73745088361560,5417340224340]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2839 17907 20747 = ![50849766,527451908038,3815700460,0x7ace8cae0362da0,0x1862fb25b943eae8fd2,0x4312192459d66c31e,73745088361560,5417340224340]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,907,11313121810,178,143,427942,9316359455,(if q=1 then 20627384113 else 36597697089),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6112 29271 31464802463 237150824 q (637075933*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6G:rankKerD 6112 2840=85289188588/\localMoment 6112 2840=435101342940042:=
 ubt.ubs' (by decide +kernel)
lemma uA6F:rankKerD 6112 2839=85265152632/\localMoment 6112 2839=434945296435938:=
 ubt.ubs' (by decide +kernel)
lemma uA6H:rankKerD 6113 2840=85319882321/\localMoment 6113 2840=435313604222998:=
 ubt.ubs' (by decide +kernel)
lemma uA6E:rankKerD 6111 2839=85234473964/\localMoment 6111 2839=434733179301230:=
 ubt.ubs' (by decide +kernel)
lemma uA7d:rankKerD 7369 2840=128355769645/\localMoment 7369 2840=760494070747430:=
 ubt.ubs' (by decide +kernel)
lemma uA7c:rankKerD 7367 2839=128242728032/\localMoment 7367 2839=759606863098078:=
 ubt.ubs' (by decide +kernel)
lemma uA7f:rankKerD 7589 2840=136816269935/\localMoment 7589 2840=830409231670510:=
 ubt.ubs' (by decide +kernel)
lemma uA7e:rankKerD 7586 2839=136659008189/\localMoment 7586 2839=829133179799080:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQN
namespace ProximityPrize.SubmissionBinaryLower.uAQN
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
  ⟨6112,2840,1257,1477,1,17911,29271,31464802463,237150824,636956653,637075933,0x52619e72dbac8000,false,0,3,⟨true,907,11313121810,178,143,427942,9316359455,20627384113,0,0⟩,⟨true,907,11313121810,178,143,427942,9316359455,36597697089,0,0⟩,50879036,527882716020,3819733260,0x7ae83a47d6a858c,0x18698c9ce67c848b5c8,0x43283f4f135300626,73840218077920,5424975658060,50849766,527451908038,3815700460,0x7ace8cae0362da0,0x1862fb25b943eae8fd2,0x4312192459d66c31e,73745088361560,5417340224340,85289188588,435101342940042,85265152632,434945296435938,85234473964,434733179301230,85319882321,435313604222998,85234473964,434733179301230,128355769645,760494070747430,128242728032,759606863098078,136816269935,830409231670510,136659008189,829133179799080⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA6G,uA6F,uA6E,uA6H,uA6E,uA7d,uA7c,uA7f,uA7e⟩
private lemma _aw : _cfg.checkAW 21758979825 2840 21753736950 2839 23322931967 (-2514) 440 (-2512) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x203ba9fe44ec513f582) 0x73113b6419e290 78156363173598988 0x8ad2587cbc4f1c (-0x81a0b8903e630a) 4141983834968 (-0x9202abe40ecd4) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x203c1dfa9bba95f95f0) 0x73113af3f55e52 78156734094687200 0x8ad2af60abc868 (-0x819ec9ab61debc) 4514575251328 (-0x9204b9d4ac1f0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x203c938e461e6b6f204) 0x73111a14eb8936 78157109217677600 0x8ad306b7be5da8 (-0x819ed8f4aa29bc) 4889399814528 (-0x92009d6524618) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x407753fbb0895e85dce) 0xe62276c52bdd3a 0x22b5598a87be046 78149648494136702 (-72973973042933190) 8283967664248 (-5137285482041480) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x40783bf45e25e7f9eaa) 0xe62275e4e2d4be 0x22b564561b929ee 78150394876755990 (-72969721935930666) 9029150496968 (-5137567843875520) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x4079271bb2ed92e56d2) 0xe6223426cf2a86 0x22b56f40fde546e 78151145122736790 (-72969853243898666) 9778799623368 (-5137002821780240) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:294240*1000000<=1000000*t+2409906*n₀+1204858*n₁-1123419*n₃-78860*tau+147*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
