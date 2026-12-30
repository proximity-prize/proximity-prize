import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQO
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
private lemma uDcN:affineMoments 1048575 2724 15459 2725 = ![3714175,6744941800,0,7072573975464100,0xc88c6561dfdb96f5,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2724 15459 15459 = ![38407958,322163473128,0,0x4b026b0e3117db4,0xbe701aaa64fd721a93,0,0,0]:=udB_m uDcN (by decide +kernel)
private lemma ulY:affineMoments 1048575 2724 15459 15460 = ![38410682,322205583444,0,0x4b04ed9b7165912,0xbe7993c3e01ebcf7ed,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2724 15459 18184 = ![42120770,382930448330,3370614494,0x592868879640b16,0xf70f2c5988f993d370,0x339101789811213f7,56697948593096,4591619130350]:=udB_t ulY (by decide +kernel)
private lemma uBe9:affineMoments 1048575 2723 15455 2724 = ![3711450,6737518900,0,7064790511808050,0xc84112227aaa31ed,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2723 15455 15456 = ![38387052,321921406462,0,0x4af3fd6a59a191a,0xbe41e08861fdd640ff,0,0,0]:=udB_m uBe9 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2723 15455 18178 = ![42094416,382585621488,3366904406,0x5913dae53b67060,0xf6c52b7172f6ccbbf0,0x337ef2938b7fdaff7,56620389206180,4584881611450]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2723 15455 18179 = ![42094416,382585621488,3366904406,0x5913dae53b67060,0xf6c52b7172f6ccbbf0,0x337ef2938b7fdaff7,56620389206180,4584881611450]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,870,10727093800,169,147,427938,8937606576,(if q=1 then 19662603224 else 34857505764),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5245 26355 28326338407 227488024 q (664087966*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5W:rankKerD 5245 2724=58867557315/\localMoment 5245 2724=0xf07646a25587:=
 ubt.ubs' (by decide +kernel)
lemma uA5V:rankKerD 5245 2723=58850620699/\localMoment 5245 2723=0xf05f17a32c1f:=
 ubt.ubs' (by decide +kernel)
lemma uA5X:rankKerD 5246 2724=58892431319/\localMoment 5246 2724=0xf0992f6bfc97:=
 ubt.ubs' (by decide +kernel)
lemma uA5U:rankKerD 5244 2723=58825759910/\localMoment 5244 2723=0xf03c35892215:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQO
namespace ProximityPrize.SubmissionBinaryLower.uAQO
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
  ⟨5245,2724,1233,1261,1,15459,26355,28326338407,227488024,663973558,664087966,0x52619e72dbac8000,true,183886350906,3,
   ⟨true,870,10727093800,169,147,427938,8937606576,19662603224,0,0⟩,⟨true,870,10727093800,169,147,427938,8937606576,34857505764,0,0⟩,
   42120770,382930448330,3370614494,0x592868879640b16,0xf70f2c5988f993d370,0x339101789811213f7,56697948593096,4591619130350,
   42094416,382585621488,3366904406,0x5913dae53b67060,0xf6c52b7172f6ccbbf0,0x337ef2938b7fdaff7,56620389206180,4584881611450,
   58867557315,0xf07646a25587,58850620699,0xf05f17a32c1f,58825759910,0xf03c35892215,58892431319,0xf0992f6bfc97,58825759910,0xf03c35892215,93675872319,496079291192967,93584690270,495437650507877,94562525429,502509714307355,94439032478,501631366074755⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 19066239225 2724 19060996350 2723 20661740231 (-2466) 56 (-2464) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1b7b25fd65ddba7edaa) 0x634ba563be39b0 0xea8cb10cca3ef4 0x7543138514c454 (-0x6f604f6f8ea0b4) 3019977563112 (-0x8c064f2566dc2) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1b7ba2a6835661c2d1a) 0x634ba506e8c320 0xea8cff14302392 0x754361fa223ac4 (-0x6f5ed40493c554) 3356397011944 (-0x8c081f39d2430) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1b7c0d4ef9f2e23c758) 0x634b8805a20cb2 0xea8d4de54e13e2 0x7543b0cb402b14 (-0x6f5ed5cec6b214) 3694638314728 (-0x8c047e8e117ac) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x36f64bfa19fa550a67e) 0xc6974ac4fa2410 0x1d5196213a746a2 0xea86270733024c (-0xdec09edc4ccd64) 6039955121740 (-4926679213686524) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x36f7454c54eba39255e) 0xc6974a0b4f36f0 0x1d519fe22730fde 0xea86c3f14def2c (-0xdebda8065716a4) 6712794019404 (-4926928364612568) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x36f81a9d4224a4859da) 0xc6971008c1ca14 0x1d51a9bc4aef07e 0xea87619389cfcc (-0xdebdab9abcf024) 7389276624972 (-4926429788213968) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:290820*1000000<=1000000*t+2355789*n₀+1177788*n₁-1116839*n₃-87874*tau+139*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
