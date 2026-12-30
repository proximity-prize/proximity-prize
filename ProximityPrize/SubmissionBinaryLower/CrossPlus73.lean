import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQi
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
private lemma uwF:affineMoments 1048575 2770 15407 2771 = ![3840606,7092319080,0,7436824933151460,0xd6700b891268a9ff,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2770 15407 15407 = ![38848644,325262875602,0,0x4bbb281e51a2442,0xbfb0703509e35bd175,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2770 15407 15408 = ![38851414,325305552992,0,0x4bbdb352b346afb,0xbfba01b261eac2296c,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2770 15407 18178 = ![42687864,387957978072,3544239930,0x5a54127260d2dc8,0xf9fad161e0c44712d8,0x362114146fe1119c9,59515762484640,4909657883130]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2769 15403 2770 = ![3837835,7084643410,0,7428776421319045,0xd620d6eabe983411,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2769 15403 15404 = ![38827698,325020036718,0,0x4bacaeb20191c9c,0xbf821c592578960a80,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2769 15403 18172 = ![42661378,387610613238,3540403480,0x5a3f5e16016aa34,0xf9b03e30e6033a6894,0x360e5e9645dddf58c,59435408042160,4902573239720]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2769 15403 18173 = ![42661378,387610613238,3540403480,0x5a3f5e16016aa34,0xf9b03e30e6033a6894,0x360e5e9645dddf58c,59435408042160,4902573239720]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,885,10627379441,170,145,427940,9087788627,(if q=1 then 19713070916 else 34883349937),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5145 26487 28228998023 231319824 q (653112628*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uqL:rankKerD 5145 2770=57148889615/\localMoment 5145 2770=0xe707b45456f7:=
 ubt.ubs' (by decide +kernel)
lemma uqK:rankKerD 5145 2769=57132830030/\localMoment 5145 2769=0xe6f1bcbac265:=
 ubt.ubs' (by decide +kernel)
lemma uqM:rankKerD 5146 2770=57173565766/\localMoment 5146 2770=0xe729dcd34774:=
 ubt.ubs' (by decide +kernel)
lemma uqJ:rankKerD 5144 2769=57108166940/\localMoment 5144 2769=0xe6cf9ac98ba4:=
 ubt.ubs' (by decide +kernel)
lemma uqQ:rankKerD 6455 2770=94225473120/\localMoment 6455 2770=499246361777025:=
 ubt.ubs' (by decide +kernel)
lemma uqP:rankKerD 6453 2769=94134012104/\localMoment 6453 2769=498602046349577:=
 ubt.ubs' (by decide +kernel)
lemma uqO:rankKerD 6334 2770=90402253060/\localMoment 6334 2770=471830177217140:=
 ubt.ubs' (by decide +kernel)
lemma uqN:rankKerD 6331 2769=90282107019/\localMoment 6331 2769=470990847222415:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQi
namespace ProximityPrize.SubmissionBinaryLower.uAQi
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
  ⟨5145,2770,1317,1185,1,15407,26487,28228998023,231319824,652996288,653112628,0x52619e72dbac8000,true,200383319609,3,
   ⟨true,885,10627379441,170,145,427940,9087788627,19713070916,0,0⟩,⟨true,885,10627379441,170,145,427940,9087788627,34883349937,0,0⟩,
   42687864,387957978072,3544239930,0x5a54127260d2dc8,0xf9fad161e0c44712d8,0x362114146fe1119c9,59515762484640,4909657883130,
   42661378,387610613238,3540403480,0x5a3f5e16016aa34,0xf9b03e30e6033a6894,0x360e5e9645dddf58c,59435408042160,4902573239720,
   57148889615,0xe707b45456f7,57132830030,0xe6f1bcbac265,57108166940,0xe6cf9ac98ba4,57173565766,0xe729dcd34774,57108166940,0xe6cf9ac98ba4,94449133508,500864280751732,94357523910,500218379827140,90277250870,470941513462900,90157210877,470103345784403⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 19059947775 2770 19054704900 2769 20718729767 (-2634) (-264) (-2632) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1b4fd5a06354e818f32) 0x62f818ef33ef82 0xe4d63d04c66d1c 0x7267d9f794392e (-0x6bfc422d17edd0) 3108497974958 (-0x8e665db639c2a) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1b507243d3e79454520) 0x62f818911e6138 0xe4d6934c0f9d10 0x726830aba5bf96 (-0x6bfabde053fd5e) 3480315680174 (-0x8e6845b4b98a2) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1b50e39052d4169b997) 0x62f7fa113664c0 0xe4d6ea59ce20b4 0x726887b964433a (-0x6bfab526ad5c0e) 3853924526974 (-0x8e6475305a8c8) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x369fab4013088cfc732) 0xc5f031dbdce902 0x1c9ac7a03abb4b6 0xe4cfb3ec37f53e (-0xd7f8845769989e) 6216995945228 (-5010249917181490) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x36a0e486f42de57330e) 0xc5f0311fb1cc6e 0x1c9ad26923e149e 0xe4d061545b020e (-0xd7f57bbde1b7ba) 6960631355660 (-5010511907039010) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x36a1c71ff206ea01bfc) 0xc5eff41fe1d37e 0x1c9add4adbb1be6 0xe4d10f6fd80956 (-0xd7f56a4a94751a) 7707849049260 (-5009987643426670) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:289807175297<=1000000*t+2308008*n₀+1153875*n₁-1087569*n₃-89769*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
