import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
private lemma uwF:affineMoments 1048575 2510 13719 2511 = ![3153816,5277385440,0,5533731799055280,0x90966c02331a78a4,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2510 13719 13719 = ![31291500,233600625060,0,0x3663aab60e6ee5c,0x7a9f9e1f7f76517ac0,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2510 13719 13720 = ![31294010,233635059750,0,0x3665b8246c973df,0x7aa67dfbd8f4925a05,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2510 13719 16230 = ![34444060,279487712140,2637116440,0x4112bf595f32444,0xa0a70a0bc02165c374,0x23ea33c7fd9b774dc,39488840457600,3310240017240]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2509 13715 2510 = ![3151305,5271082830,0,5527123042925835,0x905b7d54a1bb42de,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2509 13715 13716 = ![31272762,233406405544,0,0x36581728ef7cd56,0x7a7e8ec88464ce22bb,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2509 13715 16224 = ![34420302,279208883034,2633966390,0x410220c263f364c,0xa07190295d4332edb8,0x23dc75c5537a897bb,39429817973260,3304968934410]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2509 13715 16225 = ![34420302,279208883034,2633966390,0x410220c263f364c,0xa07190295d4332edb8,0x23dc75c5537a897bb,39429817973260,3304968934410]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1531,10966291207,148,90,427995,15725209401,(if q=1 then 26689403456 else 45517299157),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4593 23759 25359758863 400673744 q (377428792*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uqL:rankKerD 4593 2510=41133755091/\localMoment 4593 2510=0x95013369125e:=
 ubt.ubs' (by decide +kernel)
lemma uqK:rankKerD 4593 2509=41121034484/\localMoment 4593 2509=0x94f18baa7a84:=
 ubt.ubs' (by decide +kernel)
lemma uqM:rankKerD 4924 2510=47999897945/\localMoment 4924 2510=0xb73ee174871d:=
 ubt.ubs' (by decide +kernel)
lemma uAHR:rankKerD 4592 2509=41101131012/\localMoment 4592 2509=0x94d8e5f7e739:=
 ubt.ubs' (by decide +kernel)
lemma uqJ:rankKerD 4922 2509=47941733187/\localMoment 4922 2509=0xb6f316d36f95:=
 ubt.ubs' (by decide +kernel)
lemma uqQ:rankKerD 5712 2510=66559570143/\localMoment 5712 2510=313583537770277:=
 ubt.ubs' (by decide +kernel)
lemma uqP:rankKerD 5710 2509=66487091365/\localMoment 5710 2509=313129246744205:=
 ubt.ubs' (by decide +kernel)
lemma uqO:rankKerD 5447 2510=59970113268/\localMoment 5447 2510=0xf785a2f547f4:=
 ubt.ubs' (by decide +kernel)
lemma uqN:rankKerD 5444 2509=59878407150/\localMoment 5444 2509=0xf703f9ccd4e1:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.uAQ4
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
  ⟨4593,2510,1120,854,331,13719,23759,25359758863,400673744,377323372,377428792,0x52619e72dbac8000,true,137734786000,2,
   ⟨true,1531,10966291207,148,90,427995,15725209401,26689403456,0,0⟩,⟨true,1531,10966291207,148,90,427995,15725209401,45517299157,0,0⟩,
   34444060,279487712140,2637116440,0x4112bf595f32444,0xa0a70a0bc02165c374,0x23ea33c7fd9b774dc,39488840457600,3310240017240,
   34420302,279208883034,2633966390,0x410220c263f364c,0xa07190295d4332edb8,0x23dc75c5537a897bb,39429817973260,3304968934410,
   41133755091,0x95013369125e,41121034484,0x94f18baa7a84,41101131012,0x94d8e5f7e739,47999897945,0xb73ee174871d,47941733187,0xb6f316d36f95,66585103811,313747389487358,66512606079,313292918529390,59970113268,0xf785a2f547f4,59878407150,0xf703f9ccd4e1⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,uqL,uqK,uAHR,uqM,uqJ,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),uqO,uqN⟩
private lemma _aw : _cfg.checkAW 17017323675 2510 17012080800 2509 18262219239 (-2240) (-532) (-1578) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xcb54035020777f6da2) 0x2e23e2993f4e56 0x6ab595da1381a4 0x355915e1ce553a (-0x32a7d1c969942c) 0xe9d5f0936b7e (-0x438f8ea295ad4) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xcb5ac6ecaa6a841844) 0x2e23e24d567510 0x6ab5d2028036d2 0x35595262050dc8 (-0x32a6de5969ec3a) 0xe94679c93504 (-0x4390f9b0971a2) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xcb5fa0bb3c047cb6ed) 0x2e23cb9c765e42 0x6ab60ecbda0652 0x35598f2b5edd48 (-0x32a6cfe997caf2) 0xe9714c33ace8 (-0x438e23256d35c) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x196a8069736ae5029da) 0x5c47c53071665e 0xd56b2baf685abe 0x6ab22bc13d69ca (-0x654fa390928cfc) 514210146316152 (-0x871f1d422a4c6) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x196b58dd04a94597f1e) 0x5c47c4989fb3d2 0xd56ba40041c51a 0x6ab2a4c1aadae6 (-0x654dbcb0933d18) 512977799742084 (-0x8721f35e2d262) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x196bf416d6dc84abc70) 0x5c479736df8636 0xd56c1d92f5641a 0x6ab31e545e79e6 (-0x654d9fd0eefa88) 513345637380684 (-0x871c4647d95d6) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(width:0<=1242171020-1*t-2238*n₀-2238*n₁-530*n₃-1576*E-2510*tau)(i:1<=-288867340852783+1000000000*t+2312719386*n₀+1156215107*n₁-1097861693*n₃+19751674*E-91522917*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k,width]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k,width]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.uAQ4
namespace ProximityPrize.SubmissionBinaryLower.Companion77x0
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
private lemma uwF:affineMoments 1048575 2974 8679 2975 = ![4426800,8776868800,0,9203200813525600,0x11ce95acd71fbb008,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2974 8679 8679 = ![21393348,107632462148,0,0x190f6309fc1924c,0x2477f3e4401addb884,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2974 8679 8680 = ![21396322,107658273494,0,0x1910ece371443c7,0x247b366af54f5cb981,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2974 8679 11654 = ![25818660,150425966740,4386221744,0x2306135932fa59c,0x3c1d7ce997b01cb6ac,0x288e3d07ebc6e40f8,44591426251776,6523407735600]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2973 8675 2974 = ![4423825,8768021150,0,9193923393350675,0x11c8754e412ca6d82,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2973 8675 8676 = ![21378722,107521820152,0,0x1908cac736701be,0x246b22dc8002cc0057,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2973 8675 11648 = ![25798086,150241602258,4381799406,0x22fb162c4a4642c,0x3c03eecab43aeb0c98,0x287f2e011450096b7,44526749561500,6514639714450]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2973 8675 11649 = ![25798086,150241602258,4381799406,0x22fb162c4a4642c,0x3c03eecab43aeb0c98,0x287f2e011450096b7,44526749561500,6514639714450]:=udB_s ulT (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Companion77x0
namespace ProximityPrize.SubmissionBinaryLower.Companion77x0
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
  ⟨2825,2974,1062,85,23,8679,20575,22108140655,261047152,579162465,579287373,0x526f1e70055b1800,true,94803498699,2,
   ⟨true,998,10883896242,130,126,427959,10252758131,21134557221,0,0⟩,⟨true,998,10883896242,130,126,427959,10252758131,37143826120,0,0⟩,
   25818660,150425966740,4386221744,0x2306135932fa59c,0x3c1d7ce997b01cb6ac,0x288e3d07ebc6e40f8,44591426251776,6523407735600,
   25798086,150241602258,4381799406,0x22fb162c4a4642c,0x3c03eecab43aeb0c98,0x287f2e011450096b7,44526749561500,6514639714450,
   15632925675,47975495612475,15628933950,47956109134725,15616543500,47908629599850,15919573824,49077094649352,15890474509,48960869294961,32141198072,0x6ce535c50a88,32095840174,0x6cb140367eac,16707655390,52135484724605,16664776728,51963719197707⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 12219044475 2974 12213801600 2973 12797479847 (-2124) (-1954) (-2078) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xdc7aefd04afe7a34ac) 0x3514e18d39f41c 0x65e86a254aa2b2 0x32eb47f7b9a494 (-0x32ec01d09e678e) (-9619130431020) (-0x91968094f2a86) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xdc891baa8c5c5efe06) 0x3514e15454fe7e 0x65e8bab13a3012 0x32eb98ba4fe068 (-0x32eb9d557a0646) (-9308470609960) (-0x9198dc8ce6bec) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xdc8f2429a7b375bd67) 0x3514bb94d5bd18 0x65e90b9c62eb0a 0x32ebe9a5789b60 (-0x32eb52e44f7df2) (-8968454730492) (-0x91942400f2b16) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x1b8f5df9a32fd5a672e) 0x6a29c318ea4272 0xcbd0d447a18936 0x65d68fedf9ad5e (-0x65d8039fc32d84) (-19238260845394) (-5122418823322186) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x1b912374eb5b923f9e2) 0x6a29c2a7205736 0xcbd1755f80a3f6 0x65d73173262506 (-0x65d73aa97a6af4) (-18616941203274) (-5122743076478230) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1b91e484cec675178a4) 0x6a29772821d46a 0xcbd21735d219e6 0x65d7d349779af6 (-0x65d6a5c7255a4c) (-17936909444338) (-5122094242913130) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(k:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(c:0<=n₀)(d:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(b:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(width:0<=574693067+(-1)*t+(-2122)*n₀+(-2122)*n₁+(-1952)*n₃+(-2074)*E+(-2973)*tau)(j:0<=-0xf7aa8021fc85+1000000000*t+1919898428*n₀+959314212*n₁+(-959276640)*n₃+(-599884)*E+(-171411608)*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[c,d,h,f,i,e,a,upper,g,b,width]};{apply UgZCore.aw2_of_check _aw;linarith only[c,d,h,f,i,e,a,upper,g,b,width]};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end ProximityPrize.SubmissionBinaryLower.Companion77x0
namespace ProximityPrize.SubmissionBinaryLower.Companion77x1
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
private lemma uwF:affineMoments 1048575 2964 8457 2965 = ![4397095,8688659720,0,9110707021569140,0x11919903bd3a1ea69,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2964 8457 8457 = ![20678129,101661505750,0,0x17ab7d94101d606,0x219a839c5c9f2fc8e9,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2964 8457 8458 = ![20681093,101686572298,0,0x17acfc1028058d4,0x219d995373bb7ef027,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2964 8457 11422 = ![25073741,143177328488,4342132054,0x215606079f94cc8,0x3803b320908653638a,0x27406291b00216bcf,43157535468268,6436124687590]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2963 8453 2964 = ![4394130,8679871460,0,9101491876233770,0x118b886939f8a89a1,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2963 8453 8454 = ![20663745,101554970060,0,0x17a523f987ccc61,0x218e7556b53844c393,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2963 8453 11416 = ![25053429,142998708318,4337739406,0x214b608168937e7,0x37eb70ee6cd3f38260,0x2731acc8d8b945f2f,43094356015048,6427444816130]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2963 8453 11417 = ![25053429,142998708318,4337739406,0x214b608168937e7,0x37eb70ee6cd3f38260,0x2731acc8d8b945f2f,43094356015048,6427444816130]:=udB_s ulT (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.Companion77x1
namespace ProximityPrize.SubmissionBinaryLower.Companion77x1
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
  ⟨2749,2964,1046,81,24,8457,20313,21836687219,260792976,579727498,579851986,0x526f1e70055b1800,true,90995747535,2,
   ⟨true,996,10833659635,129,126,427959,10242792670,21074355153,0,0⟩,⟨true,996,10833659635,129,126,427959,10242792670,37028404197,0,0⟩,
   25073741,143177328488,4342132054,0x215606079f94cc8,0x3803b320908653638a,0x27406291b00216bcf,43157535468268,6436124687590,
   25053429,142998708318,4337739406,0x214b608168937e7,0x37eb70ee6cd3f38260,0x2731acc8d8b945f2f,43094356015048,6427444816130,
   14669694875,44277890435625,14665915000,44259762155125,14653989838,44214920494615,14957681239,45364108738227,14929715724,45254405223951,30370265770,0x652dfff9f87f,30326519493,0x64fcc61a8f0b,15654920420,48018968728590,15613758468,47857195031877⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 11975775075 2964 11970532200 2963 12505918663 (-2092) (-1930) (-2044) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xd5e79981120c03ce2c) 0x3399849a0dbfe0 0x621ff489593d60 0x3100bc9ea32424 (-0x3114e9138379be) (-23381896262960) (-0x90c069ddd7c3a) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xd5f5a85f45e6b11ca8) 0x33998462cd3477 0x6220435cec0d06 0x31010ba6cf40ee (-0x3114879dca441e) (-23079406933674) (-0x90c2bfc318ec0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xd5fb86942125a5ad1e) 0x33995f047921f1 0x62209287026ce6 0x31015ad0e5a0ce (-0x31143e9510ab0e) (-22747199750730) (-0x90be135d96ecc) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x1abcf32fbf366eca584) 0x673309329d36cb 0xc43fe90fdb8220 0x6201793bdb3cfc (-0x6229d2259b5252) (-46763792485552) (-5092994692149676) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x1abeb50b85b1c47427c) 0x673308c41c1ff9 0xc44086b701216c 0x6202174c337690 (-0x62290f3a28e712) (-46158813826980) (-5093315684865720) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1abf70d22119a306368) 0x6732be0773faed 0xc441250b2de12c 0x6202b5a0603650 (-0x62287d28b5b4f2) (-45494399461092) (-5092673374377680) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(k:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(c:0<=n₀)(d:0<=n₁)(h:0<=n₃)(f:0<=E)(i:0<=tau)(b:t+2*(n₀+n₁)<=531401)(e:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(g:tau<=t)(width:0<=526389123+(-1)*t+(-2090)*n₀+(-2090)*n₁+(-1928)*n₃+(-2040)*E+(-2963)*tau)(j:0<=-0xf72e899db41a+1000000000*t+1901719224*n₀+949727848*n₁+(-951163660)*n₃+(-1565815)*E+(-175321543)*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[c,d,h,f,i,e,a,upper,g,b,width]};{apply UgZCore.aw2_of_check _aw;linarith only[c,d,h,f,i,e,a,upper,g,b,width]};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}};{rcases k with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[j,c,d,h,f,i,e,g,upper,a,b]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[j,c,d,h,f,i,e,g,upper,a,b]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
