import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option Elab.async false
set_option linter.all false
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
private def _cfg:UgZCore.Cfg :=
  ⟨5200,3400,1560,1300,1,15505,29105,31326068403,283798824,532412745,532555545,0x52619e72dbac8000,false,0,3,
   ⟨true,1085,10837083972,185,124,427961,11144671794,21979658614,0,0⟩,⟨true,1085,10837083972,185,124,427961,11144671794,38388089656,0,0⟩,
   52728153,498399682256,6553556100,0x740ae7104044af0,0x14abb209f304fa78d84,0x668cec5bdce82b33a,0x668cf3b7d888,0xa225baa09c4,
   52699049,497992836350,6547776100,0x73f2a7183a92ceb,0x14a5fcb7b2fc744b216,0x666ee8a721be737c2,0x666ef000f3f0,0xa1f4ec392dc,
   68453028700,324353179903550,68437885200,324252878672550,68408308700,324069063289050,68482619001,324537120090450,68408308700,324069063289050,122884050280,705915924011030,122775192539,705082188603032,112662844350,628177232166450,112521684347,627126188951858⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA5R,uA5Q,uA5P,uA5S,uA5P,uA61,uA60,uA6l,uA6k⟩
private lemma _aw : _cfg.checkAW 19823310375 3400 19818067500 3399 21900378239 (-3120) (-520) (-3118) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1af91dd1d7db6fc0204) 0x63add3a04b448f 0xdfc039e56e0406 0x6fdd1b3c7f9196 (-0x6dd63e93bf89ec) 2439331780516 (-0xaeebdfb4c649c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1afa5447dc647f58180) 0x63add32c12b122 0xdfc0d4533d05c4 0x6fddb62cc2e45c (-0x6dd3ff51ae4414) 3103929269024 (-0xaeef663945d10) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1afb27c0bb5d12c2dfc) 0x63ad9ac3cab8ae 0xdfc16fae0843c4 0x6fde51878e225c (-0x6dd3e56d370f14) 3770744749024 (-0xaee8586452d88) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x35f23ba2d62acc4e064) 0xc75ba73d726975 0x1bf8073c3cf085a 0xdfba367578bde2 (-0xdbac7d2408ff1c) 4878663557628 (-6154498993067800) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x35f4a88edf3ceb7df5c) 0xc75ba65501429b 0x1bf81a89f6d0bd6 0xdfbb6c55ff636e (-0xdba7fe9fe6736c) 6207858534644 (-6154983528499200) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x35f64f809d2e1253854) 0xc75b35847151b3 0x1bf82df550387d6 0xdfbca30b95df6e (-0xdba7cad6f8096c) 7541489494644 (-6154014029916400) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:283831*1000000<=1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau+128*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
