import ProximityPrize.SubmissionBinaryLower.CrossPlan432
set_option Elab.async false
set_option linter.all false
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
private def _cfg:UgZCore.Cfg :=
  ⟨5600,3600,1620,1400,1,16487,30887,33451277603,300458824,502918251,503069451,0x52619e72dbac8000,false,0,3,
   ⟨true,1148,11327372619,189,119,427966,11797658657,23122934124,0,0⟩,⟨true,1148,11327372619,189,119,427966,11797658657,40348151298,0,0⟩,
   59365044,596217976092,7779239400,0x8ad1521a01876e4,0x1a4782b91d6f4e93648,0x8162a8d36df1103b4,0x8162b21b3b40,0xcbcb1b69ae8,
   59334158,595759444878,7772759400,0x8ab5fd7a7a1f880,0x1a40acec8df663190c2,0x813eecc96c2612fe4,0x813ef60ea6d0,0xcb912bdef98,
   84409762200,428567734765100,84392078400,428442867754300,84358242200,428217140950500,84443613201,428793604932500,84358242200,428217140950500,148691703210,910447663608560,148568091429,909438606967962,138853102900,830354200591300,138691094897,829059920252908⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA5k,uA5j,uA5i,uA5l,uA5i,uA7Z,uA7Y,uA7J,uA7I⟩
private lemma _aw : _cfg.checkAW 21062726025 3600 21057483150 3599 23333364479 (-3240) (-440) (-3238) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1cc9f3c97af9d57cbb6) 0x6a02fd6a900c14 0xf1cc2a2908783e 0x78e31e8a2867be (-0x776a60a5a27424) 2417933971862 (-0xb93db7d969c98) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1ccb4844c158e753c0c) 0x6a02fce7b5740e 0xf1ccddf6c3e800 0x78e3d2ed220010 (-0x7767bd2c13f2ec) 3191726407748 (-0xb941e7369c4a0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1ccc471990cc54d06c4) 0x6a02b9f1e24c06 0xf1cd92d4fd0c00 0x78e487cb5b2410 (-0x7767a49c1f26ec) 3968069287748 (-0xb939879790210) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x3993e7920025cf6b8a6) 0xd405fad196ba1a 0x1e3985449fff61a 0xf1c63d10486e6a (-0xeed4c147490d74) 4835867940356 (-6517591309441200) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x399690888ce3f319952) 0xd405f9cbe18a0e 0x1e399bbe576d59e 0xf1c7a5d63b9f0e (-0xeecf7a542c0b04) 6383452812128 (-6518166493636800) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x39988e322bcace12ec2) 0xd40573e03b39fe 0x1e39b25a1e91d9e 0xf1c90f92ade70e (-0xeecf4934427304) 7936138572128 (-6517015645725600) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:284848*1000000<=1000000*t+2280921*n₀+1140374*n₁-1126357*n₃-109203*tau+126*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
