import ProximityPrize.SubmissionBinaryLower.CrossPlan433
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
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
  ⟨4400,2800,1260,1100,1,12959,24159,26151062803,233818824,646041556,646159156,0x52619e72dbac8000,false,0,3,
   ⟨true,894,11308523742,148,141,427944,9185667153,20492093743,0,0⟩,⟨true,894,11308523742,148,141,427944,9185667153,36392452365,0,0⟩,
   36294480,285973279920,3660626200,0x4295510e18ebb50,0x9e4ec873ee2568e6a0,0x2fce75f5d0a316c8c,52563846272000,5125791346200,
   36270322,285692257194,3656706200,0x428490fe5077f48,0x9e1a36469d362a6d86,0x2fbd861e44f24bfdc,52491102834800,5118474013800,
   40634508400,0x92fced5173a4,40623545400,0x92eed9d606f4,40602828400,0x92d59e20adbc,40655237001,0x93162e459dcc,40602828400,0x92d59e20adbc,71195090830,341108654595680,71119441089,340625487270682,66821493950,313202919438400,66722108947,312580488727708⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA4k,uA4j,uA4i,uA4l,uA4i,uA5t,uA5s,uA5d,uA5c⟩
private lemma _aw : _cfg.checkAW 16524493425 2800 16519250550 2799 18279431039 (-2520) (-320) (-2518) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x169faf68ad1baf7f3b0) 0x533f24955b8ef6 0xbe2c34664b4858 0x5f12f8404c25c8 (-0x5dbbad512edebc) 2097079825566 (-0x8ff3af1cbc1e8) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x16a04eae99cfbb17942) 0x533f24455e3bfc 0xbe2c88d8f21082 0x5f134d0e5389c2 (-0x5dba6b1f9a3b70) 2460731034860 (-0x8ff5a72315fe0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x16a0c6386aeff79f20a) 0x533f04c4f89e04 0xbe2cddf27dac82 0x5f13a227df25c2 (-0x5dba60512f1b70) 2825941754860 (-0x8ff1b68c10170) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x2d3f5ed0c3d4ca9edba) 0xa67e49288dacfa 0x17c5868c7a6454e 0xbe25f07e203bbe (-0xbb775a9fee93c4) 4194159648420 (-5064856883147600) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x2d409d5c9d3ce1cf8de) 0xa67e4888930706 0x17c5911acf3d5a2 0xbe269a1a2f03b2 (-0xbb74d63cc54d2c) 4921462067008 (-5065127479406400) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x2d418c703f7d5adea6e) 0xa67e0987c7cb16 0x17c59bbe00b0da2 0xbe27444d463bb2 (-0xbb74c09fef0d2c) 5651883507008 (-5064585996808800) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:285025*1000000<=1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau+117*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
