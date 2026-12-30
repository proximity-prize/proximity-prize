import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQM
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
private lemma uDcK:affineMoments 1048575 2632 15373 2633 = ![3467661,6084589168,0,6380145044541016,0xaecdfc7ec28ace26,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2632 15373 15373 = ![37005711,308010887478,0,0x47b6dbfe0f1fb12,0xb4f948075baf25467a,0,0,0]:=udB_m uDcK (by decide +kernel)
private lemma ulY:affineMoments 1048575 2632 15373 15374 = ![37008343,308051349214,0,0x47b945638d3c06e,0xb5025539970fdddc26,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2632 15373 18006 = ![40472055,364339555202,3040561412,0x54d44e57dc826be,0xe914cb441dc415b0c0,0x2e26e7f16ebd3e28a,50744689111928,4002138525252]:=udB_t ulY (by decide +kernel)
private lemma uBe5:affineMoments 1048575 2631 15369 2632 = ![3465028,6077659112,0,6372878364535844,0xae8a0996bd512786,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2631 15369 15370 = ![36985075,307774845320,0,0x47a8ca476c1bff3,0xb4cc9b31b8a1e4121a,0,0,0]:=udB_m uBe5 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2631 15369 18000 = ![40446155,364005281540,3037097700,0x54c061bcd115487,0xe8cdd4abae8f4910e0,0x2e1643c893dc61592,50673215417440,3996060866140]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2631 15369 18001 = ![40446155,364005281540,3037097700,0x54c061bcd115487,0xe8cdd4abae8f4910e0,0x2e1643c893dc61592,50673215417440,3996060866140]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,841,11148196240,159,150,427935,8637214941,(if q=1 then 19783314029 else 35249121989),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 5180 25901 27696328455 219824424 q (687186033*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA5N:rankKerD 5180 2632=55739913866/\localMoment 5180 2632=0xdfafe9d5650a:=
 ubt.ubs' (by decide +kernel)
lemma uA5M:rankKerD 5180 2631=55723247650/\localMoment 5180 2631=0xdf99a10f5ada:=
 ubt.ubs' (by decide +kernel)
lemma uA5O:rankKerD 5181 2632=55763726803/\localMoment 5181 2632=0xdfd0d02b015a:=
 ubt.ubs' (by decide +kernel)
lemma uA5L:rankKerD 5179 2631=55699447706/\localMoment 5179 2631=0xdf78c12cc872:=
 ubt.ubs' (by decide +kernel)
lemma uA6W:rankKerD 6385 2632=88253786601/\localMoment 6385 2632=458855623108050:=
 ubt.ubs' (by decide +kernel)
lemma uA6V:rankKerD 6383 2631=88166076460/\localMoment 6383 2631=458250035340762:=
 ubt.ubs' (by decide +kernel)
lemma uA6U:rankKerD 6375 2632=87952503556/\localMoment 6375 2632=456712501376570:=
 ubt.ubs' (by decide +kernel)
lemma uA6T:rankKerD 6372 2631=87834921262/\localMoment 6372 2631=455895343285618:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQM
namespace ProximityPrize.SubmissionBinaryLower.uAQM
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
  ⟨5180,2632,1205,1195,1,15373,25901,27696328455,219824424,687075489,687186033,0x52619e72dbac8000,false,0,3,⟨true,841,11148196240,159,150,427935,8637214941,19783314029,0,0⟩,⟨true,841,11148196240,159,150,427935,8637214941,35249121989,0,0⟩,40472055,364339555202,3040561412,0x54d44e57dc826be,0xe914cb441dc415b0c0,0x2e26e7f16ebd3e28a,50744689111928,4002138525252,40446155,364005281540,3037097700,0x54c061bcd115487,0xe8cdd4abae8f4910e0,0x2e1643c893dc61592,50673215417440,3996060866140,55739913866,0xdfafe9d5650a,55723247650,0xdf99a10f5ada,55699447706,0xdf78c12cc872,55763726803,0xdfd0d02b015a,55699447706,0xdf78c12cc872,88253786601,458855623108050,88166076460,458250035340762,87952503556,456712501376570,87834921262,455895343285618⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA5N,uA5M,uA5L,uA5O,uA5L,uA6W,uA6V,uA6U,uA6T⟩
private lemma _aw : _cfg.checkAW 18879592875 2632 18874350000 2631 20352333919 (-2410) (-20) (-2408) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x1b631af6ec4b360cd8e) 0x62ba20c105857b 0xe85acc3686a97e 0x742a49daad177e (-0x6d3642f3c4c8cc) 3659372748888 (-0x874649f462b9c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x1b638f88542e19a7710) 0x62ba2067d2a024 0xe85b135f27c1dc 0x742a916c47e72c (-0x6d34e44e5763ac) 3966242959352 (-0x8747ec9343290) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x1b63edc8c724077228c) 0x62ba063de49930 0xe85b5b4899201c 0x742ad955b9456c (-0x6d34e3b590df2c) 4274845843704 (-0x8744a6db49e08) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x36c635ed2d698773bd8) 0xc574417fa1e22b 0x1d0b5986760d9fa 0xe85493b284070a (-0xda6c85e4dedc86) 7318745493020 (-4759550659362072) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x36c71f0ffd2f4ea8edc) 0xc57440cd3c177d 0x1d0b626b8a30ab6 0xe85522d5b9a666 (-0xda69c89a041246) 7932485913948 (-4759775404591872) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x36c7db90e31b2a3e5d4) 0xc5740c79600995 0x1d0b6b68b85c736 0xe855b2a89c62e6 (-0xda69c768770946) 8549691682652 (-4759325657817584) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:291205*1000000<=1000000*t+2350477*n₀+1175133*n₁-1103560*n₃-85519*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
