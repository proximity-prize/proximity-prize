import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAC0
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
section
private lemma u8s:affineMoments 1048575 2800 18735 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDb6:affineMoments 1048575 2800 18735 18735 = ![48547368,487805129856,0,0x71936b84f4245b0,0x15c9fe890f34da7814c,0,0,0]:=udB_m u8s (by decide +kernel)
private lemma uDb7:affineMoments 1048575 2800 18735 18736 = ![48550168,487857587856,0,0x71968bf6ce60898,0x15cae35c7b5714c71e4,0,0,0]:=udB_s uDb6 (by decide +kernel)
lemma ufc:affineMoments 1048575 2800 18735 21536 = ![52470168,564959414056,3660626200,0x838a2b3ce9fe0d8,0x1b2fb0e1c9657f6a4b0,0x430960124f6e13f0c,73707623203200,5125791346200]:=udB_t uDb7 (by decide +kernel)
private lemma u6V:affineMoments 1048575 2799 18731 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBek:affineMoments 1048575 2799 18731 18732 = ![48523034,487476227210,0,0x717fd0de6d8f5c0,0x15c553b4cf12b54167a,0,0,0]:=udB_m u6V (by decide +kernel)
private lemma uBeu:affineMoments 1048575 2799 18731 21530 = ![52440234,564506006610,3656706200,0x836f24cc055c258,0x1b2889015314b06a65e,0x42f32aaad0164da5c,73612237846000,5118474013800]:=udB_t uBek (by decide +kernel)
lemma ufa:affineMoments 1048575 2799 18731 21531 = ![52440234,564506006610,3656706200,0x836f24cc055c258,0x1b2889015314b06a65e,0x42f32aaad0164da5c,73612237846000,5118474013800]:=udB_s uBeu (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2106,11187394115,184,75,428010,21640453382,(if q=1 then 32825750345 else 54832383922),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6400 29935 32163821999 551593200 q (274233057*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6b:rankKerD 6400 2800=93288109400/\localMoment 6400 2800=492007170018100:=
 ubt.ubs' (by decide +kernel)
lemma uA6Y:rankKerD 6399 2799=93229229400/\localMoment 6399 2799=491599431563100:=
 ubt.ubs' (by decide +kernel)
lemma uA6a:rankKerD 6400 2799=93261144400/\localMoment 6400 2799=491828734688100:=
 ubt.ubs' (by decide +kernel)
lemma uA7B:rankKerD 6950 2800=111695550925/\localMoment 6950 2800=629342811886250:=
 ubt.ubs' (by decide +kernel)
lemma uA7A:rankKerD 6948 2799=111592799574/\localMoment 6948 2799=628574592508752:=
 ubt.ubs' (by decide +kernel)
lemma uA7h:rankKerD 7600 2800=135634190000/\localMoment 7600 2800=822157217457700:=
 ubt.ubs' (by decide +kernel)
lemma uA7g:rankKerD 7598 2799=135516521799/\localMoment 7598 2799=821214256649702:=
 ubt.ubs' (by decide +kernel)
lemma uA7v:rankKerD 8000 2800=151541870200/\localMoment 8000 2800=958494593270900:=
 ubt.ubs' (by decide +kernel)
lemma uA7u:rankKerD 7997 2799=151373740197/\localMoment 7997 2799=957074966122708:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨6400,2800,1200,1600,550,18735,29935,32163821999,551593200,274115457,274233057,0x52619e72dbac8000,false,0,2,
   ⟨true,2106,11187394115,184,75,428010,21640453382,32825750345,0,0⟩,⟨true,2106,11187394115,184,75,428010,21640453382,54832383922,0,0⟩,
   52470168,564959414056,3660626200,0x838a2b3ce9fe0d8,0x1b2fb0e1c9657f6a4b0,0x430960124f6e13f0c,73707623203200,5125791346200,
   52440234,564506006610,3656706200,0x836f24cc055c258,0x1b2889015314b06a65e,0x42f32aaad0164da5c,73612237846000,5118474013800,
   93288109400,492007170018100,93261144400,491828734688100,93229229400,491599431563100,111695550925,629342811886250,111592799574,628574592508752,135634190000,822157217457700,135516521799,821214256649702,151541870200,958494593270900,151373740197,957074966122708⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA6b,uA6a,uA6Y,uA7B,uA7A,uA7h,uA7g,uA7v,uA7u⟩
private lemma _aw : _cfg.checkAW 22581062625 2800 22575819750 2799 23934412799 (-2400) 800 (-1300) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xe67498ece7a9bb0736) 0x33112e367948b0 0x7c4f5316e7598e 0x3e26812328016e (-0x395972d0060050) 447724953690300 (-0x3d1362a04e068) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xe67a95ff65e4e81df0) 0x33112dc2d2d41e 0x7c4fa31d785434 0x3e26d1b67dd1c4 (-0x3957666888233c) 445633759781200 (-0x3d155aa6a7e60) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xe6813fadd1d30a3eb8) 0x33110e426d3626 0x7c4ff4299bc434 0x3e2722c2a141c4 (-0x3957816c93f33c) 445822311781200 (-0x3d116a0fa1ff0) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x1cce931cbb5db9be746) 0x66225c69d264b6 0xf89ea62632eefa 0x7c4d02428236aa (-0x72b2e59c89602c) 895449905747100 (-0x7a26c53cdf050) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x1ccf52bf0b251f614ba) 0x66225b82857b92 0xf89f463354e446 0x7c4da3692dd756 (-0x72aecccd8da604) 891267517928900 (-0x7a2ab54992c40) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1cd027f4d8a2e3a564a) 0x66221c81ba3fa2 0xf89fe84b9bc446 0x7c4e458174b756 (-0x72af02d5a54604) 891644621928900 (-0x7a22d41b86f60) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(i:295823*1000000<=1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZUtiCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
