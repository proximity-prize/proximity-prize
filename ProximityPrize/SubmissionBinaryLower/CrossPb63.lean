import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
private lemma uDcL:affineMoments 1048575 2640 19155 2641 = ![3488761,6140219360,0,6438477445302320,0xb0f05ef73d0ab54c,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2640 19155 19155 = ![47093978,481328075746,0,0x70115bb0f9dab2e,0x15f6073089d20138950,0,0,0]:=udB_m uDcL (by decide +kernel)
private lemma ulY:affineMoments 1048575 2640 19155 19156 = ![47096618,481378644946,0,0x70145f50b64e3e6,0x15f6e8b8b2f3bac78f8,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2640 19155 21796 = ![50581418,551198354906,3068365960,0x8055f26fcbeb826,0x1af066ff322d1cc1e5c,0x3923b3405b1bb34a4,62825559686560,4051009722760]:=udB_t ulY (by decide +kernel)
private lemma uBe6:affineMoments 1048575 2639 19151 2640 = ![3486120,6133247120,0,6431166532230440,0xb0abccfb1abaf2cc,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2639 19151 19152 = ![47069544,480996447440,0,0x6ffd977357a7ca8,0x15f142deb92840fe28c,0,0,0]:=udB_m uBe6 (by decide +kernel)
private lemma ulT:affineMoments 1048575 2639 19151 21790 = ![50551704,550748174760,3064881160,0x803b1d3d84bf9f0,0x1ae93d2a9e4bfa2a058,0x390fe045a05f7a094,62740415570800,4044876475640]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2639 19151 21791 = ![50551704,550748174760,3064881160,0x803b1d3d84bf9f0,0x1ae93d2a9e4bfa2a058,0x390fe045a05f7a094,62740415570800,4044876475640]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,843,11167277721,185,153,427932,8663419396,(if q=1 then 19828599965 else 35326600378),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6697 29715 32280448563 220490824 q (685093075*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6y:rankKerD 6697 2640=98163682013/\localMoment 6697 2640=530778033454612:=
 ubt.ubs' (by decide +kernel)
lemma uA6x:rankKerD 6697 2639=98133022107/\localMoment 6697 2639=530574713191668:=
 ubt.ubs' (by decide +kernel)
lemma uA6z:rankKerD 6698 2640=98195568031/\localMoment 6698 2640=531014924148918:=
 ubt.ubs' (by decide +kernel)
lemma uA6w:rankKerD 6696 2639=98101152124/\localMoment 6696 2639=530337982919940:=
 ubt.ubs' (by decide +kernel)
lemma uA7r:rankKerD 7763 2640=135151910446/\localMoment 7763 2640=825587540249948:=
 ubt.ubs' (by decide +kernel)
lemma uA7q:rankKerD 7761 2639=135033659839/\localMoment 7761 2639=824636457307780:=
 ubt.ubs' (by decide +kernel)
lemma uA7z:rankKerD 8239 2640=153606335960/\localMoment 8239 2640=986557268479860:=
 ubt.ubs' (by decide +kernel)
lemma uA7y:rankKerD 8236 2639=153436699314/\localMoment 8236 2639=985106682860880:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQP
namespace ProximityPrize.SubmissionBinaryLower.uAQP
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
  ⟨6697,2640,1066,1542,1,19155,29715,32280448563,220490824,684982195,685093075,0x52619e72dbac8000,false,0,3,⟨true,843,11167277721,185,153,427932,8663419396,19828599965,0,0⟩,⟨true,843,11167277721,185,153,427932,8663419396,35326600378,0,0⟩,50581418,551198354906,3068365960,0x8055f26fcbeb826,0x1af066ff322d1cc1e5c,0x3923b3405b1bb34a4,62825559686560,4051009722760,50551704,550748174760,3064881160,0x803b1d3d84bf9f0,0x1ae93d2a9e4bfa2a058,0x390fe045a05f7a094,62740415570800,4044876475640,98163682013,530778033454612,98133022107,530574713191668,98101152124,530337982919940,98195568031,531014924148918,98101152124,530337982919940,135151910446,825587540249948,135033659839,824636457307780,153606335960,986557268479860,153436699314,985106682860880⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA6y,uA6x,uA6w,uA6z,uA6w,uA7r,uA7q,uA7z,uA7y⟩
private lemma _aw : _cfg.checkAW 22853692125 2640 22848449250 2639 24249512103 (-2132) 952 (-2130) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x235d9318bf9b3709234) 0x7b04966aa9cb40 87313752533694808 0x9b169ce09db4d6 (-0x8f33a7e71a1afe) 4718947560046 (-0x87aec88a28ff8) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x235dbb0fd1a525f845c) 0x7b0495fb2d8e48 87314023001598240 0x9b16dc66546594 (-0x8f31e2bb9fa83c) 4991254988852 (-0x87b06efd67120) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x235e17d861ec60879f4) 0x7b047b93f9ad20 87314297896561440 0x9b171c6758a794 (-0x8f31ff5002943c) 5265892076852 (-0x87ad219bf4050) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x46bb2630a17f68a70da) 0xf6092cd2503ae8 0x26c66ca5ff4eb72 87306968794856108 (-80615435740006986) 9437895113856 (-4773912270336880) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x46bb761ec593468552a) 0xf6092bf357c0f8 0x26c6748523e4b02 87307514447420456 (-80611543040746694) 9982509971468 (-4774139071542720) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x46bc2fafe621bba405a) 0xf608f724effea8 0x26c67c85446cf02 87308064237346856 (-80611788537937094) 0x9941f40c20c (-4773685211255840) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:302349*1000000<=1000000*t+2521551*n₀+1260696*n₁-1162101*n₃-67279*tau+146*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
