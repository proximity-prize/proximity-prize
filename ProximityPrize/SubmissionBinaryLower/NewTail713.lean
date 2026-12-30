import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.TailCapture49
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAY1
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
private lemma uAPf:affineMoments 1048575 1938 14143 1939 = ![1880830,2430032360,0,0x90d74c53cf924,0x336829db0effcc2f,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAPd:affineMoments 1048575 1938 14143 14143 = ![25538284,192647794298,0,0x2cdab0e6e78e5ba,0x67d488ca288b07ac4d,0,0,0]:=udB_m uAPf (by decide +kernel)
private lemma uAPe:affineMoments 1048575 1938 14143 14144 = ![25540222,192675203432,0,0x2cdc5321b9a06f3,0x67da2ce32244521854,0,0,0]:=udB_s uAPd (by decide +kernel)
lemma ufc:affineMoments 1048575 1938 14143 16082 = ![27418144,220448730528,1214076250,0x3353c11570d9be0,0x7f392a822f923646a0,0x10afd6857d7739cf9,18347423574080,1176743170330]:=udB_t uAPe (by decide +kernel)
private lemma uAEG:affineMoments 1048575 1937 14139 1938 = ![1878891,2426274578,0,0x909df5832fb65,0x334d08a7995cdc41,0,0,0]:=
 uel' (by decide +kernel)
private lemma uAEE:affineMoments 1048575 1937 14139 14140 = ![25520266,192467470566,0,0x2ccff1621b7231c,0x67b5ef5bf854a7a5f0,0,0,0]:=udB_m uAEG (by decide +kernel)
private lemma uAEF:affineMoments 1048575 1937 14139 16076 = ![27396250,220204206670,1212198328,0x33452df32956654,0x7f0b3f3b32fc564634,0x10a7f5d4404041a5c,18313589055344,1174316895752]:=udB_t uAEE (by decide +kernel)
lemma ufa:affineMoments 1048575 1937 14139 16077 = ![27396250,220204206670,1212198328,0x33452df32956654,0x7f0b3f3b32fc564634,0x10a7f5d4404041a5c,18313589055344,1174316895752]:=udB_s uAEF (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1564,11030402711,136,87,427998,16080909746,(if q=1 then 27109215305 else 46179069020),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4819 21895 23439614543 409750896 q (369320718*q)
   (0x526f1e70055b1800*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma u0W:rankKerD 4819 1938=37185425390/\localMoment 4819 1938=0x84141933ec3d:=
 ubt.ubs' (by decide +kernel)
lemma u0V:rankKerD 4819 1937=37169660079/\localMoment 4819 1937=0x84027186c667:=
 ubt.ubs' (by decide +kernel)
lemma u0U:rankKerD 4818 1937=37152863407/\localMoment 4818 1937=0x83ed7ed0208c:=
 ubt.ubs' (by decide +kernel)
lemma u0Y:rankKerD 5248 1938=44752096073/\localMoment 5248 1938=0xaa6dade6d104:=
 ubt.ubs' (by decide +kernel)
lemma u0X:rankKerD 5246 1937=44695928773/\localMoment 5246 1937=0xaa2547e4f55c:=
 ubt.ubs' (by decide +kernel)
lemma u0a:rankKerD 5642 1938=52330021198/\localMoment 5642 1938=0xd3a2ffe08ee4:=
 ubt.ubs' (by decide +kernel)
lemma u0Z:rankKerD 5640 1937=52267272916/\localMoment 5640 1937=0xd34d6b0c6714:=
 ubt.ubs' (by decide +kernel)
lemma u0c:rankKerD 6048 1938=60768370873/\localMoment 6048 1938=286495708734340:=
 ubt.ubs' (by decide +kernel)
lemma u0b:rankKerD 6045 1937=60676965076/\localMoment 6045 1937=285921984513425:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨4819,1938,825,1229,429,14143,21895,23439614543,409750896,369239322,369320718,0x526f1e70055b1800,true,88369478725,2,
   ⟨true,1564,11030402711,136,87,427998,16080909746,27109215305,0,0⟩,⟨true,1564,11030402711,136,87,427998,16080909746,46179069020,0,0⟩,
   27418144,220448730528,1214076250,0x3353c11570d9be0,0x7f392a822f923646a0,0x10afd6857d7739cf9,18347423574080,1176743170330,
   27396250,220204206670,1212198328,0x33452df32956654,0x7f0b3f3b32fc564634,0x10a7f5d4404041a5c,18313589055344,1174316895752,
   37185425390,0x84141933ec3d,37169660079,0x84027186c667,37152863407,0x83ed7ed0208c,44752096073,0xaa6dade6d104,44695928773,0xaa2547e4f55c,52370023115,0xd3dc7d541eb4,52307240635,0xd386d67b8aec,60768370873,286495708734340,60676965076,285921984513425⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel))⟩
private lemma _aw : _cfg.checkAW 16862134575 1938 16856891700 1937 17692349879 (-1650) 808 (-792) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xa3babf5fc0d478928e) 0x23f00a972d74ee 0x581fcd077b9130 0x2c0e9b7ae3cce6 (-0x27babc7ec742b8) 405294484614602 (-693374874399710) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xa3bc7f44a9bec9ff74) 0x23f00a5ac236ac 0x581fe72f0d392c 0x2c0eb5ec8b6ce2 (-0x27b9f33e3473ba) 404391768693550 (-693419725737846) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xa3be9a81fcf7ee8bcb) 0x23efffe9691b14 0x582001e08db860 0x2c0ed09e0bec16 (-0x27ba00508cd24a) 404446799319838 (-693329953578460) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x147757eb81157d2a9aa) 0x47e0152cb8e142 0xb03f9a0af610a6 0x581d36f3c72012 (-0x4f7578fbc0627a) 810588968130964 (-0x4ed3dd60ec01a) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x14778fe81e32c758376) 0x47e014b3e264be 0xb03fce5a19609e 0x581d6bd716600a (-0x4f73e67a9ac47e) 808783536288860 (-0x4ed52b8c0f74a) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1477d34fc899ebe9c24) 0x47dfffd1302d8e 0xb04003bd1a5f06 0x581da13a175e72 (-0x4f74009f4b819e) 808893597541436 (-0x4ed28eb141416) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(i:0<=n₃)(g:0<=E)(j:0<=tau)(b:t+2*(n₀+n₁)<=531401)(f:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(h:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(k:298917634073<=1000000*t+2449384*n₀+1224559*n₁-1102810*n₃-68473*tau+40456*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[d,e,i,g,j,f,a,upper,h,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[k,d,e,i,g,j,f,h,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x526f1e70055b1800*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
end
