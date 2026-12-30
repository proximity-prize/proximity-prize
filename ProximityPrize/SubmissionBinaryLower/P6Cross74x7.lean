import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.FourTight69
import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQ5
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
private lemma uwF:affineMoments 1048575 2622 14441 2623 = ![3441376,6015525248,0,6307726379158976,0xac29f963f11b42d0,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2622 14441 14441 = ![34434081,270429790910,0,0x3ef6da90c5dbd2e,0x95682f175fca602241,0,0,0]:=udB_m uwF (by decide +kernel)
private lemma ulY:affineMoments 1048575 2622 14441 14442 = ![34436703,270467655212,0,0x3ef91c540c78b5d,0x95702412686edffb88,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2622 14441 17064 = ![37874145,323113797726,3006042592,0x4b3b0fdbbce73ce,0xc35878be5264dd5151,0x2b10f82d5fd4f4770,47351933989824,3941672918752]:=udB_t ulY (by decide +kernel)
private lemma uvX:affineMoments 1048575 2621 14437 2622 = ![3438753,6008647742,0,6300514801743779,0xabe6cbfa1d9dc5ca,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2621 14437 14438 = ![34414397,270215406194,0,0x3eea13516db03bb,0x9541ce1c5652e1846a,0,0,0]:=udB_m uvX (by decide +kernel)
private lemma ulT:affineMoments 1048575 2621 14437 17058 = ![37849217,322806507684,3002605150,0x4b28befd592aa11,0xc31a8607d3f472098b,0x2b013761836b91533,47284274821560,3935664271010]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2621 14437 17059 = ![37849217,322806507684,3002605150,0x4b28befd592aa11,0xc31a8607d3f472098b,0x2b013761836b91533,47284274821560,3935664271010]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1559,10781591164,158,90,427995,16022861481,(if q=1 then 26802355493 else 45594379589),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 4844 24929 26617074543 408266872 q (370413478*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uqL:rankKerD 4844 2622=47894928889/\localMoment 4844 2622=0xb689a0a39de9:=
 ubt.ubs' (by decide +kernel)
lemma uqK:rankKerD 4844 2621=47880724546/\localMoment 4844 2621=0xb6774885fdcd:=
 ubt.ubs' (by decide +kernel)
lemma uqM:rankKerD 5172 2622=55383440965/\localMoment 5172 2622=0xddcb5d328cf9:=
 ubt.ubs' (by decide +kernel)
lemma uAHR:rankKerD 4843 2621=47858763585/\localMoment 4843 2621=0xb65aa50f3e9e:=
 ubt.ubs' (by decide +kernel)
lemma uqJ:rankKerD 5170 2621=55319454975/\localMoment 5170 2621=0xdd73e7372871:=
 ubt.ubs' (by decide +kernel)
lemma uqQ:rankKerD 6009 2622=77050058119/\localMoment 6009 2622=381330415441082:=
 ubt.ubs' (by decide +kernel)
lemma uqP:rankKerD 6007 2621=76970130627/\localMoment 6007 2621=380804239629898:=
 ubt.ubs' (by decide +kernel)
lemma uqO:rankKerD 5757 2622=70140166585/\localMoment 5757 2622=335577544328966:=
 ubt.ubs' (by decide +kernel)
lemma uqN:rankKerD 5754 2621=70038448771/\localMoment 5754 2621=334926279615649:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQ5
namespace ProximityPrize.SubmissionBinaryLower.uAQ5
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
  ⟨4844,2622,1166,913,328,14441,24929,26617074543,408266872,370303354,370413478,0x52619e72dbac8000,true,157742114695,2,
   ⟨true,1559,10781591164,158,90,427995,16022861481,26802355493,0,0⟩,⟨true,1559,10781591164,158,90,427995,16022861481,45594379589,0,0⟩,
   37874145,323113797726,3006042592,0x4b3b0fdbbce73ce,0xc35878be5264dd5151,0x2b10f82d5fd4f4770,47351933989824,3941672918752,
   37849217,322806507684,3002605150,0x4b28befd592aa11,0xc31a8607d3f472098b,0x2b013761836b91533,47284274821560,3935664271010,
   47894928889,0xb689a0a39de9,47880724546,0xb6774885fdcd,47858763585,0xb65aa50f3e9e,55383440965,0xddcb5d328cf9,55319454975,0xdd73e7372871,77078141816,381519837281885,76998194440,380993463229637,70140166585,335577544328966,70038448771,334926279615649⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inr (by decide +kernel)),by decide +kernel,uqL,uqK,uAHR,uqM,uqJ,(ubt.ubs' (by decide +kernel)),(ubt.ubs' (by decide +kernel)),uqO,uqN⟩
private lemma _aw : _cfg.checkAW 17891835225 2622 17886592350 2621 19196440543 (-2332) (-506) (-1676) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0xdb97c6e8b2a667fd7c) 0x31cae7653b63d2 0x738ce3e6359424 0x39c4b257214396 (-0x36d377a77eb9a8) 0xfd3d21c6ebf8 (-0x485a502275f44) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0xdb9f5188a148129c0e) 0x31cae711c2a92d 0x738d2842fbf13c 0x39c4f714c4daf8 (-0x36d25daba00670) 0xfca6f51e5416 (-0x485bee003c2da) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0xdba4dafe3726dcc6e3) 0x31cacd33e64597 0x738d6d517f7d54 0x39c53c23486710 (-0x36d24eafb89d2c) 0xfcd8969a4a8e (-0x4858b1cb649e4) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x1b72f8dc7728ee749b4) 0x6395cec8353f23 0xe719c7c72eed3a 0x738964aba47e20 (-0x6da6ef4c818a20) 556878002281664 (-0x90b4a041a4b06) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x1b73ea3074fd23c86d8) 0x6395ce2143c9d9 0xe71a5080bba76a 0x7389ee26ebace4 (-0x6da4bb54c423b0) 555588013599996 (-0x90b7dbfd31232) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x1b749b5f27b8fd0dc82) 0x63959a658b02ad 0xe71ada9dc2bf9a 0x738a7843f2c514 (-0x6da49d5cf55128) 556014338906604 (-0x90b1639382046) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(j:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(b:0<=n₀)(c:0<=n₁)(g:0<=n₃)(e:0<=E)(h:0<=tau)(k:t+2*(n₀+n₁)<=531401)(d:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(f:tau<=t)(width:0<=1301961094-1*t-2330*n₀-2330*n₁-504*n₃-1674*E-2622*tau)(i:1<=-289093248142538+1000000000*t+2320632483*n₀+1160179016*n₁-1101088056*n₃+19823068*E-90825385*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k,width]};{apply UgZCore.aw2_of_check _aw;linarith only[b,c,g,e,h,d,a,upper,f,k,width]};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[i,b,c,g,e,h,d,f,upper,a]}};{rcases j with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[i,b,c,g,e,h,d,f,upper,a]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[i,b,c,g,e,h,d,f,upper,a]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZAFuCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
