import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQL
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
private lemma uDcV:affineMoments 1048575 2856 18769 2857 = ![4082653,7773371312,0,8150958936794744,0xf253534fc6cf49ae,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulX:affineMoments 1048575 2856 18769 18769 = ![49535281,499229915540,0,0x743c63b591eeb94,0x16584d65df2a2679b26,0,0,0]:=udB_m uDcV (by decide +kernel)
private lemma ulY:affineMoments 1048575 2856 18769 18770 = ![49538137,499283519804,0,0x743f95a502ec660,0x165937a5f3253d001b2,0,0,0]:=udB_s ulX (by decide +kernel)
lemma ufc:affineMoments 1048575 2856 18769 21626 = ![53616505,579715053840,3884645044,0x86f9ac2c47f36b0,0x1bfd90a047e2e4a16f4,0x475baca141cffbbf2,78459146604776,5548243773940]:=udB_t ulY (by decide +kernel)
private lemma uBfH:affineMoments 1048575 2855 18765 2856 = ![4079796,7765211720,0,8142402996693140,0xf1fc831ce654d20e,0,0,0]:=
 uel' (by decide +kernel)
private lemma ulS:affineMoments 1048575 2855 18765 18766 = ![49510801,498897095250,0,0x74288d47c454aa7,0x16538f9eb0b0ed99b38,0,0,0]:=udB_m uBfH (by decide +kernel)
private lemma ulT:affineMoments 1048575 2855 18765 21620 = ![53586313,579254644606,3880566676,0x86de3ae4afb164b,0x1bf64333b3548d568a6,0x47446e0b5363bc91a,78359312237360,5540478562220]:=udB_t ulS (by decide +kernel)
lemma ufa:affineMoments 1048575 2855 18765 21621 = ![53586313,579254644606,3880566676,0x86de3ae4afb164b,0x1bf64333b3548d568a6,0x47446e0b5363bc91a,78359312237360,5540478562220]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,912,10862723072,192,144,427941,9368637273,(if q=1 then 20229263193 else 35775318483),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6451 30193 32588372859 238483624 q (633518866*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6g:rankKerD 6451 2856=96456662102/\localMoment 6451 2856=514035685068506:=
 ubt.ubs' (by decide +kernel)
lemma uA6f:rankKerD 6451 2855=96429387366/\localMoment 6451 2855=513852814151930:=
 ubt.ubs' (by decide +kernel)
lemma uA6h:rankKerD 6452 2856=96489442582/\localMoment 6452 2856=514273474788778:=
 ubt.ubs' (by decide +kernel)
lemma uA6e:rankKerD 6450 2855=96396622645/\localMoment 6450 2855=513615181361540:=
 ubt.ubs' (by decide +kernel)
lemma uA7l:rankKerD 7686 2856=141293832337/\localMoment 7686 2856=867459075677236:=
 ubt.ubs' (by decide +kernel)
lemma uA7k:rankKerD 7684 2855=141172994430/\localMoment 7684 2855=866477894350490:=
 ubt.ubs' (by decide +kernel)
lemma uA7x:rankKerD 8179 2856=161625858806/\localMoment 8179 2856=0x3b630d0fa585a:=
 ubt.ubs' (by decide +kernel)
lemma uA7w:rankKerD 8176 2855=161450354016/\localMoment 8176 2855=0x3b4d0389233ce:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQL
namespace ProximityPrize.SubmissionBinaryLower.uAQL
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
  ⟨6451,2856,1235,1728,1,18769,30193,32588372859,238483624,633398914,633518866,0x52619e72dbac8000,false,0,3,
   ⟨true,912,10862723072,192,144,427941,9368637273,20229263193,0,0⟩,⟨true,912,10862723072,192,144,427941,9368637273,35775318483,0,0⟩,
   53616505,579715053840,3884645044,0x86f9ac2c47f36b0,0x1bfd90a047e2e4a16f4,0x475baca141cffbbf2,78459146604776,5548243773940,
   53586313,579254644606,3880566676,0x86de3ae4afb164b,0x1bf64333b3548d568a6,0x47446e0b5363bc91a,78359312237360,5540478562220,
   96456662102,514035685068506,96429387366,513852814151930,96396622645,513615181361540,96489442582,514273474788778,96396622645,513615181361540,141293832337,867459075677236,141172994430,866477894350490,161625858806,0x3b630d0fa585a,161450354016,0x3b4d0389233ce⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA6g,uA6f,uA6e,uA6h,uA6e,uA7l,uA7k,uA7x,uA7w⟩
private lemma _aw : _cfg.checkAW 22675434375 2856 22670191500 2855 24231832759 (-2470) 986 (-2468) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x21fed68d81939d1a580) 0x789519463e17f0 83004910593137260 0x936f3831ee291c (-0x896b66878ae564) 4351046564546 (-0x92d5d46df318c) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x21ff39c8141a81e4964) 0x789518d0109723 83005278808596846 0x936f8e7dcc7c48 (-0x896935acb7f326) 4721079874980 (-0x92d7eb4f6e1f0) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x21ffb0ceff194c23870) 0x7894f761f8e6bf 83005651530648366 0x936fe545c3a608 (-0x896958511db966) 5093500127268 (-0x92d3bcfc8f588) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x43fdad1a1cacea98c5c) 0xf12a32894a8657 0x24dc90d7d3914b2 82998217380501620 (-77360319767376802) 8702093123076 (-5166306865195000) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x43fe738f41bab42d424) 0xf12a319cef84bd 0x24dc9b8f3ed22b6 82998958660599500 (-77355502061489958) 9442159743944 (-5166594027129024) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x43ff619d17b848ab23c) 0xf129eec0c023f5 0x24dca6683db7636 82999704104702540 (-77355799635532710) 0x943d887f8c8 (-5166019401461744) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:296088*1000000<=1000000*t+2446384*n₀+1223102*n₁-1143624*n₃-74742*tau+147*E):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
