import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQe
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
private theorem uDcQ:affineMoments 1048575 2758 15305 2759 = ![3807420,7000576240,0,7340625730569880,15185919480116439250,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulX:affineMoments 1048575 2758 15305 15305 = ![38415561,319564004818,0,335086775135770258,3451225446020549987515,0,0,0]:=udB_m uDcQ (by decide +kernel)
private theorem ulY:affineMoments 1048575 2758 15305 15306 = ![38418319,319606216008,0,335131036730522605,3451902869728234658350,0,0,0]:=udB_s ulX (by decide +kernel)
theorem ufc:affineMoments 1048575 2758 15305 18064 = ![42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420]:=udB_t ulY (by decide +kernel)
private theorem uBfC:affineMoments 1048575 2757 15301 2758 = ![3804661,6992966918,0,7332646789558391,15163913560806752588,0,0,0]:=
 uel' (by decide +kernel)
private theorem ulS:affineMoments 1048575 2757 15301 15302 = ![38394741,319324097414,0,334835214275622263,3447948443698766589260,0,0,0]:=udB_m uBfC (by decide +kernel)
private theorem ulT:affineMoments 1048575 2757 15301 18058 = ![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=udB_t ulS (by decide +kernel)
theorem ufa:affineMoments 1048575 2757 15301 18059 = ![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=udB_s ulT (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,820,10921662576,165,155,428010,8434022470,(if q=1 then 19353587894 else 34491266835),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 5147 26337 28157397363 224790406 q (672289540*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA5J:rankKerD 5147 2758=57005194718/\localMoment 5147 2758=253180551118882:=
 ubt.ubs' (by decide +kernel)
theorem uA5I:rankKerD 5147 2757=56989091485/\localMoment 5147 2757=253086142704316:=
 ubt.ubs' (by decide +kernel)
theorem uA5K:rankKerD 5148 2758=57029791573/\localMoment 5148 2758=253326737526395:=
 ubt.ubs' (by decide +kernel)
theorem uA5H:rankKerD 5146 2757=56964507683/\localMoment 5146 2757=252940066064483:=
 ubt.ubs' (by decide +kernel)
theorem uA6Z:rankKerD 6406 2758=92341608150/\localMoment 6406 2758=485873383415007:=
 ubt.ubs' (by decide +kernel)
theorem uA6X:rankKerD 6404 2757=92251381894/\localMoment 6404 2757=485242115822807:=
 ubt.ubs' (by decide +kernel)
theorem uA6S:rankKerD 6295 2758=88874655684/\localMoment 6295 2758=461175468915366:=
 ubt.ubs' (by decide +kernel)
theorem uA6R:rankKerD 6292 2757=88755853550/\localMoment 6292 2757=460350329335351:=
 ubt.ubs' (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAQe
namespace ProximityPrize.SubmissionBinaryLower.uAQe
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
private def _cfg : UgZCore.Cfg :=
  ⟨5147,2758,1259,1148,1,15305,26337,28164830917,227086427,696525365,696641201,5936200000000000000,false,0,3,⟨true,820,10924509619,165,155,428010,8519981799,19442394266,0,0⟩,⟨true,820,10924509619,165,155,428010,8519981799,34625899928,0,0⟩,42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420,42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502,57005194718,253180551118882,56989091485,253086142704316,56964507683,252940066064483,57029791573,253326737526395,56964507683,252940066064483,92341608150,485873383415007,92251381894,485242115822807,88874655684,461175468915366,88755853550,460350329335351⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA5J, uA5I, uA5H, uA5K, uA5H, uA6Z, uA6X, uA6S, uA6R⟩
private theorem _aw : _cfg.checkAW 18940410225 2758 18935167350 2757 20482190295 (-2518) (-222) (-2516) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8486589033726925259088) 29389691216118709 68485122300361736 34238931328036358 (-32461700092974404) 3556605238866 (-2649020679435102) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8487224977478437946482) 29389689654893904 68485473302193292 34239284149069262 (-32460115259383378) 3908860666756 (-2649149978962368) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8487713173445978150419) 29389560355366638 68485827638764104 34239638485640074 (-32460084019225030) 4262915794700 (-2648891239186402) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16973178055271380147036) 58779382390042153 136970244502399294 68477862606916142 (-64923400139342640) 7113210473232 (-5298041355066922) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16974449942774405521824) 58779379267592543 136970946506062406 68478568248981950 (-64920230472160588) 7817721329012 (-5298299954121454) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16975426334709485929698) 58779120668538011 136971655179204030 68479276922123574 (-64920167991843892) 8525831584900 (-5297782474569522) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295232*1000000)
  (row:289247*1000000<=1000000*t+2325379*n₀+1162566*n₁-1100485*n₃-89951*tau+135*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
