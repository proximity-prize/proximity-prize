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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulX:affineMoments 1048575 2758 15305 15305 = ![38415561,319564004818,0,335086775135770258,3451225446020549987515,0,0,0]:=by
 apply udB 1048575 2758 15305 2759 6273 0 2758 0 2759 0 0 (by decide) _ _ uDcQ
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulY:affineMoments 1048575 2758 15305 15306 = ![38418319,319606216008,0,335131036730522605,3451902869728234658350,0,0,0]:=by
 rw[show (15306:ℕ)=15305+1 by decide,momentsNext,ulX]
 decide +kernel
theorem ufc:affineMoments 1048575 2758 15305 18064 = ![42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420]:=by
 apply udB 1048575 2758 15305 15306 1379 1 2758 2 2756 2 (-2) (by decide) _ _ ulY
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfC:affineMoments 1048575 2757 15301 2758 = ![3804661,6992966918,0,7332646789558391,15163913560806752588,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ulS:affineMoments 1048575 2757 15301 15302 = ![38394741,319324097414,0,334835214275622263,3447948443698766589260,0,0,0]:=by
 apply udB 1048575 2757 15301 2758 6272 0 2757 0 2758 0 0 (by decide) _ _ uBfC
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ulT:affineMoments 1048575 2757 15301 18058 = ![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=by
 apply udB 1048575 2757 15301 15302 1378 1 2756 2 2756 2 (-2) (by decide) _ _ ulS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2757 15301 18059 = ![42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502]:=by
 rw[show (18059:ℕ)=18058+1 by decide,momentsNext,ulT]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,710,10790864222,167,175,427830,7292809414,(if q=1 then 18081576484 else 32517850542),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  uhe.allowance 5147 26337 28157397363 227712682 q (672289540*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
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
  ⟨5135,2758,1210,1132,0,15305,26337,28141117133,234429999,790493464,790609300,5936200000000000000,true,183276039815,3,⟨true,731,11049186261,163,170,427835,7507384374,18554473483,0,0⟩,⟨true,731,11049186261,163,170,427835,7507384374,33356357029,0,0⟩,42221601,381313832118,3498385100,399836093300097558,4503416906673114083925,61203146147534769910,58367931128920,4825147173420,42195265,380970496956,3494581818,399476080690011801,4498138460144151640223,61120119438810730025,58288750603720,4818154206502,56710462784,251430740848846,56694449851,251336966784800,56669932229,251191570541547,56710462784,251430740848846,56645420122,251046230926314,90427932559,472193827565216,90338988767,471576097022744,88010845198,455081125692482,87892780864,454264013529487⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18940410225 2758 18935167350 2757 20239584439 (-2420) (-156) (-2420) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-9664361188605403432188) 33354700054969944 77514822705739588 38753073806721854 (-36693334566409182) 43937311880 (-3006407858936020) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-9664980386550421409726) 33354698493745139 77515159918130832 38753412833417126 (-36691771417554380) 384777903070 (-3006537158463286) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-9665434442674008496159) 33354569194217873 77515500464001112 38753753379287406 (-36691749465010676) 725323773350 (-3006278418687320) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-19328722364985570715316) 66709400067744623 155029645313419718 77506147564419494 (-73386669086399724) 87874623760 (-6012815714068758) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-19329960760875606670392) 66709396945295013 155030319738202206 77506825617810038 (-73383542788690120) 769555806140 (-6013074313123290) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-19330868873122780843258) 66709138346240481 155031000829942766 77507506709550598 (-73383498883602712) 1450647546700 (-6012556833571358) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:289862*1000000≤1000000*t+2325379*n₀+1162566*n₁-1100485*n₃-89951*tau+135*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
