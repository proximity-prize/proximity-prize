import ProximityPrize.SubmissionBinaryLower.CrossPlan435
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQX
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
private def _cfg : UgZCore.Cfg :=
  ⟨3386,2664,1072,443,0,10097,20753,22406781867,226439999,818357423,818469311,5936200000000000000,true,96228063384,3,⟨true,706,11203379200,128,171,427834,7252049049,18453331097,0,0⟩,⟨true,706,11203379200,128,171,427834,7252049049,33281728983,0,0⟩,26906121,171667777248,3152795604,180006503695593696,1404917936955789150708,37784438273476453314,36034088713128,4200311499540,26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780,21688970139,71067124613480,21682974945,71038087803532,21668484839,70977028259946,21688970139,71067124613480,21654000060,70916004780150,40291624659,159491052225752,40239679460,159217180856262,28633992775,101830198482290,28575447125,101555487146292⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13380865575 2664 13375622700 2663 14495693647 (-2144) (-1258) (-2144) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6157234592546117133020) 22001669715541733 47423408126812738 23707358751507082 (-23539796620263472) 28084015872 (-2903859783002892) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6157896521566027149112) 22001668720783080 47423687668982080 23707639365944268 (-23539145764868892) 309770326704 (-2903976305147664) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6158287323634824931492) 22001552198638308 47423969160265024 23707920857227212 (-23538980598808284) 591261609648 (-2903743129565544) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-12314469177568516987092) 44003339404198097 94846816195675706 47414717474044606 (-47079593211762074) 56168031744 (-5807719562457336) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-12315793035608337019276) 44003337414680791 94847375280014390 47415278702918978 (-47078291500972914) 619540653408 (-5807952606746880) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-12316574639745932584036) 44003104370391247 94847938262580278 47415841685484866 (-47077961168851698) 1182523219296 (-5807486255582640) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296314*1000000)
  (row:280018*1000000≤1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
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
