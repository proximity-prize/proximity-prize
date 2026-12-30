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
  ⟨3386,2664,1067,443,0,10097,20753, 22400870167, 221638646,742782217,742894105,5936200000000000000,true,95865614779,3,⟨true,713,7964703676,180,176,427909,7330276351,15292882875,0,0⟩, ⟨true,713,7964703676,180,176,427909,7330276351,26921718876,0,0⟩,26906121,171667777248,3152795604,180006503695593696,1404917936955789150708,37784438273476453314,36034088713128,4200311499540,26885369,171468160878,3149247156,179797191001500107,1402732934324204575638,37727052173533691562,35979361002288,4194009456780,21688970139,71067124613480,21682974945,71038087803532,21668484839,70977028259946,21688970139,71067124613480,21654000060,70916004780150,40190643439,158962091738962,40138782750,158688893480042,28633992775,101830198482290,28575447125,101555487146292⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 13380865575 2664 13375622700 2663 14475263887 (-2134) (-1248) (-2134) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-5580277123549961698372) 19969802414980719 43043842218846118 21517978335364134 (-21365885747014252) 27981451872 (-2635685094422604) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-5580935758750843917664) 19969801420222066 43044120447377450 21518257636163310 (-21365236205257682) 308354124694 (-2635801616567376) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-5581323878543824238284) 19969684898077294 43044400625734634 21518537814520494 (-21365072352122834) 588532481878 (-2635568440985256) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-11160554239587448721316) 39939604803076069 86087684379742466 43035956641758710 (-42731771465263634) 55962903744 (-5271370185296760) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-11161871509989213159900) 39939602813558763 86088240836805130 43036515243357062 (-42730472381750494) 616708249388 (-5271603229586304) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-11162647749575173801140) 39939369769269219 86088801193519498 43037075600071430 (-42730144675480798) 1177064963756 (-5271136878422064) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤531379) (ec:E+3*n₃≤289394)
  (tight42:1000*t+1317*(n₀+n₁)≤322671000+1145*n₃) (upper:t≤428621) (ht:tau≤t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295738*1000000)
  (row:279735*1000000≤1000000*t+2157363*n₀+1078506*n₁-1072975*n₃-131578*tau+63*E):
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
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5671495) (n3:(three f).card≤96465)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
