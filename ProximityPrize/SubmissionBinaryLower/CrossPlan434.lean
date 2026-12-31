import ProximityPrize.SubmissionBinaryLower.CrossPlan433
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQZ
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
  ⟨4400,2800,1229,1076,2,12959,24159,26153860135,239171375,774867092,774984692,5936200000000000000,true,149650100605,3,⟨true,745,10940170348,153,166,427839,7658821781,18596894977,0,0⟩,⟨true,745,10940170348,153,166,427839,7658821781,33365477524,0,0⟩,36294480,285973279920,3660626200,299864381188914000,2920262478443076708000,55117127417804713100,52563846272000,5125791346200,36270322,285692257194,3656706200,299569707835948872,2916474338380870217094,55040850479116763100,52491102834800,5118474013800,40634508400,161615010952100,40623545400,161554554554100,40602828400,161446178631100,40675971203,161831988103702,40623545400,161554554554100,70336507235,335576569502020,70261467822,335099295758948,66177821426,309154217528200,66079035799,308537656081452⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA4k, uA4j, uA4i, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 16524493425 2800 16519250550 2799 18148703615 (-2458) (-306) (-2454) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8021227158732257045552) 28104393096705142 64202614917712580 32096988745366580 (-31614666456804680) 4228770009398 (-3037424544653800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8021926536619616517570) 28104391754703228 64202968620891196 32097343981603196 (-31613308471796662) 4581302967998 (-3037559842783200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8022445928770208773770) 28104256456573828 64203325129211196 32097700489923196 (-31613264089556662) 4937231127998 (-3037289101484400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-16042454307113123093178) 56208786157139962 128405229752568358 64193977449310358 (-63229332872808924) 8457540013388 (-6074849085387600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-16043853062887842037214) 56208783473136134 128405937158925590 64194687921783590 (-63226616902792888) 9162605930588 (-6075119681646400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-16044891847189026549614) 56208512876877334 128406650175565590 64195400938423590 (-63226528138312888) 9874462250588 (-6074578199048800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:285458*1000000≤1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau+117*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5673535) (n3:(three f).card≤97615)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
