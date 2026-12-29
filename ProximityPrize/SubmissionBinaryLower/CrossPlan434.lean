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
  ⟨4400, 2800, 1260, 1100, 1, 12959, 24159, 26143508803, 230535887, 662146711, 662264311, 5936200000000000000, false, 0, 3,
   ⟨true,832,11305236314,148,151,428014,8649035464,19952174626,0,0⟩, ⟨true,832,11305236314,148,151,428014,8649035464,35580929961,0,0⟩,
   36294480, 285973279920, 3660626200, 299864381188914000, 2920262478443076708000, 55117127417804713100, 52563846272000, 5125791346200,
   36270322, 285692257194, 3656706200, 299569707835948872, 2916474338380870217094, 55040850479116763100, 52491102834800, 5118474013800,
   40634508400, 161615010952100, 40623545400, 161554554554100, 40602828400, 161446178631100, 40655237001, 161723474877900, 40602828400, 161446178631100, 71195090830, 341108654595680, 71119441089, 340625487270682, 66821493950, 313202919438400, 66722108947, 312580488727708⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inl rfl), by decide +kernel, uA4k, uA4j, uA4i, uA4l, uA4i, uA5t, uA5s, uA5d, uA5c⟩
private theorem _aw : _cfg.checkAW 16524493425 2800 16519250550 2799 18280135039 (-2520) (-320) (-2518) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-6832534044395456977186) 24015988581872460 54863270780170238 27428100874178238 (-27041254052412120) 2140757005926 (-2595560651133800) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-6833250402093825544884) 24015987239870546 54863633480955944 27428465108021944 (-27039870241118092) 2504408215220 (-2595695949263200) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-6833788857058154761084) 24015851941741146 54863998981755944 27428830608821944 (-27039823828318092) 2869618935220 (-2595425207964400) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-13665068078473537420446) 48031977127474598 109726541477483674 54856201706933674 (-54082508063984636) 4281514009140 (-5191121298347600) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-13666500793870274555842) 48031974443470770 109727266879055086 54856930174621086 (-54079740441396580) 5008816427728 (-5191391894606400) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-13667577703798932988242) 48031703847211970 109727997880655086 54857661176221086 (-54079647615796580) 5739237867728 (-5190850412008800) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=529289) (ec:E+3*n₃<=285944)
  (tight42:1000*t+1317*(n₀+n₁)<=321973000+1145*n₃) (upper:t<=426595) (ht:tau<=t)
  (row:284554*1000000<=1000000*t+2284487*n₀+1142110*n₁-1125920*n₃-108072*tau+117*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 . rcases hq with rfl | rfl
   . rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   . rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669469) (n3:(three f).card<=95315)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82131)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
