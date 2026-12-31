import ProximityPrize.SubmissionBinaryLower.CrossPlan434
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAQa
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
  ⟨4800,3000,1349,1168,2,14235,26235,28278077311,256171375,723531729,723657729,5936200000000000000,true,195410953095,3,⟨true,798,10837076913,167,158,427847,8201927643,19036907404,0,0⟩,⟨true,798,10837076913,167,158,427847,8201927643,33973953499,0,0⟩,42715118,368086848806,4502249500,385966603424751450,4116016681594485869500,74285259066844274750,70844020882000,6754499249500,42688884,367754061660,4497749500,385617651203823384,4111113265293180432660,74189787902600249750,70752972385000,6745499250500,52038721900,224615211223650,52025578600,224536973325850,52001281900,224398780662550,52087346503,224891861537852,52025578600,224536973325850,90288234175,468467767255350,90199593622,467854748444958,84521834996,428595255236338,84405724905,427808342663030⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, (by decide +kernel), (by decide +kernel), (.inr (by decide +kernel)), by decide +kernel, uA43, uA42, uA4z, (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)), (ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel))⟩
private theorem _aw : _cfg.checkAW 18072190125 3000 18066947250 2999 19833284095 (-2698) (-362) (-2694) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-8817162633861243608748) 30886394124783240 70308550340981054 35149960200692654 (-34350192783636256) 4761164164774 (-3255824225250500) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-8818058254719921456328) 30886392545294532 70308996276266498 35150407933933898 (-34348453293555494) 5205756687658 (-3255990641982000) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-8818700565233206130828) 30886226128563032 70309445493266498 35150857150933898 (-34348393020555494) 5654307687658 (-3255657642019000) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-17634325255536694798058) 61772788206877596 140617100584787306 70299920352803906 (-68700385519796356) 9522328323036 (-6511648446001000) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-17636116497254050493218) 61772785047900180 140617992455358194 70300815819286394 (-68696906539634832) 10411513368804 (-6511981279464000) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-17637401118280619842218) 61772452214437180 140618890889358194 70301714253286394 (-68696785993634832) 11308615368804 (-6511315279538000) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤533485) (ec:E+3*n₃≤292844)
  (tight42:1000*t+1317*(n₀+n₁)≤323375000+1145*n₃) (upper:t≤430661) (ht:tau≤t)
  (row:285527*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*n₃-105408*tau+125*E):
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
