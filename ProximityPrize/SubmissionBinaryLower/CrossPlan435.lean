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
  ⟨4800, 3000, 1380, 1200, 1, 14235, 26235, 28260040803, 244465006, 618176030, 618302030, 5936200000000000000, false, 0, 3,
   ⟨true,935,10830145009,167,138,428107,9599401378,20427449235,0,0⟩, ⟨true,935,10830145009,167,138,428107,9599401378,36056300259,0,0⟩,
   42715118, 368086848806, 4502249500, 385966603424751450, 4116016681594485869500, 74285259066844274750, 70844020882000, 6754499249500,
   42688884, 367754061660, 4497749500, 385617651203823384, 4111113265293180432660, 74189787902600249750, 70752972385000, 6745499250500,
   52038721900, 224615211223650, 52025578600, 224536973325850, 52001281900, 224398780662550, 52063031201, 224753507569950, 52001281900, 224398780662550, 91295568790, 475537296877190, 91206267069, 474917337023392, 85527002500, 435471746623250, 85410029497, 434675651528758⟩
abbrev affineWeight := _cfg.affineWeight
abbrev rawMargin := _cfg.rawMargin
abbrev udx := _cfg.udx
private theorem _cert : UgZCore.Cert _cfg :=
  ⟨ufc, ufa, priced 1 (.inl rfl), priced 2 (.inr rfl), (.inl rfl), by decide +kernel, uA43, uA42, uA4z, uA45, uA4z, uA6J, uA6I, uA57, uA55⟩
private theorem _aw : _cfg.checkAW 18072190125 3000 18066947250 2999 19965611519 (-2760) (-360) (-2758) = true := by decide +kernel
private theorem _rm10 : _cfg.checkRM 1 5 0 (-7496792430036471034306) 26388876911433324 60071030119467316 30032031602965516 (-29376869840678656) 2466897510026 (-2781723579750500) = true := by decide +kernel
private theorem _rm11 : _cfg.checkRM 1 42 0 (-7497706072454317635550) 26388875331944616 60071486383379942 30032489664833942 (-29375093253233208) 2924290688404 (-2781889996482000) = true := by decide +kernel
private theorem _rm12 : _cfg.checkRM 1 42 37 (-7498370415483698310050) 26388708915213116 60071945923379942 30032949204833942 (-29375033313233208) 3383497688404 (-2781556996519000) = true := by decide +kernel
private theorem _rm20 : _cfg.checkRM 2 10 0 (-14993584847947592785174) 52777753780177764 120142060141759830 60064063157349630 (-58753739633834308) 4933795016788 (-5563447155001000) = true := by decide +kernel
private theorem _rm21 : _cfg.checkRM 2 84 0 (-14995412132783285987662) 52777750621200348 120142972669585082 60064979281086482 (-58750186458943412) 5848581373544 (-5563779988464000) = true := by decide +kernel
private theorem _rm22 : _cfg.checkRM 2 84 74 (-14996740818842047336662) 52777417787737348 120143891749585082 60065898361086482 (-58750066578943412) 6766995373544 (-5563113988538000) = true := by decide +kernel
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤527181) (ec:E+3*n₃≤282503)
  (tight42:1000*t+1317*(n₀+n₁)≤321267000+1145*n₃) (upper:t≤424556) (ht:tau≤t)
  (row:284151*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*n₃-105408*tau+125*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 · apply UgZCore.aw1_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · apply UgZCore.aw2_of_check _aw; linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm10]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm20]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm11]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm21]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
 · rcases hq with rfl | rfl
   · rw [UgZCore.rawMargin_of_check _rm12]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
   · rw [UgZCore.rawMargin_of_check _rm22]; linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5667430) (n3:(three f).card≤94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):= UgZCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
