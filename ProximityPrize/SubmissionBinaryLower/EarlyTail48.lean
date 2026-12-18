import ProximityPrize.SubmissionBinaryLower.WindowCharge48
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace ProximityPrize.SubmissionBinaryLower.B6447Tail
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
attribute [local irreducible] rankKerD localMoment in
theorem cross_early53 (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hv:0≤ n₃) (he:0≤ E) (hz:0≤ tau)
  (plane:t+2*(n₀+n₁)≤480220) (ec:E+3*n₃≤201800)
  (tight42:1000*t+1317*(n₀+n₁)≤305140000+1142*n₃) (upper:t≤378126) (ht:tau≤ t)
  (row:281040*1000000≤1000000*t+2418287*n₀+1209023*n₁ - 1110541*n₃ - 74512*tau+28636*E):
  AffinePassH41 q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only [hn0,hn1,hv,ec,tight42,upper,ht]
 ·unfold affineWeight
  linarith only [hn0,hn1,hv,ec,tight42,upper,ht]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num [rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,B6402InterpolationPrice.regularCost,
    local_5242_2300.1,local_5242_2300.2,
    local_5242_2299.1,local_5242_2299.2,
    local_5504_2300.1,local_5504_2300.2,
    local_5502_2299.1,local_5502_2299.2,
    local_5243_2300.1,local_5243_2300.2,
    local_5241_2299.1,local_5241_2299.2,
    local_6211_2300.1,local_6211_2300.2,
    local_6209_2299.1,local_6209_2299.2,
    local_6418_2300.1,local_6418_2300.2,
    local_6415_2299.1,local_6415_2299.2] <;>
   linarith only [row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
end ProximityPrize.SubmissionBinaryLower.B6447Tail
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem early_row48 (t a b v e τ:ℤ)
  (an:0≤ a) (bn:0≤ b) (vn:0≤ v) (d:τ≤ t)
  (pe:0≤ e) (tg:131620 < e+v) (up:2097163+11*v≤7*t+8*(a+b)):
  281040*1000000≤1000000*t+2418287*a+1209023*b - 1110541*v - 74512*τ+28636*e:=by
 linarith
theorem early_tail48 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF - 5242874+2*(count f.k 0+count f.k 1)≤480220)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤305140000+1142*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<65601)
  (cap: ∀ i,f.k i≤3)
  (up:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
  (many: ¬ (exceptionalCount f+count f.k 3≤131620)):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 have ev:=window_charge6430 window
 have h:=window.height
 obtain ⟨den,_,red,_⟩:=stable_denominator_small f window.weightCap (by omega)
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw [f.fw] at w
 change den.natDegree+4*1048575+(1048575 - 1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 have row:=early_row48 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
 have pass:=B6447Tail.cross_early53 q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B6447Tail.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
