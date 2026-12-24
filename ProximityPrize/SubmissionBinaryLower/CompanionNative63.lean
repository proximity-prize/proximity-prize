import ProximityPrize.SubmissionBinaryLower.CompanionPrice63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CompanionPrice63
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 12272
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def Persistent63 (t n₀ n₁ v E z:ℤ):Prop:=
 E+3*v≤3599 ∧ t≤275000 ∧ ∀ q:ℕ,q=1∨q=2 → AffinePassH41 q t n₀ n₁ v E z

theorem payment_of_nq63 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (pass:Persistent63 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5656000000000000000*q+2097152*(42*q)):=by
 classical
 obtain ⟨ec,upper,aff⟩:=pass
 have hi:f.WF≤5547107:=by omega
 have hc:exceptionalCount f+3*count f.k 3≤3599:=by omega
 have eq:(three f).card=count f.k 3:=by unfold three count;congr 1
 have h3:(three f).card≤79200:=by omega
 exact payment_of_affine_H41 hq f window kcap hi h3 hc d red S P Az native gap (aff q hq)
end ProximityPrize.SubmissionBinaryLower.CompanionPrice63
