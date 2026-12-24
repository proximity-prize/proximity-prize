import ProximityPrize.SubmissionBinaryLower.ExteriorResidual63
set_option autoImplicit false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}

def WindowPayment63 (cross:KerD45Data → Prop):Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q} {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
  (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree),
   ¬cross d.D → 1000000<S.card → NativeSharp63 d.D →
   2063≤(nativeFiniteOneSites d.D).card → 2063≤d.D.n1 → d.D.n1≤8669 →
   4096≤d.D.n1+(8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176) →
   FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q)

theorem payment_from_window63 {cross:KerD45Data → Prop} (finish:WindowPayment63 cross)
  (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (noCross:¬cross d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 rcases payment_or_sharp63 price hq window geom derivativeGate plane native gap hz d low s mid clean R T normal den red stable with pay|⟨many,win,fin,lo,hi,room⟩
 ·exact pay
 exact finish price hq window geom derivativeGate plane native gap hz d low s mid clean R T normal den red stable noCross many win fin lo hi room
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
