import ProximityPrize.SubmissionBinaryLower.NativeCorrectedZeroMiddle6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410Bridge
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedTotal (three)
open B6407LowTangent
open B6407BetaMarked B6407NativePlace
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def CorrectedCoverageAfterFieldSplit : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    (f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 421270) →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        ∀ s : KerD45Syzygy d.D, ∀ R T : FractionRing K[X],
          (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
            (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 →
          (d.D.gj 1≠0 → ∃ p qWr r : K[X],qWr≠0 ∧
            p^2=(d.D.gj 2*d.D.gj 0).derivative ∧ qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
            r^2=(d.D.gj 1*d.D.gj 0).derivative) →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (∀ z∈S,∀ d : NativeAt f z (P z) (Az z),
            (denominator (d.D.gj 2)).natDegree=den.natDegree) →
          LowerJetsStable f z → MiddleStable f z →
          (¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) →
          (¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) →
          (s.P0 ≠ 0 → rationalDerivative (nativeBetaCoefficient d.D)≠0 → FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            NonzeroSupportedRealization s) ∧
          (s.P0 = 0 → d.D.gj 1≠0 →
            ∀ p Q r : K[X], Q≠0 → p^2=(d.D.gj 2*d.D.gj 0).derivative →
            Q^2=(d.D.gj 2*d.D.gj 1).derivative → r^2=(d.D.gj 1*d.D.gj 0).derivative →
            NativeFlatBetaData s p Q r →
            6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤49385 →
            (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤142305 →
            ¬B6412ThirdMarked.Long.AffinePassFor f den.natDegree true →
            FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            CorrectedBetaRealization)

theorem coverage_after_field_split (core : CorrectedCoverageAfterFieldSplit) : CorrectedCoverageAfterZeroMiddle := by
  intro u₀ u₁ q hq f window gates derivativeGate plane6410 S P Az native gap density z hz d low s R T normal wronskians den red stable clean middle unpaid unpaid6410
  have h := core hq f window gates derivativeGate plane6410 S P Az native gap density z hz d low s
    R T normal wronskians den red stable clean middle unpaid unpaid6410
  refine ⟨?_,?_⟩
  · intro p0
    by_cases square : rationalDerivative (nativeBetaCoefficient d.D)=0
    · exact (BetaKernel.Table.nonzeroSquare.native_nonzero_square_excluded d low window gates plane6410 s p0 square unpaid).elim
    · exact h.1 p0 square
  · intro p0 bn nonpure tan marks affine
    obtain paid | ⟨p,Q,r,qn,p2,q2,r2,⟨flat⟩⟩ :=
      BetaKernel6410.PureRegular.pure_regular_payment_or_flat_beta_6410 hq f window gates derivativeGate plane6410 S P Az native gap d low s p0 bn den red (stable z hz d) unpaid
    · exact Or.inl paid
    · exact h.2 p0 bn p Q r qn p2 q2 r2 flat tan marks affine

theorem protocol_of_corrected_field_split (core : CorrectedCoverageAfterFieldSplit) :
    B6407LabelAlphabet.RemainingLabels :=
  protocol_of_corrected_zero_middle (coverage_after_field_split core)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
