import ProximityPrize.SubmissionBinaryLower.NativeCorrectedFieldSplit6407
import ProximityPrize.SubmissionBinaryLower.NativeCorrectedRegions6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedFamily6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaRegularPurePayment6407
import ProximityPrize.SubmissionBinaryLower.NativePureRegularDispatch6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTzero6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Connected
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6402HardFactor B6407Table4Common B6407NativePlace
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open BetaKernel.Table.NonzeroFields B6407BetaMarked B6407LowTangent
open BetaKernel.NativeTypes

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6700

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def CorrectedCoverageAfterLevelZero : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        ∀ s : KerD45Syzygy d.D, ∀ R T : FractionRing K[X],
          (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
            (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 →
          (d.D.gj 1≠0 → ∃ p Q r : K[X],Q≠0 ∧
            p^2=(d.D.gj 2*d.D.gj 0).derivative ∧ Q^2=(d.D.gj 2*d.D.gj 1).derivative ∧
            r^2=(d.D.gj 1*d.D.gj 0).derivative) →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (∀ z∈S,∀ d : NativeAt f z (P z) (Az z),
            (denominator (d.D.gj 2)).natDegree=den.natDegree) →
          LowerJetsStable f z → MiddleStable f z →
          (¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) →
          (s.P0≠0 → rationalDerivative (nativeBetaCoefficient d.D)≠0 → T≠0 →
            (∀ Q : K[X], Q^2=(d.D.gj 2*d.D.gj 1).derivative → nativeDifferentiatedProduct d.D Q=0) →
            (∀ Q : K[X], Q^2=(d.D.gj 2*d.D.gj 1).derivative → Q.derivative≠0) →
            FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) ∨
            NonzeroSupportedRealization s) ∧
          (s.P0=0 → d.D.gj 1≠0 →
            ∀ p Q r : K[X], Q≠0 → p^2=(d.D.gj 2*d.D.gj 0).derivative →
            Q^2=(d.D.gj 2*d.D.gj 1).derivative → r^2=(d.D.gj 1*d.D.gj 0).derivative →
            ∀ data : NativeFlatBetaData s p Q r, (data.d*data.e).derivative=0 →
            6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤20999 →
            (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤59999 →
            marginAt f den.natDegree (seedDegree den)≤0 → ¬AffinePassFor f den.natDegree →
            FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) ∨
            CorrectedBetaRealization)

theorem coverage_after_level_zero (core : CorrectedCoverageAfterLevelZero) :
    CorrectedCoverageAfterFieldSplit := by
  intro u₀ u₁ q hq f window gates derivativeGate S P Az native bad gap density z hz d low s R T normal wronskians den red stable clean middle unpaid
  have h := core hq f window gates derivativeGate S P Az native bad gap density z hz d low s
    R T normal wronskians den red stable clean middle unpaid
  refine ⟨?_,?_⟩
  · intro pn nonsquare
    let D := d.D
    have bn : D.gj 1≠0 := fun z => pn (native_P0_zero_of_middle_zero s z)
    have O_ne : rationalOdd (nativeBetaCoefficient D)≠0 := by
      intro zero
      apply nonsquare
      change (rationalOdd (nativeBetaCoefficient D))^2=0
      rw [zero,zero_pow (by decide : (2:ℕ)≠0)]
    obtain ⟨_,width⟩ := native_representative_beta_gates d low gates
    obtain ⟨p,Q,r,qn,p2,q2,r2⟩ := wronskians bn
    have lo : 5242874≤D.W_F := by
      have e := D.hWF_lo
      change 5242875≤D.W_F+1 at e
      omega
    have gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576 := by
      have g := native_pure_square_derivative_gate d low derivativeGate
      have b : ((3*(D.W_F-5242874)+4*(D.n0+D.n1):ℕ):ℤ)<1048576 := by exact_mod_cast g
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub lo,Nat.cast_ofNat] using b
    have Tn : T≠0 := by
      intro zero
      have eq := normal
      rw [zero,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero] at eq
      exact native_nonsquare_Tzero_excluded s bn p Q r qn p2 q2 r2 R eq O_ne low.orderCap width gateI
    have Qnonzero (Q' : K[X]) (sq : Q'^2=(D.gj 2*D.gj 1).derivative) : Q'≠0 := by
      intro zero
      exact pow_ne_zero 2 qn (by rw [q2,←sq,zero,zero_pow (by decide : (2:ℕ)≠0)])
    have flat (Q' : K[X]) (sq : Q'^2=(D.gj 2*D.gj 1).derivative) : nativeDifferentiatedProduct D Q'=0 := by
      by_contra ne
      exact native_differentiated_branch_excluded s pn bn p Q' r (Qnonzero Q' sq)
        p2 sq r2 R T normal low.orderCap width gateI ne
    have notFlat (Q' : K[X]) (sq : Q'^2=(D.gj 2*D.gj 1).derivative) : Q'.derivative≠0 := by
      intro qd
      exact BetaKernel.Table.flatWronskian.native_flat_wronskian_excluded d low window gates derivativeGate s pn
        p Q' r (Qnonzero Q' sq) p2 sq r2 O_ne qd (flat Q' sq) R T Tn normal unpaid
    exact h.1 pn nonsquare Tn flat notFlat
  · intro p0 bn p Q r qn p2 q2 r2 data tangent alphabet trueMargin affineFail
    by_cases diff : (data.d*data.e).derivative=0
    · exact h.2 p0 bn p Q r qn p2 q2 r2 data diff tangent alphabet trueMargin affineFail
    · let G : PlaceInputs d.D p Q r := ⟨bn,qn,p2,q2,r2⟩
      exact (native_level_zero_scored d low gates derivativeGate G p0 diff tangent alphabet
        den.natDegree (stable z hz d) affineFail).elim

theorem protocol_of_corrected_after_level_zero (core : CorrectedCoverageAfterLevelZero) :
    ProtocolClaim 6408 78705151 268435456 :=
  protocol_of_corrected_field_split (coverage_after_level_zero core)


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
