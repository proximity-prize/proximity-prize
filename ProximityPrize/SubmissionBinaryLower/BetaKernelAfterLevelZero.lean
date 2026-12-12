import ProximityPrize.SubmissionBinaryLower.NativeCorrectedFieldSplit6407
import ProximityPrize.SubmissionBinaryLower.NativeCorrectedRegions6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquarePhysical
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDerivativeClosure6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTzero6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6402HardFactor B6407Table4Common B6407NativePlace
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open BetaKernel.Table.NonzeroFields B6407LowTangent
open BetaKernel.NativeTypes

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6700

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def CorrectedCoverageAfterLevelZero : Prop :=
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
          (d.D.gj 1≠0 → ∃ p Q r : K[X],Q≠0 ∧
            p^2=(d.D.gj 2*d.D.gj 0).derivative ∧ Q^2=(d.D.gj 2*d.D.gj 1).derivative ∧
            r^2=(d.D.gj 1*d.D.gj 0).derivative) →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (∀ z∈S,∀ d : NativeAt f z (P z) (Az z),
            (denominator (d.D.gj 2)).natDegree=den.natDegree) →
          LowerJetsStable f z → MiddleStable f z →
          (¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) →
          (¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) →
          (s.P0≠0 → rationalDerivative (nativeBetaCoefficient d.D)≠0 → T≠0 →
            (∀ Q : K[X], Q^2=(d.D.gj 2*d.D.gj 1).derivative → nativeDifferentiatedProduct d.D Q=0) →
            (∀ Q : K[X], Q^2=(d.D.gj 2*d.D.gj 1).derivative → Q.derivative≠0) →
            FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            NonzeroSupportedRealization s) ∧
          (s.P0=0 → d.D.gj 1≠0 →
            ∀ p Q r : K[X], Q≠0 → p^2=(d.D.gj 2*d.D.gj 0).derivative →
            Q^2=(d.D.gj 2*d.D.gj 1).derivative → r^2=(d.D.gj 1*d.D.gj 0).derivative →
            ∀ data : NativeFlatBetaData s p Q r, (data.d*data.e).derivative=0 →
            6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤49385 →
            (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤142305 →
            ¬B6412ThirdMarked.Long.AffinePassFor f den.natDegree true →
            FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            CorrectedBetaRealization)

theorem coverage_after_level_zero (core : CorrectedCoverageAfterLevelZero) :
    CorrectedCoverageAfterFieldSplit := by
  intro u₀ u₁ q hq f window gates derivativeGate plane6410 S P Az native gap density z hz d low s R T normal wronskians den red stable clean middle unpaid unpaid6410
  have h := core hq f window gates derivativeGate plane6410 S P Az native gap density z hz d low s
    R T normal wronskians den red stable clean middle unpaid unpaid6410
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
      exact BetaKernel.Table.flatWronskian.native_flat_wronskian_excluded d low window gates derivativeGate plane6410 s pn
        p Q' r (Qnonzero Q' sq) p2 sq r2 O_ne qd (flat Q' sq) R T Tn normal unpaid (Or.inl ⟨low.degreeHi,low.weightHi,unpaid6410⟩)
    exact h.1 pn nonsquare Tn flat notFlat
  · intro p0 bn p Q r qn p2 q2 r2 data tangent alphabet affineFail
    by_cases diff : (data.d*data.e).derivative=0
    · exact h.2 p0 bn p Q r qn p2 q2 r2 data diff (by omega) (by omega) affineFail
    · have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
      have hi : f.WF ≤ 5542191 := d.weight ▸ low.degreeHi
      have n3 : (B6407MixedTotal.three f).card ≤ 23717 := by
        change B6407GateOrdinary.count f.k 3 ≤ 23717
        rw [← (B6407GateOrdinary.same_counts d cap).2.2.2]
        omega
      have nF : (B6407BetaMarked.finiteOnes f true).card ≤ 142305 := by
        have ff := congrArg Finset.card (native_representative_marker_sites d).1
        change (nativeFiniteOneSites d.D).card = (B6407BetaMarked.finiteOnes f true).card at ff
        omega
      rcases B6414ThirdMarkedA.Long.payment_or_affine_failure (marks := true) hq f window den red
          cap hi n3 nF S P Az native gap with paid | unpaidA
      · exact Or.inl paid
      · let G : PlaceInputs d.D p Q r := ⟨bn,qn,p2,q2,r2⟩
        exact (BetaKernel6410Models.native_level_zero_scored_6410 hq d low gates derivativeGate G p0 diff (by omega) (by omega)
          den.natDegree (stable z hz d) affineFail unpaidA).elim

theorem protocol_of_corrected_after_level_zero (core : CorrectedCoverageAfterLevelZero) :
    B6407LabelAlphabet.RemainingLabels :=
  protocol_of_corrected_field_split (coverage_after_level_zero core)


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

