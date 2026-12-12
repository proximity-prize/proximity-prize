import ProximityPrize.SubmissionBinaryLower.NativeCorrectedAfterSecondCompanion6407
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminal6419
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

def CorrectedCoverageAfterAlphaTerminal : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    (f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 423870) →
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
          (s.P0=0 → d.D.gj 1≠0 →
            ∀ p Q r : K[X], Q≠0 → p^2=(d.D.gj 2*d.D.gj 0).derivative →
            Q^2=(d.D.gj 2*d.D.gj 1).derivative → r^2=(d.D.gj 1*d.D.gj 0).derivative →
            ∀ data : NativeFlatBetaData s p Q r, (data.d*data.e).derivative=0 →
            6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤52109 →
            (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤150004 →
            ¬B6412ThirdMarked.Long.AffinePassFor f den.natDegree true →
            FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            CorrectedBetaRealization)

theorem coverage_after_alpha_terminal (core : CorrectedCoverageAfterAlphaTerminal) :
    CorrectedCoverageAfterSecondCompanion := by
  intro u₀ u₁ q hq f window gates gate plane6410 S P Az native gap density z hz d low s R T normal
    wronskians den red stable clean middle unpaid unpaid6410
  refine ⟨?_,core hq f window gates gate plane6410 S P Az native gap density z hz d low s R T normal
    wronskians den red stable clean middle unpaid unpaid6410⟩
  intro pn nonsquare Tn flat qd witness
  obtain ⟨p,Q,r,qn,p2,q2,r2,A,Ysf,B,Czero,Φzero,level,shape⟩ := witness
  obtain ⟨j,J,e,jlo,jhi,Jn,en,cop,gd,ed,diff⟩ := level
  have bn : d.D.gj 1≠0 := fun z => pn (native_P0_zero_of_middle_zero s z)
  have width := (native_representative_beta_gates d low gates).2
  have On : rationalOdd (nativeBetaCoefficient d.D)≠0 := by
    intro z
    apply nonsquare
    change (rationalOdd (nativeBetaCoefficient d.D))^2=0
    rw [z,zero_pow (by decide : (2:ℕ)≠0)]
  obtain ⟨data⟩ := A.native_terminal_data B pn bn r p2 q2 r2 Tn Φzero normal width
  have rows := BetaKernel.Table.native_terminal_comparison_rows d low window gates plane6410 s pn p Q r qn
    p2 q2 r2 On R T Tn normal A B data unpaid gate (Or.inl ⟨low.degreeHi,low.weightHi,unpaid6410⟩)
  rcases B6419RTNative.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with paid | failRT
  · exact Or.inl paid
  have unpaidRT := B6419RTNative.failed_at_native d low failRT
  have hRT : BetaKernel.Table.easyFourthCuts6412.RTEnvelopeFailure6419 (BetaKernel.Table.terminalCoordinates A B r) :=
    BetaKernel.Table.rt_envelope_of_native_6419
      (wf := d.D.W_F) (n₀ := d.D.n0) (n₁ := d.D.n1) (n₃ := d.D.n3) (exc := B6407H16Total.nativeExceptional d.D)
      (by change (d.D.W_F : ℚ) = ((d.D.W_F : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (d.D.n0 : ℚ) = ((d.D.n0 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (d.D.n1 : ℚ) = ((d.D.n1 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (d.D.n3 : ℚ) = ((d.D.n3 : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (B6407H16Total.nativeExceptional d.D : ℚ) = ((B6407H16Total.nativeExceptional d.D : ℤ) : ℚ); exact (Int.cast_natCast _).symm)
      (by change (0 : ℚ) ≤ (d.D.n0 : ℚ); positivity)
      (by change (0 : ℚ) ≤ (d.D.n1 : ℚ); positivity)
      (by change (0 : ℚ) ≤ (d.D.n3 : ℚ); positivity)
      (by change (0 : ℚ) ≤ (B6407H16Total.nativeExceptional d.D : ℚ); positivity)
      unpaidRT
  exact (BetaKernel.Table.native_terminal_higher_of_rt_6419 data pn bn qn p2 q2 r2 Tn normal
    width low.orderCap d.primitiveFibre rows hRT j jlo J e Jn en gd ed diff).elim

theorem protocol_of_corrected_after_alpha_terminal (core : CorrectedCoverageAfterAlphaTerminal) :
    B6407LabelAlphabet.RemainingLabels :=
  protocol_of_corrected_after_second_companion (coverage_after_alpha_terminal core)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
