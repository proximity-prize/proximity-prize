import ProximityPrize.SubmissionBinaryLower.NativeCorrectedAfterFirstDiscriminantAndLevelZero6407
import ProximityPrize.SubmissionBinaryLower.NativeCrossPayment6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaSmallPowerPhysical
import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418PTH16Ext
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPowers6407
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

/-- The actual second alpha layer with vanishing companion. -/
def NativeZeroSecondPhiWitness {D : KerD45Data} (s : KerD45Syzygy D) (R T : FractionRing K[X]) : Prop :=
  ∃ p Q r : K[X], Q≠0 ∧ p^2=(D.gj 2*D.gj 0).derivative ∧
    Q^2=(D.gj 2*D.gj 1).derivative ∧ r^2=(D.gj 1*D.gj 0).derivative ∧
    ∃ A : NativeAlphaData s p Q R T, Squarefree A.Y ∧
      ∃ B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q,
        A.discriminant=0 ∧ A.secondPhi B=0 ∧
        (∃ j : ℕ, ∃ J e : K[X], 3≤j ∧ j≤19 ∧ J≠0 ∧ e≠0 ∧ IsCoprime J e ∧
          A.secondG B=J^(2^j) ∧ B.den=e^(2^j) ∧ (J*e).derivative≠0) ∧
        (let W := A.layer.num*B.den+B.num*A.layer.den
         let gg := alphaG (C A.gamma) A.nu B.num B.den
         let Y₁ := alphaY (C A.eta) B.num B.den
         let Φz := planeMap B.den*R+planeMap gg*T
         A.P=B.next*(planeMap W)^2 ∧ Squarefree Y₁ ∧
           Φz^4+(planeMap (C A.gamma))^4*planeMap Y₁*T^4=
             (planeMap B.den)^4*(R^4+planeMap Ndom*T^4))

/-- The remaining alpha companion vanishes, and the beta levels are positive. -/
def CorrectedCoverageAfterSecondCompanion : Prop :=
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
            NativeZeroSecondPhiWitness s R T →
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

theorem coverage_after_second_companion (core : CorrectedCoverageAfterSecondCompanion) :
    CorrectedCoverageAfterFirstDiscriminantAndLevelZero := by
  intro u₀ u₁ q hq f window gates gate plane6410 S P Az native gap density z hz d low s R T normal wronskians den red stable clean middle unpaid unpaid6410
  have h := core hq f window gates gate plane6410 S P Az native gap density z hz d low s
    R T normal wronskians den red stable clean middle unpaid unpaid6410
  refine ⟨?_,h.2⟩
  intro pn nonsquare Tn flat qd witness
  obtain ⟨p,Q,r,qn,p2,q2,r2,A,Ysf,B,Czero,shape⟩ := witness
  have On : rationalOdd (nativeBetaCoefficient d.D)≠0 := by
    intro z
    apply nonsquare
    change (rationalOdd (nativeBetaCoefficient d.D))^2=0
    rw [z,zero_pow (by decide : (2:ℕ)≠0)]
  by_cases Φzero : A.secondPhi B=0
  · have bn : d.D.gj 1≠0 := fun z => pn (native_P0_zero_of_middle_zero s z)
    have width := (native_representative_beta_gates d low gates).2
    obtain ⟨j,J,e,jHi,Jn,en,cop,gd,ed,diff⟩ := A.second_exact_level B bn width
    by_cases small : j≤2
    · rcases B6418PTH16Ext.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with pay | failedPT
      · left
        simpa only [denominatorReserve] using pay
      · exact (BetaKernel.Table.alphaSmallPower.native_small_power_excluded_pt6418 d low window gates gate plane6410
          s pn p Q r qn p2 q2 r2 On R T Tn normal A B Φzero j small J e Jn en diff gd ed
          unpaid (fun h => unpaid6410 (Or.inr h)) (B6418PTH16Ext.failed_at_native d low failedPT)).elim
    · have large : 3≤j := by omega
      exact h.1 pn nonsquare Tn flat qd
        ⟨p,Q,r,qn,p2,q2,r2,A,Ysf,B,Czero,Φzero,⟨j,J,e,large,jHi,Jn,en,cop,gd,ed,diff⟩,shape⟩
  · left
    exact BetaKernel.Table.native_companion_direct_payment6412 hq S P Az native
      gap hz d den red (stable z hz d) low window gates gate plane6410 s pn
      p Q r qn p2 q2 r2 On R T Tn normal A B Φzero unpaid (fun h => unpaid6410 (Or.inl h))

theorem protocol_of_corrected_after_second_companion (core : CorrectedCoverageAfterSecondCompanion) :
    B6407LabelAlphabet.RemainingLabels :=
  protocol_of_corrected_after_first_discriminant_and_level_zero (coverage_after_second_companion core)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
