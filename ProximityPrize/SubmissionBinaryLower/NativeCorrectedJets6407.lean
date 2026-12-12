import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamily6412
import ProximityPrize.SubmissionBinaryLower.NativeCorrectedRegions6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410Bridge
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.LowTangentPayment6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelGroupedAlphabet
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

/-- The remaining coverage after selection of a clean representative and
both the mixed tangent and grouped finite-alphabet pricing branches. -/
def CorrectedCoverageAfterJetPricing : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → B6407SmallGateOrdinary.Geometry f → B6407SmallGateOrdinary.DerivativeGate f →
    (f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 416360) →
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
          (s.P0 ≠ 0 → FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            NonzeroSupportedRealization s) ∧
          (s.P0 = 0 → (d.D.gj 1=0 ∨ rationalDerivative (nativeBetaCoefficient d.D)≠0) →
            6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤43913 →
            (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤126769 →
            ¬B6412ThirdMarked.Long.AffinePassFor f den.natDegree true →
            FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
            CorrectedBetaRealization)

private theorem grouped_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (small : B6407GroupedAlphabet.twiceCharge f≤126769) :
    (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤126769 := by
  have e : B6407H16Total.nativeExceptional d.D=(B6407LabelAlphabet.exceptions f).card := by
    unfold B6407H16Total.nativeExceptional B6407LabelAlphabet.exceptions
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
  have n : d.D.n3=(B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,←d.orders]
    have cap := low.orderCap i
    omega
  rw [e,n,(native_representative_marker_sites d).1]
  unfold B6407GroupedAlphabet.twiceCharge B6407BetaMarked.finiteOnes at small
  simp only [ite_true] at small
  omega

theorem pricing_after_jet_payment (core : CorrectedCoverageAfterJetPricing) : JetStabilizedPricing := by
  intro u₀ u₁ q hq f window gates derivativeGate plane6410 S P Az native gap density z hz d low s R T normal wronskians den red stable clean middle
  rcases B6407H16Total.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with paid|fail
  · exact paid
  have unpaid := B6407H16Total.failed_at_native d low fail
  rcases B6410H16Total.either_payment_or_failed_with_reserve hq f window S P Az native gap z d low with paid|fail6410
  · exact paid
  have unpaid6410 := B6410H16Total.failed_at_native d low fail6410
  rcases B6407GroupedAlphabet.payment_or_small hq f (window.height.trans_le (by omega)) S P Az native with paid|grouped
  · exact paid
  have result := core hq f window gates derivativeGate plane6410 S P Az native gap density z hz d low s
    R T normal wronskians den red stable clean middle unpaid unpaid6410
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  by_cases zero : s.P0=0
  · rcases payment_or_ceiling f hq window S P Az native d clean s zero R T normal with paid|ceiling
    · exact paid
    have ng := grouped_native d low grouped
    have nt := native_ceiling d low ceiling
    by_cases pure : d.D.gj 1=0 ∨ rationalDerivative (nativeBetaCoefficient d.D)≠0
    · have hi : f.WF≤5540540 := d.weight ▸ low.degreeHi
      have n3 : (three f).card≤21128 := by
        change B6407GateOrdinary.count f.k 3≤21128
        rw [←(B6407GateOrdinary.same_counts d cap).2.2.2]
        exact low.n3Cap
      have nF : (finiteOnes f true).card≤126769 := by
        unfold B6407GroupedAlphabet.twiceCharge at grouped
        omega
      rcases B6412ThirdMarked.Long.payment_or_affine_failure (marks:=true) hq f window den red
          cap hi n3 nF S P Az native gap with paid | unpaidMarked
      · exact paid
      · rcases result.2 zero pure nt ng unpaidMarked with paid | ⟨model,branch,x,hx,rows⟩
        · exact paid
        · exact (BetaKernel.infeasible model branch x hx rows).elim
    · have bn : d.D.gj 1≠0 := fun z => pure (Or.inl z)
      have zeroDerivative : rationalDerivative (nativeBetaCoefficient d.D)=0 :=
        Classical.not_not.mp (fun nz => pure (Or.inr nz))
      exact BetaKernel6410.PureRegular.pure_regular_payment_6410 hq f window gates derivativeGate S P Az native gap
        d low den red (stable z hz d) s zero bn zeroDerivative unpaid
  · rcases result.1 zero with paid | absurd
    · exact paid
    · exact absurd.elim

theorem protocol_of_corrected_after_jets (core : CorrectedCoverageAfterJetPricing) :
    B6407LabelAlphabet.RemainingLabels :=
  protocol_of_jet_stabilized (pricing_after_jet_payment core)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
