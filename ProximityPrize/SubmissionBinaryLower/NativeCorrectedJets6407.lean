import ProximityPrize.SubmissionBinaryLower.NativeCorrectedRegions6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedFamily6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRows6407
import ProximityPrize.SubmissionBinaryLower.BetaRegularPurePayment6407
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
open BetaKernel.Table.NonzeroFields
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
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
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
          (s.P0 ≠ 0 → FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) ∨
            NonzeroSupportedRealization s) ∧
          (s.P0 = 0 → (d.D.gj 1=0 ∨ rationalDerivative (nativeBetaCoefficient d.D)≠0) →
            6*d.D.n0+3*(d.D.n1-(nativeFiniteOneSites d.D).card)≤20999 →
            (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤59999 →
            marginAt f den.natDegree (seedDegree den)≤0 → ¬AffinePassFor f den.natDegree →
            FamilyPayment u₀ u₁ q S P Az (available f-500000000*q-escapeReserve q-denominatorReserve q) ∨
            CorrectedBetaRealization)

private theorem grouped_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (small : B6407GroupedAlphabet.twiceCharge f≤59999) :
    (nativeFiniteOneSites d.D).card+2*(B6407H16Total.nativeExceptional d.D)+6*d.D.n3≤59999 := by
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
  simp only [Bool.true_eq,ite_true] at small
  omega

attribute [local irreducible] NativeSurplus marginAt

theorem pricing_after_jet_payment (core : CorrectedCoverageAfterJetPricing) : JetStabilizedPricing := by
  intro u₀ u₁ q hq f window gates derivativeGate S P Az native bad gap density z hz d low s R T normal wronskians den red stable clean middle
  rcases B6407H16Total.either_payment_or_failed_with_reserve hq f window S P Az native z d low with paid|fail
  · exact paid
  have unpaid := B6407H16Total.failed_at_native d low fail
  rcases B6407GroupedAlphabet.payment_or_small hq f window.height S P Az native with paid|grouped
  · exact paid
  have result := core hq f window gates derivativeGate S P Az native bad gap density z hz d low s
    R T normal wronskians den red stable clean middle unpaid
  have cap (i : I) : f.k i≤3 := d.orders ▸ low.orderCap i
  by_cases zero : s.P0=0
  · rcases payment_or_ceiling f hq window S P Az native d clean s zero R T normal with paid|ceiling
    · exact paid
    have ng := grouped_native d low grouped
    have nt := native_ceiling d low ceiling
    by_cases pure : d.D.gj 1=0 ∨ rationalDerivative (nativeBetaCoefficient d.D)≠0
    · by_cases positive : NativeSurplus f den
      · have hi : f.WF≤5538540 := d.weight ▸ low.degreeHi
        have n3 : (three f).card≤9999 := by
          change B6407GateOrdinary.count f.k 3≤9999
          rw [←(B6407GateOrdinary.same_counts d cap).2.2.2]
          exact low.n3Cap
        have nF : (finiteOnes f).card≤59999 := by
          unfold B6407GroupedAlphabet.twiceCharge at grouped
          omega
        exact payment_of_native_surplus hq f window den red cap hi n3 nF S P Az native gap positive
      have m := margin_failure positive
      have unpaidMarked : ¬AffinePassFor f den.natDegree := fun pass =>
        positive (surplus_of_affine hq f window d cap den red pass)
      rcases result.2 zero pure nt ng m unpaidMarked with paid | ⟨model,branch,x,hx,rows⟩
      · exact paid
      · exact (BetaKernel.infeasible model branch x hx rows).elim
    · have bn : d.D.gj 1≠0 := fun z => pure (Or.inl z)
      have zeroDerivative : rationalDerivative (nativeBetaCoefficient d.D)=0 :=
        Classical.not_not.mp (fun nz => pure (Or.inr nz))
      exact pure_regular_payment hq f window gates derivativeGate S P Az native gap
        d low den red (stable z hz d) s zero bn zeroDerivative unpaid
  · rcases result.1 zero with paid | ⟨G,x,i,rows⟩
    · exact paid
    have counts := B6407GateOrdinary.same_counts d cap
    have affineLoad : d.D.W_F+1-5*wY+2*(d.D.n0+d.D.n1)<433774 := by
      rw [d.weight,counts.1,counts.2.1]
      have hplane := gates.plane
      norm_num [wY]
      omega
    exact (SupportSingle.excludeSupported s G x i (BetaKernel.Table.nativeWindow low) zero affineLoad rows).elim

theorem protocol_of_corrected_after_jets (core : CorrectedCoverageAfterJetPricing) :
    ProtocolClaim 6407 78694863 268435456 :=
  protocol_of_jet_stabilized (pricing_after_jet_payment core)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
