import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.FirstProjection6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioClosure6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
set_option Elab.async false

/- Case split adapted from the native positive-band and beta assemblies.
   The payer is selected separately for each determinant and discriminant branch. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407ExteriorNative B6407GradedShear B6407ScaledShearPullback
open B6407SmallGateOrdinary B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700

def PureSquarePricing : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → Geometry f → DerivativeGate f →
    (f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 468999) →
    ∀ (S : Finset K) (P : K→K[X]) (Az : K→Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<61001) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        ∀ s : KerD45Syzygy d.D, s.P0=0 → d.D.gj 1≠0 →
          rationalDerivative (nativeBetaCoefficient d.D)=0 →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (denominator (d.D.gj 2)).natDegree=den.natDegree →
          FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q)

theorem native_cases6430 (pureCase : PureSquarePricing) : JetStabilizedPricing := by
  intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 density z hz d low s
    R T normal wronskians den red stable clean middle
  have same := stable z hz d
  by_cases middle0 : d.D.gj 1=0
  · exact payment_of_zero_middle6430 hq window gates derivativeGate plane native gap hz d low s middle0 middle
      R T normal den red same
  by_cases pn : s.P0=0
  · obtain ⟨p,Q,r,qn,p2,q2,r2,branches⟩ :=
      low_representative_square_or_flat_beta d low gates (by omega) (gap z hz) window (fun h => gap49 h z hz) s pn middle0
    rcases branches with ⟨u,hu⟩|flatCase
    · exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
        (by rw [hu,rationalDerivative_square]) den red same
    · obtain ⟨data⟩ := flatCase
      exact payment_of_flat_beta6430 hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408) gates.middle38 native gap d low s pn data
        ⟨middle0,qn,p2,q2,r2⟩ den red same
  obtain ⟨high,width⟩ := native_representative_beta_gates d low gates
  obtain ⟨p,Q,r,qn,p2,q2,r2⟩ := wronskians middle0
  have pay := payment_of_cross6430 hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408) gates.middle38 native gap d low den red same clean
  by_cases square : rationalDerivative (nativeBetaCoefficient d.D)=0
  · obtain ⟨data⟩ := native_nonzero_square_data s pn high p Q r p2 q2 r2 square
    rcases Square6430.nonzero_square_objective data pn middle0 qn p2 q2 r2
        low.orderCap (by
          have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
          rw [f.fw] at w
          change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
          rw [same, d.weight]
          omega) d.primitiveFibre (by
          have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
          have hs := B6407GateOrdinary.same_counts d cap
          rw [d.weight, hs.1, hs.2.1]
          norm_num [wY]
          omega) with x|beta
    · exact pay x
    · exact payment_of_square_beta6430 hq window (Nat.le_of_lt_succ gates.plane6408) native gap d low den red same beta
  apply pay
  let D := d.D
  have On : rationalOdd (nativeBetaCoefficient D)≠0 := by
    intro zero
    apply square
    change (rationalOdd (nativeBetaCoefficient D))^2=0
    rw [zero,zero_pow (by decide : (2:ℕ)≠0)]
  have loD : 5242874≤D.W_F := by rw [show D.W_F = f.WF from d.weight]; exact window.lower
  have gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ) := by
    have bound := native_pure_square_derivative_gate d low derivativeGate
    have asI : ((3*(D.W_F-5242874)+4*(D.n0+D.n1):ℕ):ℤ)<1048576+(D.n3:ℤ) := by exact_mod_cast bound
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
  have short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 299175000+1195*(D.n3:ℤ) := by
    have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
    have hs := B6407GateOrdinary.same_counts d cap
    have b := gates.short39
    unfold D
    rw [d.weight,hs.1,hs.2.1,hs.2.2.2]
    omega
  have tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 300175000+1142*(D.n3:ℤ) := by
    have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
    have hs := B6407GateOrdinary.same_counts d cap
    have b := gates.tight42
    unfold D
    rw [d.weight,hs.1,hs.2.1,hs.2.2.2]
    omega
  have Tn : T≠0 := by
    intro zero
    have eq := normal
    rw [zero,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero] at eq
    exact native_nonsquare_Tzero_excluded s middle0 p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
  have flat : nativeDifferentiatedProduct D Q=0 := by
    by_contra ne
    exact native_differentiated_branch_excluded s pn middle0 p Q r qn p2 q2 r2 R T normal
      low.orderCap width gateI ne
  by_cases qd : Q.derivative=0
  · exact flat_objective6430 s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI
      low.orderCap d.primitiveFibre
  obtain ⟨A,_,first⟩ := native_alpha_discriminant_split s p Q p2 q2 On flat qd R T normal
  rcases first with ⟨Cn,_⟩ | ⟨B,_,_⟩
  · exact FirstDiscriminant6430.first_objective6430 A pn qn r p2 q2 r2 Tn normal gateI short39 Cn
      low.orderCap d.primitiveFibre width On
  · exact second_objective_6430 A B r
      ⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩ On gateI short39 tight42

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
