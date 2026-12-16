import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.GroupOfShallow45
import ProximityPrize.SubmissionBinaryLower.TailBridge47
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.FirstProjection6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioClosure6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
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
set_option maxRecDepth 12400

def PureSquarePricing : Prop :=
  ∀ {u₀ u₁ : I→ K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    ResidualWindow f → Geometry f → DerivativeGate f →
    (f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099) →
    ∀ (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<63401) →
      ∀ z∈S,∀ d : NativeAt f z (P z) (Az z),LowRepresentative d →
        ∀ s : KerD45Syzygy d.D, s.P0=0 → d.D.gj 1≠0 →
          rationalDerivative (nativeBetaCoefficient d.D)=0 →
          ∀ den : K[X][X], IsReduced ((f.F.coeff 1).coeff 4) den →
          (denominator (d.D.gj 2)).natDegree=den.natDegree →
          FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q)

open B6407NativePlace.Fourth47 B6407ExteriorHasse B6407HasseEliminant B6407P0Profile
open B6407Table4Common.KerD45Syzygy

private theorem fourth_ab_arith (wf n m z v : ℕ)
    (part : n + m + z + v = 2097152)
    (old : ¬7*wf+2097152+8 < 8*(z+2*v)+3*v+23*1048575) :
    2097163+11*v ≤ 7*(wf+1-5*1048575)+8*(n+m) := by omega

private theorem fourth_ab_low {D : KerD45Data} {s : KerD45Syzygy D} (ng : ¬ FourthGate47 s) :
    ¬7*D.W_F+2097152+8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY := by
  intro num
  exact ng (order46_profile s (native_hasse_budget_of_profile s num))

private theorem fourth_ab_bound47 {D : KerD45Data} {s : KerD45Syzygy D} (ng : ¬ FourthGate47 s) :
    2097163+11*D.n3 ≤ 7*cost D+8*(D.n0+D.n1) :=
  fourth_ab_arith _ _ _ _ _ D.n_sum_eq_N (fourth_ab_low ng)

private theorem fourth_ab_make47 {D : KerD45Data} {s : KerD45Syzygy D}
    (p0 : s.P0 ≠ 0) (mid : D.gj 1 ≠ 0) (ng : ¬ FourthGate47 s)
    (wronskians : D.gj 1≠0 → ∃ p qWr r : K[X],qWr≠0 ∧
       p^2=(D.gj 2*D.gj 0).derivative ∧ qWr^2=(D.gj 2*D.gj 1).derivative ∧
       r^2=(D.gj 1*D.gj 0).derivative)
    (obj : ¬ CrossObjective6430 D) (sm : (tags47 D).card ≤ 187256)
    (sh : 1000*cost D+1310*(2*D.n0+D.n1) ≤ 301115000+1195*D.n3) : AbProto48 s := by
  obtain ⟨κ,kd,mh⟩ := locator_operator_coefficient
  obtain ⟨p,Q,r,qn,p2,q2,r2⟩ := wronskians mid
  obtain ⟨twin⟩ := twin47 s p Q r κ p0 p2 q2 r2 mid qn (by omega) mh kd
    (fun h => ng ⟨κ,kd,mh,h⟩)
  exact ⟨twin,obj,fourth_ab_bound47 ng,sh,mid⟩

private theorem formOrAb47 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I}
    (window : ResidualWindow f) (gates : Geometry f)
    (d : NativeAt f z P Az) (low : LowRepresentative d) (s : KerD45Syzygy d.D)
    (wronskians : d.D.gj 1≠0 → ∃ p qWr r : K[X],qWr≠0 ∧
       p^2=(d.D.gj 2*d.D.gj 0).derivative ∧ qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
       r^2=(d.D.gj 1*d.D.gj 0).derivative)
    (obj : ¬ CrossObjective6430 d.D) :
    FourthGate47 s ∨ AbProto48 s := by
  rcases gates.fourth d low.orderCap s with gate|⟨p0,_,mid,ng⟩
  · exact Or.inl gate
  · right
    have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
    have hs := B6407GateOrdinary.same_counts d cap
    have sh : 1000*cost d.D+1310*(2*d.D.n0+d.D.n1) ≤ 301115000+1195*d.D.n3 := by
      rw [cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
      norm_num [wY]
      have sh := gates.short39
      clear * - sh
      omega
    exact fourth_ab_make47 p0 mid ng wronskians obj (tags_small d low.orderCap window.charge) sh

open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_untame47 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {z : K} (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099)
    (tight42 : 1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1) ≤ 302325000+1142*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<63401)
    (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree=den.natDegree)
    (untame : ¬Tame47 d.D) :
    FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q) := by
  have ev := window_charge6430 window
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have counts := same_counts d cap
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  have threeCount : (three f).card = count f.k 3 := rfl
  have wl := window.lower
  unfold Tame47 at untame
  rw [d.weight,counts.1,counts.2.1,counts.2.2.2,stable,←exceptional_eq_native d] at untame
  have row : 278776 * 1000000 ≤ 1000000*((f.WF:ℤ)-5242874)+2417031*(count f.k 0:ℤ)+1208394*(count f.k 1:ℤ)
      -1109437*(count f.k 3:ℤ)-74473*(den.natDegree:ℤ)+23848*(exceptionalCount f:ℤ) := by omega
  have pass := B6447Tail.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩ :=
    B6447Tail.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega

theorem native_cases6430 (pureCase : PureSquarePricing) : JetLabel47 := by
  intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 density z hz d low s
    wronskians den red stable clean middle
  have same := stable z hz d
  have pay := payment_of_cross6430 hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408)
    gates.tight42 native gap d low den red same clean
  by_cases obj : CrossObjective6430 d.D
  · exact Or.inl (pay obj)
  rcases formOrAb47 window gates d low s wronskians obj with ⟨κ,kd,mh,kill⟩|ab
  case inr =>
    rcases payment_of_tail47 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
        native gap d low den red same s ab with yes|thin
    · exact Or.inl yes
    exact Or.inr (Or.inr thin)
  obtain ⟨R,T,normal⟩ := native_fourth_normal_form_of_hasse_gate s κ kd mh kill
  by_cases middle0 : d.D.gj 1=0
  · left; exact payment_of_zero_middle6430 hq window gates derivativeGate plane native gap hz d low s middle0 middle
      R T normal den red same
  by_cases pn : s.P0=0
  · left
    obtain ⟨p,Q,r,qn,p2,q2,r2,branches⟩ :=
      low_representative_square_or_flat_beta d low gates (by omega) (gap z hz) window (fun h => gap49 h z hz) s pn middle0
    rcases branches with ⟨u,hu⟩|flatCase
    · exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
        (by rw [hu,rationalDerivative_square]) den red same
    · obtain ⟨data⟩ := flatCase
      exact payment_of_flat_beta6430 hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408) gates.middle38 native gap d low s pn data
        ⟨middle0,qn,p2,q2,r2⟩ den red same
  obtain ⟨high,width⟩ := native_representative_beta_gates d low gates
  obtain ⟨p,Q,r,qn,p2,q2,r2⟩ := wronskians middle0
  by_cases square : rationalDerivative (nativeBetaCoefficient d.D)=0
  · left
    obtain ⟨data⟩ := native_nonzero_square_data s pn high p Q r p2 q2 r2 square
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
    · exact payment_of_square_beta6430 hq window (Nat.le_of_lt_succ gates.plane6408) gates.middle38 native gap d low den red same beta
  by_cases tame : Tame47 d.D
  case neg => exact Or.inl (payment_of_untame47 hq window (Nat.le_of_lt_succ gates.plane6408)
    gates.tight42 native gap d low den red same tame)
  right; left
  refine ⟨?_,tame⟩
  let D := d.D
  have On : rationalOdd (nativeBetaCoefficient D)≠0 := by
    intro zero
    apply square
    change (rationalOdd (nativeBetaCoefficient D))^2=0
    rw [zero,zero_pow (by decide : (2:ℕ)≠0)]
  have loD : 5242874≤ D.W_F := by rw [show D.W_F = f.WF from d.weight]; exact window.lower
  have gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ) := by
    have bound := native_pure_square_derivative_gate d low derivativeGate
    have asI : ((3*(D.W_F-5242874)+4*(D.n0+D.n1):ℕ):ℤ)<1048576+(D.n3:ℤ) := by exact_mod_cast bound
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
  have short39 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 301115000+1195*(D.n3:ℤ) := by
    have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
    have hs := B6407GateOrdinary.same_counts d cap
    have b := gates.short39
    unfold D
    rw [d.weight,hs.1,hs.2.1,hs.2.2.2]
    omega
  have tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 302325000+1142*(D.n3:ℤ) := by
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
  · exfalso; apply obj
    exact flat_objective6430 s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI
      low.orderCap d.primitiveFibre
  obtain ⟨A,_,first⟩ := native_alpha_discriminant_split s p Q p2 q2 On flat qd R T normal
  rcases first with ⟨Cn,_⟩ | ⟨B,_,_⟩
  · exfalso; apply obj
    exact FirstDiscriminant6430.first_objective6430 A pn qn r p2 q2 r2 Tn normal gateI short39 Cn
      low.orderCap d.primitiveFibre width On
  · exact ⟨p,Q,r,R,T,A,B,⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩,On,gateI,short39,tight42,obj⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly


