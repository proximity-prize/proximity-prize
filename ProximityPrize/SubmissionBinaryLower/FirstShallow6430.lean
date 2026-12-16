import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.FlatProjection6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
section NativeGlobal311

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom ≠ 0 := nz _ (fun z => by
  have h := locator_degree
  rw [z, natDegree_zero] at h
  omega)

/-- The sole zero-loss exceptions in the stronger discriminant estimate are
excluded by the main polar equation and the shifted companion, respectively. -/
theorem first_shallow {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let o := ord x (ext A.layer.next)
    let a := ord x (ext (planeMap (D.gj 2)))
    let k := ord x (ext (nativeDeterminantValue p q r)) - 4*alphaThreeCredit D x
    let loss := -ord x (ext (nativeShiftedQuotient s q r))
    (o= -1 → a=0 → k= -2 → loss=2 → False) ∧
      (squarePolarAllowance D x=0 → o=1 → a≤1 → k=0 → loss=0 → False) := by
  let a := ext (planeMap (D.gj 2))
  let f := ext A.layer.next
  let k := ext (nativeDeterminantValue p q r)
  let u := ext (nativeShiftedQuotient s q r)
  let Q := ext (planeMap q)
  let l := ext (planeMap (C (Ndom.coeff 1)))
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let t := ext T
  let w := ext R
  let c := alphaThreeCredit D x
  have cnn : 0 ≤ c := by unfold c alphaThreeCredit; split <;> decide
  have an : a ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have fn : f ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have ln : l ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have kn : k ≠ 0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have un : u ≠ 0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have qN : Q ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have wn : w ≠ 0 := (_root_.map_ne_zero ext).mpr Rn
  have tn : t ≠ 0 := (_root_.map_ne_zero ext).mpr Tn
  have hq : Q = f * ext (planeMap A.G)^2 := by
    have h : planeMap q = A.layer.next * (planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q,f,map_mul,map_pow] using congrArg ext h
  have gn : ext (planeMap A.G) ≠ 0 := fun z => qN (by rw [hq,z,zero_pow (by decide),mul_zero])
  have θ := congrArg (ord x) hq
  rw [ord_mul x fn (pow_ne_zero _ gn),ord_pow x gn] at θ
  have q0 : 0 ≤ ord x Q := by unfold Q; rw [extended_polynomial_order]; positivity
  have qpos (h : ord x f= -1 ∨ ord x f=1) : 1≤ ord x Q := by clear * - h θ q0; omega
  have pol : k+Q*u=l*a^2*w^4 := by
    have eq := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have rel : Q*u=k+l*a^2*w^4 := by
      simpa only [Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext eq
    rw [rel,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have lc : ord x l=0 := extended_constant_order x _
  have ordPol : ord x (k+Q*u)=2*ord x a+4*ord x w := by
    rw [pol,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ wn),
      ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x wn,lc]
    simp
  have qord := ord_mul x qN un
  constructor
  · change ord x f= -1 → ord x a=0 → ord x k-4*c= -2 → -ord x u=2 → False
    intro fo a0 k2 lu
    have ht := qpos (Or.inl fo)
    have zc : c=0 := by
      have low := (A.factor_orders bn x).1
      change -squarePolarAllowance D x≤ ord x f at low
      by_contra cn
      have h3 : x∈alphaThreeSites D := by
        by_contra z
        exact cn (if_neg z)
      obtain ⟨i,hi,ix⟩ := Finset.mem_map.mp h3
      have ki := (Finset.mem_filter.mp hi).2
      have zz : squarePolarAllowance D x=0 := by
        apply if_neg
        intro h
        obtain ⟨j,hj,jx⟩ := Finset.mem_map.mp h
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (ix.trans jx.symm))
        have kj := (Finset.mem_filter.mp hj).2
        rw [ij] at ki
        clear * - ki kj; omega
      clear * - low zz fo; omega
    clear * - zc qord ht k2 lu kn qN un a0 ordPol
    have oo := (ord_add_of_lt x kn (mul_ne_zero qN un) (by omega)).2
    omega
  · change squarePolarAllowance D x=0 → ord x f=1 → ord x a≤1 →
      ord x k-4*c=0 → -ord x u=0 → False
    intro ii fo aa kk lu
    have ht := qpos (Or.inr fo)
    have nk : k+Q*u≠0 := by rw [pol]; exact mul_ne_zero (mul_ne_zero ln (pow_ne_zero 2 an)) (pow_ne_zero 4 wn)
    have oo := general_ord_add_lower x nk
      (Or.inr (show 0≤ ord x k by clear * - kk cnn; omega)) (Or.inr (show 0≤ ord x (Q*u) by clear * - qord lu ht; omega))
    have rw0 : 0≤ ord x w := by clear * - oo ordPol aa; omega
    have tt : max 0 (-ord x t)+4*c≤ ord x k+3*squarePolarAllowance D x :=
      native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    have t0 : 0≤ ord x t := by clear * - tt ii kk; omega
    have cmp : u=O*w^2+Q*t^2 := by
      have eq : nativeShiftedQuotient s q r =
          rationalOdd (nativeBetaCoefficient D)*R^2+planeMap q*T^2 := by
        unfold nativeShiftedQuotient
        rw [add_comm (planeMap r),(native_general_companion s p q r p2 q2 r2 R T norm).1,
          mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
      simpa only [u,O,w,Q,t,map_add,map_mul,map_pow] using congrArg ext eq
    have odd : O=f*ext (planeMap A.layer.den)^2 := by
      simpa only [O,f,map_mul,map_pow] using congrArg ext A.layer.odd_eq
    have dn := (_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
    have onz : O≠0 := odd.symm ▸ mul_ne_zero fn (pow_ne_zero _ dn)
    have oo1 : 1≤ ord x (O*w^2) := by
      have d0 : 0 ≤ ord x (ext (planeMap A.layer.den)) := by rw [extended_polynomial_order]; positivity
      rw [ord_mul x onz (pow_ne_zero _ wn),ord_pow x wn,odd,ord_mul x fn (pow_ne_zero _ dn),ord_pow x dn]
      clear * - rw0 fo d0; omega
    have oo2 : 1≤ ord x (Q*t^2) := by rw [ord_mul x qN (pow_ne_zero _ tn),ord_pow x tn]; clear * - ht t0; omega
    have final := general_ord_add_lower x (cmp ▸ un) (Or.inr oo1) (Or.inr oo2)
    rw [←cmp] at final
    clear * - lu final; omega

theorem first_order_one46 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let o := ord x (ext A.layer.next)
    let a := ord x (ext (planeMap (D.gj 2)))
    let k := ord x (ext (nativeDeterminantValue p q r)) - 4*alphaThreeCredit D x
    let loss := -ord x (ext (nativeShiftedQuotient s q r))
    orderOneCredit D x=1 → o=1 → k= -2 → loss=2 → 2≤ a := by
  let a := ext (planeMap (D.gj 2))
  let f := ext A.layer.next
  let k := ext (nativeDeterminantValue p q r)
  let u := ext (nativeShiftedQuotient s q r)
  let Q := ext (planeMap q)
  let l := ext (planeMap (C (Ndom.coeff 1)))
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let t := ext T
  let w := ext R
  let c := alphaThreeCredit D x
  have cnn : 0 ≤ c := by unfold c alphaThreeCredit; split <;> decide
  have an : a ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have fn : f ≠ 0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have ln : l ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have kn : k ≠ 0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have un : u ≠ 0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  have qN : Q ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have wn : w ≠ 0 := (_root_.map_ne_zero ext).mpr Rn
  have tn : t ≠ 0 := (_root_.map_ne_zero ext).mpr Tn
  have hq : Q = f * ext (planeMap A.G)^2 := by
    have h : planeMap q = A.layer.next * (planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q,f,map_mul,map_pow] using congrArg ext h
  have gn : ext (planeMap A.G) ≠ 0 := fun z => qN (by rw [hq,z,zero_pow (by decide),mul_zero])
  have θ := congrArg (ord x) hq
  rw [ord_mul x fn (pow_ne_zero _ gn),ord_pow x gn] at θ
  have q0 : 0 ≤ ord x Q := by unfold Q; rw [extended_polynomial_order]; positivity
  have qpos (h : ord x f= -1 ∨ ord x f=1) : 1≤ ord x Q := by clear * - h θ q0; omega
  have pol : k+Q*u=l*a^2*w^4 := by
    have eq := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
    have rel : Q*u=k+l*a^2*w^4 := by
      simpa only [Q,u,k,l,a,w,map_add,map_mul,map_pow] using congrArg ext eq
    rw [rel,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have lc : ord x l=0 := extended_constant_order x _
  have ordPol : ord x (k+Q*u)=2*ord x a+4*ord x w := by
    rw [pol,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ wn),
      ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x wn,lc]
    simp
  have qord := ord_mul x qN un
  change orderOneCredit D x=1 → ord x f=1 → ord x k-4*c= -2 → -ord x u=2 → 2≤ ord x a
  intro b fo k2 lu
  have ht := qpos (Or.inr fo)
  have zc : c=0 := by
    have mem : x ∈ orderOneSites D := by
      by_contra h
      rw [orderOneCredit,if_neg h] at b; omega
    obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp mem
    have ix : x=jK (BinaryIRSProfile.domain j) := hx.symm
    have one : D.k j=1 := (Finset.mem_filter.mp hj).2
    exact (alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
  have an0 : 0≤ ord x a := by unfold a;rw [extended_polynomial_order]; positivity
  have oo := (ord_add_of_lt x kn (mul_ne_zero qN un) (by clear * - zc qord ht k2 lu;omega)).2
  by_contra! low
  have eq : ord x a=1 := by clear * - k2 zc low oo ordPol an0;omega
  have wr : 0 ≤ ord x w := one_regular39 A qn r p2 q2 r2 Rn x b eq k2
  clear * - k2 eq zc oo ordPol wr
  omega

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
