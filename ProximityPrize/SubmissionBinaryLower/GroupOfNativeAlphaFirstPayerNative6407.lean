import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayers6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407

-- Source unit NativeAlphaPlaces6407.lean
section UnitOfNativeAlphaPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => algebraMap K L
local notation "ext" => extend jK
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun e => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

private theorem mn : Ndom≠0 := fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega


theorem native_alpha_source_order_lower (D : KerD45Data) (bn : D.gj 1≠0) (x : L) :
    -squarePolarAllowance D x≤ ord x (ext (nativeBetaCoefficient D)) := by
  have an : ext (planeMap (D.gj 2))≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bn' : ext (planeMap (D.gj 1))≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have M : ext (planeMap Ndom)≠0 := (_root_.map_ne_zero ext).mpr (nz _ mn)
  have apos : 0≤ ord x (ext (planeMap (D.gj 2))) := by rw [extended_polynomial_order]; positivity
  have bpos : 0≤ ord x (ext (planeMap (D.gj 1))) := by rw [extended_polynomial_order]; positivity
  have nonneg : 0≤ squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
  unfold nativeBetaCoefficient
  rw [map_div₀,map_mul,map_mul,ord_div x (mul_ne_zero an bn') M,ord_mul x an bn']
  by_cases loc : ∃ i : I,x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have mo := square_polar_order_locator x ⟨i,ix⟩
    by_cases high : 2≤ D.k i
    · have hpos : 1≤ ord x (ext (planeMap (D.gj 1))) := by
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
        exact_mod_cast (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i high)
      omega
    · have al : squarePolarAllowance D x=1 := by
        unfold squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      omega
  · rw [square_polar_order_locator_exterior x loc]
    omega

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem factor_orders (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) (x : L) :
    -squarePolarAllowance D x≤ ord x (ext A.layer.next) ∧
    0≤ ord x (ext (A.layer.next*planeMap A.Y)) := by
  have sep : A.Y.Separable := alphaY_separable A.layer.coprime
  have yb : ord x (ext (planeMap A.Y))≤1 := by
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  have yz : 0≤ ord x (ext (planeMap A.Y)) := by rw [extended_polynomial_order]; positivity
  have yne : ext (planeMap A.Y)≠0 := (_root_.map_ne_zero ext).mpr (nz _ sep.ne_zero)
  have fne : ext A.layer.next≠0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have fac : ext (nativeBetaCoefficient D)=(ext A.layer.next)^2*ext (planeMap A.Y) := by
    have fEq : nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y := A.layer.factor
    calc
      _=ext (A.layer.next^2*planeMap A.Y) := congrArg ext fEq
      _ = _ := by rw [map_mul,map_pow]
  have h := native_alpha_source_order_lower D bn x
  rw [fac,ord_mul x (pow_ne_zero 2 fne) yne,ord_pow x fne] at h
  have allow : squarePolarAllowance D x=0 ∨ squarePolarAllowance D x=1 := by
    unfold squarePolarAllowance
    split <;> simp
  refine ⟨by omega,?_⟩
  rw [map_mul,ord_mul x fne yne]
  omega

theorem cross_order_nonnegative (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0)
    (x : L) (pn : A.P≠0) : 0≤ ord x (ext A.P) := by
  let f := ext (A.layer.next*planeMap A.Y)
  have n : ext A.P≠0 := (_root_.map_ne_zero ext).mpr pn
  have fD : rationalDerivative f=(ext A.P)^2 := by
    unfold f
    rw [rationalDerivative_extend]
    change ext (A.P^2)=(ext A.P)^2
    exact map_pow ext _ _
  have fDn : rationalDerivative f≠0 := fD ▸ pow_ne_zero 2 n
  have fn : f≠0 := fun z => fDn (by
    rw [z]
    have h := rationalDerivative_square (0:FractionRing L[X])
    simpa using h)
  have low := rational_derivative_lower_order x fn fDn
  rw [fD,ord_pow x n] at low
  have flo := (A.factor_orders bn x).2
  change 0≤ ord x f at flo
  omega


theorem odd_source_order_lower (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) (x : L) :
    -squarePolarAllowance D x≤ ord x (ext (rationalOdd A.layer.next)) := by
  let u := ext (rationalOdd A.layer.next)
  let f := ext A.layer.next
  have un : u≠0 := (_root_.map_ne_zero ext).mpr A.nextOdd_ne
  have fn : f≠0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have fd : rationalDerivative f=u^2 := by
    change rationalDerivative (ext A.layer.next)=_
    rw [rationalDerivative_extend]
    exact map_pow ext _ _
  have dn : rationalDerivative f≠0 := fd ▸ pow_ne_zero 2 un
  have low := rational_derivative_lower_order x fn dn
  rw [fd,ord_pow x un] at low
  have fpos := (A.factor_orders bn x).1
  change -squarePolarAllowance D x≤ ord x f at fpos
  change -squarePolarAllowance D x≤ ord x u
  have n : 0≤ squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
  omega

theorem G_degree (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0)
    (qn : q≠0) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000) :
    A.G.natDegree=524288+A.layer.den.natDegree := by
  have on : rationalOdd (nativeBetaCoefficient D)≠0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne))
  have gne : A.G≠0 := fun gz => nz q qn (by
    have eq : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
    rw [eq,gz,map_zero,zero_pow (by decide),mul_zero])
  have d := native_nonsquare_q_degree bn q qn q2 width on
  have eg := congrArg spatialDegree A.layer.wronskian
  have eo := congrArg spatialDegree A.layer.odd_eq
  change spatialDegree (planeMap q)=spatialDegree (A.layer.next*(planeMap A.G)^2) at eg
  change spatialDegree (rationalOdd (nativeBetaCoefficient D))=
    spatialDegree (A.layer.next*(planeMap A.layer.den)^2) at eo
  rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero 2 (nz _ gne)),
    spatialDegree_pow (nz _ gne),spatialDegree_algebraMap,spatialDegree_algebraMap] at eg
  rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero 2 (nz _ A.layer.den_ne)),
    spatialDegree_pow (nz _ A.layer.den_ne),spatialDegree_algebraMap] at eo
  omega



private theorem degree_ge_minus_low (D : KerD45Data) (v : E) (vn : v≠0)
    (h : ∀ x : L,-squarePolarAllowance D x≤ ord x (ext v)) :
    -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree v := by
  let V := ext v
  let sites := (ratModel V).denom.roots.toFinset
  have hsum := sum_neg_ord_eq_denom_degree V sites Finset.Subset.rfl
  have point : ∀ x∈sites, ((-ord x V).toNat:ℤ)≤ squarePolarAllowance D x := by
    intro x _
    have hx := h x
    change -squarePolarAllowance D x≤ ord x V at hx
    have low : 0≤ squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
    omega
  have m := Finset.sum_le_sum point
  rw [←Nat.cast_sum,hsum] at m
  have d := m.trans (sum_allowance_le D sites)
  rw [←spatialDegree_extend jK v vn]
  change -((D.n0+D.n1:ℕ):ℤ)≤((ratModel V).num.natDegree:ℤ)-(ratModel V).denom.natDegree
  omega


theorem odd_source_degree_lower (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) :
    -((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (rationalOdd A.layer.next) :=
  degree_ge_minus_low D _ A.nextOdd_ne (A.odd_source_order_lower bn)

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaPlaces6407

-- Source unit NativeAlphaFirstPayerNative6407.lean
section UnitOfNativeAlphaFirstPayerNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800

section Extension

variable {F L : Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
variable [PerfectRing F 2] [PerfectRing L 2]

theorem rationalOdd_extend (j : F→+*L) (v : FractionRing F[X]) :
    rationalOdd (extend j v)=extend j (rationalOdd v) := by
  have h : (rationalOdd (extend j v))^2=(extend j (rationalOdd v))^2 := by
    change rationalDerivative (extend j v)=(extend j (rationalOdd v))^2
    rw [rationalDerivative_extend,←map_pow]
    rfl
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (CharTwo.neg_eq _))

theorem rationalEven_extend (j : F→+*L) (v : FractionRing F[X]) :
    rationalEven (extend j v)=extend j (rationalEven v) := by
  have h := congrArg (extend j) (rational_even_add_odd v)
  simp only [map_add,map_mul,map_pow] at h
  change extend j v=(extend j (rationalEven v))^2+
    extend j ((algebraMap F[X] (FractionRing F[X])) Polynomial.X)*
      (extend j (rationalOdd v))^2 at h
  rw [extend_algebraMap,Polynomial.map_X] at h
  exact (rational_parts_of_form h).1

end Extension

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "ι" => (algebraMap L[X] G)
local notation (priority := high) "X" => Polynomial.X

private theorem extend_polynomials_coprime_order (x : L) {a b : K[X]} (cop : IsCoprime a b) :
    (ext (planeMap b)≠0 ∧ ord x (ext (planeMap b))=0) ∨
    (ext (planeMap a)≠0 ∧ ord x (ext (planeMap a))=0) := by
  have unit_at (p : K[X]) (h : (p.map jK).eval x≠0) :
      ext (planeMap p)≠0 ∧ ord x (ext (planeMap p))=0 := by
    have n : p≠0 := fun e => h (by rw [e,Polynomial.map_zero,eval_zero])
    have q : planeMap p≠0 := fun e => n ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
    exact ⟨(_root_.map_ne_zero ext).mpr q,by rw [extended_polynomial_order,rootMultiplicity_eq_zero h,Nat.cast_zero]⟩
  by_cases h : (b.map jK).eval x≠0
  · exact Or.inl (unit_at b h)
  right
  apply unit_at a
  intro z
  obtain ⟨u,v,e⟩ := cop
  have hh := congrArg (fun p : K[X] => (p.map jK).eval x) e
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
    eval_one,z,not_not.mp h,mul_zero,add_zero] at hh
  exact zero_ne_one hh

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem discriminant_payer_orders (A : NativeAlphaData s p q R T) (Cn : A.discriminant≠0) (x : L) :
    ext A.P≠0 ∧ ext A.Q≠0 ∧
    let d := ord x (ext A.layer.next)/2
    d≤ ord x (ext A.P) ∧ d≤ ord x (ext A.Q) ∧
    d+(ord x (ext A.P)-d)/2≤ ord x (ext A.discriminant) ∧
    d+(ord x (ext A.Q)-d)/2≤ ord x (ext A.discriminant) := by
  let V := rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*rationalOdd A.layer.next
  let f := ext A.layer.next
  let v := ext V
  let g := ext (planeMap (C A.gamma))
  let y := ext (planeMap A.layer.num)
  let d := ext (planeMap A.layer.den)
  let nu := ext (planeMap A.nu)
  let eta := ext (planeMap (C A.eta))
  have gn : g≠0 := (_root_.map_ne_zero ext).mpr
    (fun z => (C_ne_zero.mpr A.gamma_ne) ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))
  have go : ord x g=0 := extended_constant_order x _
  have pol (p : K[X]) : 0≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have xx : ext (planeMap (X:K[X]))=ι (X:L[X]) := by
    change ext (algebraMap K[X] E (X:K[X]))=_
    rw [extend_algebraMap,Polynomial.map_X]
  have vrepr : v=rationalEven f+eta*ι (X:L[X])*rationalOdd f := by
    unfold v V eta f
    rw [map_add,map_mul,map_mul,xx,rationalEven_extend,rationalOdd_extend]
  have Peq : ext A.P=rationalOdd f*y^2+v*d^2 := by
    have h : A.P=rationalOdd A.layer.next*(planeMap A.layer.num)^2+V*(planeMap A.layer.den)^2 :=
      odd_mul_alphaY _ _ _ _
    rw [h,map_add,map_mul,map_mul,map_pow,map_pow]
    change ext (rationalOdd A.layer.next)*y^2+v*d^2=_
    rw [←rationalOdd_extend]
  have Qeq : ext A.Q=g^2*v+nu^2*rationalOdd f := by
    have h : A.Q=(planeMap (C A.gamma))^2*V+(planeMap A.nu)^2*rationalOdd A.layer.next :=
      alpha_locator_odd A.loc A.layer.next
    rw [h,map_add,map_mul,map_mul,map_pow,map_pow]
    change g^2*v+nu^2*ext (rationalOdd A.layer.next)=_
    rw [←rationalOdd_extend]
  have Ceq : ext A.discriminant=rationalOdd (v*rationalOdd f) := by
    change ext (rationalOdd (V*rationalOdd A.layer.next))=_
    rw [←rationalOdd_extend,map_mul,←rationalOdd_extend]
  exact alpha_payer_local_orders (f:=f) (V:=v) (yn:=y) (yd:=d) (nu:=nu) (gamma:=g) (eta:=eta)
    x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) ((_root_.map_ne_zero ext).mpr Cn) gn go
    (pol _) (pol _) (pol _) (pol _) (extend_polynomials_coprime_order x A.layer.coprime)
    vrepr Peq Qeq Ceq

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaFirstPayerNative6407
