import ProximityPrize.SubmissionBinaryLower.NativeAlphaAssembly6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407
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
    -squarePolarAllowance D x≤ord x (ext (nativeBetaCoefficient D)) := by
  have an : ext (planeMap (D.gj 2))≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bn' : ext (planeMap (D.gj 1))≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have M : ext (planeMap Ndom)≠0 := (_root_.map_ne_zero ext).mpr (nz _ mn)
  have apos : 0≤ord x (ext (planeMap (D.gj 2))) := by rw [extended_polynomial_order]; positivity
  have bpos : 0≤ord x (ext (planeMap (D.gj 1))) := by rw [extended_polynomial_order]; positivity
  have nonneg : 0≤squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
  unfold nativeBetaCoefficient
  rw [map_div₀,map_mul,map_mul,ord_div x (mul_ne_zero an bn') M,ord_mul x an bn']
  by_cases loc : ∃ i : I,x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have mo := square_polar_order_locator x ⟨i,ix⟩
    by_cases high : 2≤D.k i
    · have hpos : 1≤ord x (ext (planeMap (D.gj 1))) := by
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
    -squarePolarAllowance D x≤ord x (ext A.layer.next) ∧
    0≤ord x (ext (A.layer.next*planeMap A.Y)) := by
  have sep : A.Y.Separable := alphaY_separable A.layer.coprime
  have yb : ord x (ext (planeMap A.Y))≤1 := by
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  have yz : 0≤ord x (ext (planeMap A.Y)) := by rw [extended_polynomial_order]; positivity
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
    (x : L) (pn : A.P≠0) : 0≤ord x (ext A.P) := by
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
  change 0≤ord x f at flo
  omega


theorem odd_source_order_lower (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) (x : L) :
    -squarePolarAllowance D x≤ord x (ext (rationalOdd A.layer.next)) := by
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
  change -squarePolarAllowance D x≤ord x f at fpos
  change -squarePolarAllowance D x≤ord x u
  have n : 0≤squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
  omega

theorem G_degree (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0)
    (qn : q≠0) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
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
    (h : ∀ x : L,-squarePolarAllowance D x≤ord x (ext v)) :
    -((D.n0+D.n1:ℕ):ℤ)≤spatialDegree v := by
  let V := ext v
  let sites := (ratModel V).denom.roots.toFinset
  have hsum := sum_neg_ord_eq_denom_degree V sites Finset.Subset.rfl
  have point : ∀ x∈sites, ((-ord x V).toNat:ℤ)≤squarePolarAllowance D x := by
    intro x _
    have hx := h x
    change -squarePolarAllowance D x≤ord x V at hx
    have low : 0≤squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
    omega
  have m := Finset.sum_le_sum point
  rw [←Nat.cast_sum,hsum] at m
  have d := m.trans (sum_allowance_le D sites)
  rw [←spatialDegree_extend jK v vn]
  change -((D.n0+D.n1:ℕ):ℤ)≤((ratModel V).num.natDegree:ℤ)-(ratModel V).denom.natDegree
  omega


theorem odd_source_degree_lower (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) :
    -((D.n0+D.n1:ℕ):ℤ)≤spatialDegree (rationalOdd A.layer.next) :=
  degree_ge_minus_low D _ A.nextOdd_ne (A.odd_source_order_lower bn)

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
