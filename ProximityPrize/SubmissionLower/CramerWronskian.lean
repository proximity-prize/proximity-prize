import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Polynomial Module
open scoped Classical
variable {F E : Type*} [Field F] [Field E]
private theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * (n : F) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
private theorem euler_degree (P : F[X]) :
    (X * P.derivative).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [euler_coeff, coeff_eq_zero_of_natDegree_lt h, zero_mul]
private theorem same_degree {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) :
    P.natDegree = Q.natDegree := by
  have eq : X * P.derivative * Q = P * (X * Q.derivative) := by
    rw [mul_assoc, wr, mul_left_comm]
  have h := congrArg (fun R : F[X] => R.coeff (P.natDegree + Q.natDegree)) eq
  rw [coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q), euler_coeff, euler_coeff,
    coeff_natDegree, coeff_natDegree] at h
  apply CharP.natCast_injOn_Iio F p pd qd
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  rw [h, mul_assoc, mul_comm (Q.natDegree : F)]
private theorem scalar_of_wedge {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) : ∃ c : F, c • P = Q := by
  by_cases hq : Q=0
  · exact ⟨0,by rw [zero_smul,hq]⟩
  have eq := same_degree hp hq pd qd wr
  let R := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  have rd : R.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans eq.ge)
      (natDegree_C_mul_le _ _))
  have zero : R = 0 := by
    by_contra hr
    have w : P.derivative * R = P * R.derivative := by
      simp only [R, derivative_sub, derivative_C_mul]
      linear_combination C P.leadingCoeff * wr
    have de := same_degree hp hr pd (lt_of_le_of_lt rd pd) w
    have vanish : R.coeff P.natDegree = 0 := by
      unfold R
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree, eq, coeff_natDegree,
        mul_comm, sub_self]
    rw [de, coeff_natDegree] at vanish
    exact leadingCoeff_ne_zero.mpr hr vanish
  have hh : P.leadingCoeff • Q = Q.leadingCoeff • P := by
    rw [smul_eq_C_mul,smul_eq_C_mul]
    exact sub_eq_zero.mp zero
  refine ⟨P.leadingCoeff⁻¹ * Q.leadingCoeff,?_⟩
  rw [mul_smul,←hh,inv_smul_smul₀ (leadingCoeff_ne_zero.mpr hp)]

private def wedge (p : F[X]) : F[X] →ₗ[F] F[X] where
  toFun q := p.derivative*q-p*q.derivative
  map_add' q r := by simp only [map_add,mul_add]; abel
  map_smul' c q := by simp only [RingHom.id_apply,map_smul,mul_smul_comm,smul_sub]

private lemma wedge_degree {p q : F[X]}
    (hp : p.natDegree ≤ 132300) (hq : q.natDegree ≤ 132300) :
    (wedge p q).natDegree < 2130706433 := by
  change (p.derivative*q-p*q.derivative).natDegree < _
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (natDegree_mul_le ..) (by have := natDegree_derivative_le p; omega)
  exact lt_of_le_of_lt (natDegree_mul_le ..) (by have := natDegree_derivative_le q; omega)

private lemma hasse_two (p : F[X]) :
    p.derivative.derivative = hasseDeriv 2 p + hasseDeriv 2 p := by
  have h := congrFun (factorial_smul_hasseDeriv (R:=F) 2) p
  simpa only [show Nat.factorial 2=2 by decide,LinearMap.smul_apply,two_smul,LinearMap.add_apply,
    Function.iterate_succ_apply,Function.iterate_zero_apply] using h.symm

variable [Algebra F E] {a b c : E}
private lemma wedge_ode (φ : F[X] →ₐ[F] E) {p q : F[X]}
    (hp : a*φ (hasseDeriv 2 p) + b*φ p.derivative + c*φ p = 0)
    (hq : a*φ (hasseDeriv 2 q) + b*φ q.derivative + c*φ q = 0) :
    a*φ ((wedge p q).derivative) + (2*b)*φ (wedge p q) = 0 := by
  change a*φ ((p.derivative*q-p*q.derivative).derivative) +
    (2*b)*φ (p.derivative*q-p*q.derivative) = 0
  rw [derivative_sub,derivative_mul,derivative_mul,hasse_two,hasse_two]
  simp only [map_add,map_mul,map_sub]
  linear_combination 2*φ q*hp - 2*φ p*hq

/-- Wedging with a nonzero solution leaves a first-order equation. -/
theorem ode_dim {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [CharP F 2130706433]
    (φ : F[X] →ₐ[F] E) (hi : Function.Injective φ) (ha : a≠0)
    (f : V →ₗ[F] F[X]) (hf : Function.Injective f)
    (hd : ∀ u,(f u).natDegree ≤ 132300)
    (hs : ∀ u,a*φ (hasseDeriv 2 (f u)) + b*φ ((f u).derivative) + c*φ (f u)=0) :
    finrank F V ≤ 2 := by
  by_cases hu : ∀ u,f u=0
  · have he : finrank F V ≤ 1 := finrank_le_one (0:V) fun v =>
      ⟨0,hf ((hu _).trans (hu v).symm)⟩
    omega
  push Not at hu
  obtain ⟨u,hu⟩ := hu
  let L := (wedge (f u)).comp f
  have hk : finrank F (LinearMap.ker L) ≤ 1 := by
    have hu' : u ∈ LinearMap.ker L := by
      change (f u).derivative*f u-f u*(f u).derivative=0
      rw [mul_comm,sub_self]
    apply finrank_le_one (R:=F) (⟨u,hu'⟩ : LinearMap.ker L)
    intro v
    have hw : (f u).derivative*f v.val-f u*(f v.val).derivative=0 := v.property
    obtain ⟨t,ht⟩ := scalar_of_wedge (p:=2130706433) hu ((hd u).trans_lt (by decide))
      ((hd v.val).trans_lt (by decide)) (sub_eq_zero.mp hw)
    exact ⟨t,Subtype.ext (hf ((map_smul f t u).trans ht))⟩
  have hr : finrank F (LinearMap.range L) ≤ 1 := by
    have key (w : LinearMap.range L) : w.val.natDegree < 2130706433 ∧
        a*φ w.val.derivative + (2*b)*φ w.val=0 := by
      obtain ⟨q,hq⟩ := w.property
      rw [← hq]
      exact ⟨wedge_degree (hd u) (hd q),wedge_ode φ (hs u) (hs q)⟩
    by_cases h : ∀ w : LinearMap.range L,w.val=0
    · exact finrank_le_one (0 : LinearMap.range L) fun v =>
        ⟨0,Subtype.ext ((h _).trans (h v).symm)⟩
    push Not at h
    obtain ⟨p,hp⟩ := h
    apply finrank_le_one (R:=F) p
    intro q
    obtain ⟨dp,ep⟩ := key p
    obtain ⟨dq,eq⟩ := key q
    have hw : p.val.derivative*q.val=p.val*q.val.derivative := by
      apply hi
      rw [map_mul,map_mul]
      apply mul_left_cancel₀ ha
      linear_combination φ q.val*ep - φ p.val*eq
    obtain ⟨t,ht⟩ := scalar_of_wedge hp dp dq hw
    exact ⟨t,Subtype.ext ht⟩
  have := L.finrank_range_add_finrank_ker
  omega
end Koala29.Cramer
end
