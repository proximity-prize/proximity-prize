import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
import Mathlib.FieldTheory.Perfect
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X : F[X]))

theorem polynomial_square_parity (P : F[X]) : ∃ A B : F[X], P=A^2+X*B^2 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a,b,h⟩ := hp
    obtain ⟨c,d,g⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [h,g,add_pow_char _ _ 2,add_pow_char _ _ 2]
    ring
  | monomial n c =>
    let α := (frobeniusEquiv F 2).symm c
    have e : α^2=c := frobeniusEquiv_symm_pow_p _ _ c
    by_cases h : n%2=0
    · refine ⟨monomial (n/2) α,0,?_⟩
      rw [zero_pow (by decide : 2≠0),mul_zero,add_zero,monomial_pow,e]
      exact congrArg (fun k => monomial k c) (by omega : n=n/2*2)
    · refine ⟨0,monomial (n/2) α,?_⟩
      rw [zero_pow (by decide : 2≠0),zero_add,monomial_pow,e,← monomial_one_one_eq_X,monomial_mul_monomial,one_mul]
      exact congrArg (fun k => monomial k c) (by omega : n=1+n/2*2)

theorem rational_square_parity (u : E) : ∃ A B : E, u=A^2+Xf*B^2 := by
  obtain ⟨p,q,hq,repr⟩ := IsFractionRing.div_surjective F[X] u
  obtain ⟨a,b,form⟩ := polynomial_square_parity (p*q)
  have qn : ι q≠0 := fun z => nonZeroDivisors.ne_zero hq
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  refine ⟨ι a/ι q,ι b/ι q,?_⟩
  have fieldForm := congrArg ι form
  simp only [map_mul,map_add,map_pow] at fieldForm
  rw [←repr]
  field_simp
  linear_combination fieldForm

private theorem ord_Xf : ord (0 : F) Xf = 1 := by
  rw [ord_algebraMap]
  have e := rootMultiplicity_X_sub_C_self (x := (0 : F))
  simpa only [map_zero,sub_zero,Nat.cast_one] using congrArg (fun n : ℕ => (n : ℤ)) e

theorem rational_square_parity_unique {a b c d : E} (h : a^2+Xf*b^2=c^2+Xf*d^2) :
    a=c ∧ b=d := by
  have two : (2 : E)=0 := CharTwo.two_eq_zero
  have e : (a+c)^2=Xf*(b+d)^2 := by
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
    linear_combination h + two*(c^2-Xf*b^2)
  have hx : Xf≠0 := fun z => X_ne_zero ((IsFractionRing.injective F[X] E) (by simpa using z))
  by_cases hd : b+d=0
  · rw [hd,zero_pow (by decide : 2≠0),mul_zero] at e
    exact ⟨(eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp e)).trans (CharTwo.neg_eq _),
      (eq_neg_of_add_eq_zero_left hd).trans (CharTwo.neg_eq _)⟩
  have hn : a+c≠0 := fun z => mul_ne_zero hx (pow_ne_zero 2 hd) (by rw [←e,z,zero_pow (by decide)])
  have eo := congrArg (ord (0:F)) e
  rw [ord_pow _ hn,ord_mul _ hx (pow_ne_zero 2 hd),ord_pow _ hd,ord_Xf] at eo
  omega

noncomputable def rationalEven (u : E) : E := (rational_square_parity u).choose

noncomputable def rationalOdd (u : E) : E := (rational_square_parity u).choose_spec.choose

theorem rational_even_add_odd (u : E) : u=(rationalEven u)^2+Xf*(rationalOdd u)^2 :=
  (rational_square_parity u).choose_spec.choose_spec

theorem rational_parts_of_form {u a b : E} (form : u=a^2+Xf*b^2) :
    rationalEven u=a ∧ rationalOdd u=b :=
  rational_square_parity_unique ((rational_even_add_odd u).symm.trans form)

/-- Spatial derivative of the actual rational function, represented as the
square of its odd part in characteristic two. -/
noncomputable def rationalDerivative (u : E) : E := (rationalOdd u)^2

theorem rational_derivative_eq_zero_iff_square (u : E) :
    rationalDerivative u=0 ↔ ∃ v : E, u=v^2 := by
  constructor
  · intro flat
    have h := rational_even_add_odd u
    change (rationalOdd u)^2=0 at flat
    exact ⟨rationalEven u,by simpa only [flat,mul_zero,add_zero] using h⟩
  · rintro ⟨v,e⟩
    have parts := rational_parts_of_form (a := v) (b := 0) (by simpa using e)
    simp [rationalDerivative,parts.2]

theorem rationalDerivative_algebraMap (P : F[X]) : rationalDerivative (ι P)=ι P.derivative := by
  obtain ⟨a,b,e⟩ := polynomial_square_parity P
  have form := congrArg ι e
  simp only [map_add,map_mul,map_pow] at form
  have parts := rational_parts_of_form form
  have h := congrArg derivative e
  rw [derivative_add,derivative_mul,derivative_X] at h
  have sq (Q : F[X]) : (Q^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm (derivative Q) Q]
    exact CharTwo.add_self_eq_zero _
  rw [sq,sq,mul_zero,one_mul,add_zero,zero_add] at h
  rw [rationalDerivative,parts.2,h,map_pow]

theorem rationalDerivative_add (u v : E) :
    rationalDerivative (u+v)=rationalDerivative u+rationalDerivative v := by
  have form : u+v=(rationalEven u+rationalEven v)^2+Xf*(rationalOdd u+rationalOdd v)^2 := by
    conv_lhs => rw [rational_even_add_odd u,rational_even_add_odd v]
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
    ring
  unfold rationalDerivative
  rw [(rational_parts_of_form form).2,add_pow_char _ _ 2]

theorem rationalDerivative_mul (u v : E) :
    rationalDerivative (u*v)=rationalDerivative u*v+u*rationalDerivative v := by
  let a := rationalEven u
  let b := rationalOdd u
  let c := rationalEven v
  let d := rationalOdd v
  have form : u*v=(a*c+Xf*b*d)^2+Xf*(a*d+b*c)^2 := by
    have eu : u=a^2+Xf*b^2 := rational_even_add_odd u
    have ev : v=c^2+Xf*d^2 := rational_even_add_odd v
    conv_lhs => rw [eu,ev]
    rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
    ring
  change (rationalOdd (u*v))^2=b^2*v+u*d^2
  rw [(rational_parts_of_form form).2,add_pow_char _ _ 2]
  have eu : u=a^2+Xf*b^2 := rational_even_add_odd u
  have ev : v=c^2+Xf*d^2 := rational_even_add_odd v
  rw [eu,ev]
  linear_combination -CharTwo.two_eq_zero (R := E)*Xf*b^2*d^2

theorem rationalDerivative_div (u v : E) (vn : v ≠ 0) :
    rationalDerivative (u/v)=(rationalDerivative u*v+u*rationalDerivative v)/v^2 := by
  have h := rationalDerivative_mul (u/v) v
  rw [div_mul_cancel₀ u vn] at h
  have eq : rationalDerivative u*v = rationalDerivative (u/v)*v^2+u*rationalDerivative v := by
    calc
      _ = (rationalDerivative (u/v)*v+(u/v)*rationalDerivative v)*v := congrArg (· * v) h
      _ = _ := by field_simp
  apply (eq_div_iff (pow_ne_zero 2 vn)).mpr
  linear_combination -eq - CharTwo.two_eq_zero (R := E)*u*rationalDerivative v


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
