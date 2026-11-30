import ProximityPrize.SubmissionBinaryLower.ExteriorContactTransport6407
import Mathlib.Algebra.Polynomial.HasseDeriv
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

section Finite
variable {K : Type*} [Field K] [CharP K 2]

def OrdinaryOrder (P : BiPoly K) (m : ℕ) : Prop :=
  ∀ i j,i+j<m → (P.coeff j).coeff i=0

noncomputable def blow : BiPoly K→+*BiPoly K :=
  compRingHom (C (X:K[X])*X)

theorem blow_coeff (P : BiPoly K) (j : ℕ) : ((blow P).coeff j)=(X:K[X])^j*P.coeff j := by
  change (P.comp (C (X:K[X])*X)).coeff j=_
  rw [comp_C_mul_X_coeff,mul_comm]

theorem blow_divisible (P : BiPoly K) (m : ℕ) (order : OrdinaryOrder P m) :
    C (X:K[X])^m∣blow P := by
  rw [←map_pow,C_dvd_iff_dvd_coeff]
  intro j
  rw [blow_coeff]
  by_cases enough : m≤j
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ enough) _
  · have small : X^(m-j)∣P.coeff j := X_pow_dvd_iff.mpr
      (fun i hi => order i j (by omega))
    rw [show m=j+(m-j) by omega,pow_add]
    exact mul_dvd_mul dvd_rfl small

noncomputable def corrected (f h : BiPoly K) : BiPoly K :=
  C (X:K[X])*f+X*h

/-- On the spatial fibre the correction has the nonzero term of degree five. -/
theorem corrected_exact_five (f h : BiPoly K) (a : K) (ne : a≠0)
    (regular : h.map (evalRingHom 0)=monomial 4 a)
    (order : OrdinaryOrder (corrected f h) 5) :
    OrdinaryOrder (corrected f h) 5 ∧ ¬OrdinaryOrder (corrected f h) 6 := by
  refine ⟨order,?_⟩
  intro fail
  have fibre : (corrected f h).map (evalRingHom 0)=monomial 5 a := by
    unfold corrected
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,regular]
    simp only [coe_evalRingHom,eval_X,C_0,zero_mul,zero_add]
    rw [mul_comm,monomial_mul_X]
  have c := congrArg (fun p : K[X] => p.coeff 5) fibre
  simp only [coeff_map,coe_evalRingHom,coeff_monomial_same] at c
  rw [←coeff_zero_eq_eval_zero,fail 0 5 (by decide)] at c
  exact ne c.symm

private theorem taylor_remainder (P : K[X]) (x : K) :
    X^2∣taylor x P-C (P.eval x)+X*(taylor x P).derivative := by
  rw [X_pow_dvd_iff]
  intro j below
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simp [coeff_add,coeff_sub,coeff_X_mul, taylor_coeff_zero]
  · rw [coeff_add,coeff_sub]
    have e : (X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1 := by
      rw [mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
      simp
    rw [e]
    simp [CharTwo.add_self_eq_zero]

/-- Evaluation along the Taylor graph after substitution of the first
coefficient. The input ordinate y is the actual fit value. -/
theorem shifted_eval (P : K[X]) (p : BiPoly K) (x y : K) :
    (shiftBi x y p).eval (taylor x P-C y)=taylor x (p.eval P) := by
  unfold shiftBi
  rw [eval_comp,eval_add,eval_C,eval_X]
  have e : C y+(taylor x P-C y)=taylor x P := by ring
  rw [e]
  simp only [taylor_apply]
  have eq := Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) P
  simpa only [coe_compRingHom,add_comm] using eq

theorem chart_witness {f h : BiPoly K} (P : K[X]) (x y : K)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative)
    (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5) :
    ∃ Q V W : BiPoly K,
      blow (shiftBi x y h)=C (X:K[X])^3*V ∧
      blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W ∧
      ∃ U : K[X], Q=C U ∧ X*U=taylor x P-C y ∧
        (∀ j,(X^j∣V.eval U ∧ X^j∣W.eval U) ↔ X^(j+3)∣taylor x (h.eval P)) := by
  have first : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
  obtain ⟨V,v⟩ := blow_divisible _ 3 ho
  obtain ⟨W,k⟩ := blow_divisible _ 5 ko
  have s1 := congrArg (fun p : BiPoly K => p.eval U) v
  have s2 := congrArg (fun p : BiPoly K => p.eval U) k
  have e : (C (X:K[X])*X : BiPoly K).eval U=taylor x P-C y := by
    rw [eval_mul,eval_C,eval_X]
    exact u.symm
  simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at s1
  simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
  have s2' : X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^5*W.eval U := by
    unfold corrected at s2
    simpa only [eval_add,eval_mul,eval_C,eval_X,shifted_eval] using s2
  rw [root,taylor_mul,taylor_derivative] at s2'
  have rem : X^2∣taylor x P-C y+X*(taylor x P).derivative := by
    rw [←fit]
    exact taylor_remainder P x
  obtain ⟨D,d⟩ := rem
  have wv : W.eval U=V.eval U*D := by
    have e0 : X^5*W.eval U=X^5*(V.eval U*D) := by
      rw [←s2']
      calc
        _ = taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative) := by ring
        _ = _ := by rw [s1,d]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e0
  refine ⟨C U,V,W,v,k,U,rfl,u.symm,?_⟩
  intro j
  constructor
  · rintro ⟨hV,_⟩
    rw [s1,show j+3=3+j by omega,pow_add]
    exact mul_dvd_mul dvd_rfl hV
  · intro z
    have h : X^j∣V.eval U := by
      rw [s1,show j+3=3+j by omega,pow_add] at z
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp z
    exact ⟨h,by rw [wv]; exact dvd_mul_of_dvd_left h _⟩

end Finite

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
