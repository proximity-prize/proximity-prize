import ProximityPrize.SubmissionBinaryLower.NativeAlphaAssembly6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralTPoleLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100

section Generic

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)

theorem alpha_odd_zero_of_flat {u : E} (h : rationalDerivative u=0) : rationalOdd u=0 := by
  by_contra z
  exact pow_ne_zero 2 z h

theorem alpha_odd_order_of_lower (x : F) (u : E) (n : ℤ) (h : n≤ord x u)
    (hn : rationalOdd u≠0) : n/2≤ord x (rationalOdd u) := by
  have dn : rationalDerivative u≠0 := pow_ne_zero _ hn
  have un : u≠0 := fun z => dn (by rw [z,general_derivative_zero])
  have e := rational_derivative_lower_of_bound x un dn n h
  change n-n%2≤ord x ((rationalOdd u)^2) at e
  rw [ord_pow x hn] at e
  change n-n%2≤2*ord x (rationalOdd u) at e
  omega

theorem alpha_odd_order_regular (x : F) (u : E) (n : ℤ) (h : u=0 ∨ n≤ord x u) :
    rationalOdd u=0 ∨ n/2≤ord x (rationalOdd u) := by
  by_cases zn : rationalOdd u=0
  · exact Or.inl zn
  have un : u≠0 := fun z => zn (alpha_odd_zero_of_flat (by rw [z,general_derivative_zero]))
  exact Or.inr (alpha_odd_order_of_lower x u n (h.resolve_left un) zn)

private theorem alpha_coefficient_times_square (x : F) (u v : E) (n : ℤ)
    (h : n≤ord x u) (v0 : 0≤ord x v) :
    u*v^2=0 ∨ n≤ord x (u*v^2) := by
  by_cases un : u=0
  · exact Or.inl (by rw [un,zero_mul])
  by_cases vn : v=0
  · exact Or.inl (by rw [vn,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  rw [ord_mul x un (pow_ne_zero _ vn),ord_pow x vn]
  exact Or.inr (by omega)

/-- The first determinant is controlled by the odd parts of UP and UQ
and, at a zero of yd, by the odd part of VP. -/
theorem alpha_payer_local_orders (x : F) {f V P Q C yn yd nu gamma eta : E}
    (fN : f≠0) (Cn : C≠0) (gn : gamma≠0)
    (g0 : ord x gamma=0) (eta0 : 0≤ord x eta)
    (ny : 0≤ord x yn) (dy : 0≤ord x yd) (vnu : 0≤ord x nu)
    (ynYd : (yd≠0 ∧ ord x yd=0) ∨ (yn≠0 ∧ ord x yn=0))
    (Veq : V=rationalEven f+eta*ι (Polynomial.X:F[X])*rationalOdd f)
    (Peq : P=rationalOdd f*yn^2+V*yd^2) (Qeq : Q=gamma^2*V+nu^2*rationalOdd f)
    (Ceq : C=rationalOdd (V*rationalOdd f)) :
    P≠0 ∧ Q≠0 ∧
    let d := ord x f/2
    d≤ord x P ∧ d≤ord x Q ∧
    d+(ord x P-d)/2≤ord x C ∧ d+(ord x Q-d)/2≤ord x C := by
  let U := rationalOdd f
  let ev := rationalEven f
  let d := ord x f/2
  have un : U≠0 := fun z => Cn (by
    rw [Ceq,show rationalOdd f=0 from z,mul_zero]
    exact alpha_odd_zero_of_flat general_derivative_zero)
  have vn : V≠0 := fun z => Cn (by rw [Ceq,z,zero_mul]; exact alpha_odd_zero_of_flat general_derivative_zero)
  have hu : d≤ord x U := alpha_odd_order_of_lower x f (ord x f) le_rfl un
  have xx : 0≤ord x (ι (Polynomial.X:F[X])) := by rw [ord_algebraMap]; positivity
  have exn : ι (Polynomial.X:F[X])≠0 := fun e => X_ne_zero
    ((IsFractionRing.injective F[X] E) (by simpa using e))
  have vex : ev=0 ∨ d≤ord x ev := by
    by_cases en : ev=0
    · exact Or.inl en
    have decomp : f=ev^2+ι (Polynomial.X:F[X])*U^2 := rational_even_add_odd f
    have t : ev^2=f+ι (Polynomial.X:F[X])*U^2 := by
      rw [decomp,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have k : 2*d≤ord x f := by unfold d; omega
    have n : 2*d≤ord x (ι (Polynomial.X:F[X])*U^2) := by
      rw [ord_mul x exn (pow_ne_zero _ un),ord_pow x un]
      omega
    have l := general_ord_add_lower x (t ▸ pow_ne_zero 2 en) (Or.inr k) (Or.inr n)
    rw [min_self,←t,ord_pow x en] at l
    exact Or.inr (by omega)
  have hv : d≤ord x V := by
    have h : eta*ι (Polynomial.X:F[X])*U=0 ∨ d≤ord x (eta*ι (Polynomial.X:F[X])*U) := by
      by_cases etan : eta=0
      · exact Or.inl (by rw [etan,zero_mul,zero_mul])
      rw [ord_mul x (mul_ne_zero etan exn) un,ord_mul x etan exn]
      exact Or.inr (by omega)
    change V=ev+eta*ι (Polynomial.X:F[X])*U at Veq
    have l := general_ord_add_lower x (Veq ▸ vn) vex h
    rwa [min_self,←Veq] at l
  have pU : rationalOdd (U*P)=yd*C := by
    rw [Peq,show U*(rationalOdd f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only [U]; ring,
      odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),zero_add,←Ceq]
  have pV : rationalOdd (V*P)=yn*C := by
    rw [Peq,show V*(rationalOdd f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only [U]; ring,
      odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),add_zero,←Ceq]
  have qU : rationalOdd (U*Q)=gamma*C := by
    rw [Qeq,show U*(gamma^2*V+nu^2*rationalOdd f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only [U]; ring,
      odd_add,odd_square_mul,alpha_odd_zero_of_flat (rationalDerivative_square _),add_zero,←Ceq]
  have odd0 : rationalOdd (0:E)=0 := alpha_odd_zero_of_flat general_derivative_zero
  have pn : P≠0 := by
    intro z
    rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
    · rw [z,mul_zero,odd0] at pU
      exact mul_ne_zero yn Cn pU.symm
    · rw [z,mul_zero,odd0] at pV
      exact mul_ne_zero yn Cn pV.symm
  have qn : Q≠0 := by
    intro z
    rw [z,mul_zero,odd0] at qU
    exact mul_ne_zero gn Cn qU.symm
  have pBound : d≤ord x P := by
    change P=U*yn^2+V*yd^2 at Peq
    have a := general_ord_add_lower x (Peq ▸ pn)
      (alpha_coefficient_times_square x U yn d hu ny) (alpha_coefficient_times_square x V yd d hv dy)
    rwa [min_self,←Peq] at a
  have qBound : d≤ord x Q := by
    have eq : Q=V*gamma^2+U*nu^2 := by rw [Qeq]; dsimp only [U]; ring
    have a := general_ord_add_lower x (eq ▸ qn)
      (alpha_coefficient_times_square x V gamma d hv (by omega))
      (alpha_coefficient_times_square x U nu d hu vnu)
    rwa [min_self,←eq] at a
  have cP : d+(ord x P-d)/2≤ord x C := by
    rcases ynYd with ⟨yn,yo⟩|⟨yn,yo⟩
    · have cN : rationalOdd (U*P)≠0 := pU.symm ▸ mul_ne_zero yn Cn
      have c := alpha_odd_order_of_lower x (U*P) (d+ord x P) (by rw [ord_mul x un pn]; omega) cN
      rw [pU,ord_mul x yn Cn,yo,zero_add] at c
      omega
    · have cN : rationalOdd (V*P)≠0 := pV.symm ▸ mul_ne_zero yn Cn
      have c := alpha_odd_order_of_lower x (V*P) (d+ord x P) (by rw [ord_mul x vn pn]; omega) cN
      rw [pV,ord_mul x yn Cn,yo,zero_add] at c
      omega
  have cQ : d+(ord x Q-d)/2≤ord x C := by
    have cN : rationalOdd (U*Q)≠0 := qU.symm ▸ mul_ne_zero gn Cn
    have c := alpha_odd_order_of_lower x (U*Q) (d+ord x Q) (by rw [ord_mul x un qn]; omega) cN
    rw [qU,ord_mul x gn Cn,g0,zero_add] at c
    omega
  exact ⟨pn,qn,pBound,qBound,cP,cQ⟩

end Generic

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
