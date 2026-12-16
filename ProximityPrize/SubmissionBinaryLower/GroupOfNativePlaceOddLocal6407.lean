import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import Mathlib.Algebra.Order.Ring.Int

-- Source unit NativePlaceDerivative6407.lean
section UnitOfNativePlaceDerivative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false

variable {F : Type*} [Field F] [CharP F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

/-- In characteristic two the derivative drops a finite order by exactly one
at odd order. At even order it retains at least the same divisibility. -/
theorem derivative_local_orders (x : F) (P : F[X]) (Pn : P ≠ 0) :
    let m := P.rootMultiplicity x
    (m % 2 = 1 → P.derivative ≠ 0 ∧ P.derivative.rootMultiplicity x = m - 1) ∧
    (m % 2 = 0 → (X-C x)^m ∣ P.derivative) := by
  let z := X-C x
  let m := P.rootMultiplicity x
  obtain ⟨U, hU, hnot⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
  change P = z^m*U at hU
  have Un : ¬ z ∣ U := hnot
  have eu : U.eval x ≠ 0 := fun h => Un (dvd_iff_isRoot.mpr h)
  have zd : z.derivative = 1 := by simp [z, derivative_sub]
  have form : P.derivative = (m : F[X])*z^(m-1)*U + z^m*U.derivative := by
    rw [hU, derivative_mul, derivative_pow, zd, mul_one, map_natCast]
  refine ⟨?_, ?_⟩
  · intro odd
    have odd' : m%2 = 1 := odd
    have mpos : 0 < m := by omega
    have cast : (m : F[X]) = 1 := by rw [CharP.cast_eq_mod (F[X]) 2, odd', Nat.cast_one]
    let T := U+z*U.derivative
    have tn : T.eval x ≠ 0 := by simpa [T, z] using eu
    have Te : T ≠ 0 := fun h => tn (by simp [h])
    have pde : P.derivative = z^(m-1)*T := by
      rw [form, cast, one_mul, show z^m = z^(m-1)*z by rw [← pow_succ]; congr 1; omega]
      dsimp only [T]
      ring
    have pn := mul_ne_zero (pow_ne_zero (m-1) (X_sub_C_ne_zero x)) Te
    refine ⟨pde ▸ pn, ?_⟩
    have e := (le_rootMultiplicity_iff (pde ▸ pn)).mpr (show z^(m-1) ∣ P.derivative from
      ⟨T, pde⟩)
    have hnot' : ¬ z^m ∣ P.derivative := by
      intro dv
      rw [pde, show z^m = z^(m-1)*z by rw [← pow_succ]; congr 1; omega] at dv
      exact (fun h => tn (dvd_iff_isRoot.mp h))
        ((mul_dvd_mul_iff_left (pow_ne_zero (m-1) (X_sub_C_ne_zero x))).mp dv)
    have top : ¬ m ≤ P.derivative.rootMultiplicity x :=
      fun h => hnot' ((le_rootMultiplicity_iff (pde ▸ pn)).mp h)
    change m - 1 ≤ P.derivative.rootMultiplicity x at e
    change P.derivative.rootMultiplicity x = m - 1
    omega
  · intro even
    have cast : (m : F[X]) = 0 := by rw [CharP.cast_eq_mod (F[X]) 2, even, Nat.cast_zero]
    rw [form, cast, zero_mul, zero_mul, zero_add]
    exact dvd_mul_right _ _

/-- Exact derivative orders of a polynomial product after translation. -/
theorem derivative_order_at_place (x : F) (P : F[X]) (Pn : P ≠ 0) (dn : P.derivative ≠ 0) :
    let m := (P.rootMultiplicity x : ℤ)
    let d := (P.derivative.rootMultiplicity x : ℤ)
    m-m%2 ≤ d ∧ (m%2 = 1 → d = m-1) := by
  obtain ⟨odd, even⟩ := derivative_local_orders x P Pn
  dsimp only at odd even ⊢
  by_cases h : P.rootMultiplicity x % 2 = 1
  · have e := (odd h).2
    omega
  · have e : P.rootMultiplicity x % 2 = 0 := by omega
    have b := (le_rootMultiplicity_iff dn).mpr (even e)
    omega

/-- A constant representative of the centre can always be lifted by a flat
term divisible by the eighth spatial power while avoiding a prescribed finite
collection of zero rational evaluations. -/
theorem exists_flat_lift_avoiding_polynomial (x y : F) (B : E[X]) (Bn : B ≠ 0) :
    ∃ Y : F[X], Y.derivative = 0 ∧ (X-C x)^8 ∣ Y-C y ∧ B.eval (ι Y) ≠ 0 := by
  let z := X-C x
  let Y (j : ℕ) := C y + z^(8*(j+1))
  have inj : Function.Injective (fun j => ι (Y j)) := by
    intro j k he
    have e := (IsFractionRing.injective F[X] E) he
    change C y+z^(8*(j+1)) = C y+z^(8*(k+1)) at e
    have deg := congrArg natDegree (add_left_cancel e)
    rw [natDegree_pow, natDegree_pow, show z.natDegree = 1 from natDegree_X_sub_C x] at deg
    omega
  have exist : ∃ j, B.eval (ι (Y j)) ≠ 0 := by
    by_contra! h
    have fin : Set.Finite {x : E | B.IsRoot x} := finite_setOfPred_isRoot Bn
    have included : Set.range (fun j => ι (Y j)) ⊆ {x : E | B.IsRoot x} := by
      rintro _ ⟨j, rfl⟩
      exact h j
    exact (Set.infinite_range_of_injective inj) (fin.subset included)
  obtain ⟨j, hj⟩ := exist
  refine ⟨Y j, ?_, ?_, hj⟩
  · have e : z^(8*(j+1)) = (z^(4*(j+1)))^2 := by rw [← pow_mul]; congr 1; omega
    change (C y + z^(8*(j+1))).derivative = 0
    rw [e, derivative_add, derivative_C, derivative_pow]
    have two : ((2 : ℕ) : F)=0 := CharP.cast_eq_zero _ 2
    rw [two, map_zero, zero_mul, zero_mul, zero_add]
  · change z^8 ∣ C y + z^(8*(j+1))-C y
    rw [add_sub_cancel_left]
    exact pow_dvd_pow _ (by omega)

/-- Mixed derivative contacts for a rational plane with cleared denominator.
Divisibility hypotheses also cover an identically zero differentiated row. -/
theorem mixed_wronskian_contact (x : F) (A C U δ P : F[X]) (da dc : ℕ)
    (Un : U ≠ 0) (δn : δ ≠ 0) (Pn : P ≠ 0)
    (sq : P^2 = (A*C).derivative)
    (hA : (X-Polynomial.C x)^da*δ ∣ (A*U).derivative)
    (hC : (X-Polynomial.C x)^dc*δ ∣ (C*U).derivative) :
    min ((A.rootMultiplicity x : ℤ)+dc) ((C.rootMultiplicity x : ℤ)+da) ≤
      2*(P.rootMultiplicity x : ℤ)+ord x (ι U/ι δ) := by
  let z := X-Polynomial.C x
  let m := min (A.rootMultiplicity x+dc) (C.rootMultiplicity x+da)
  have wr : P^2*U = A*(C*U).derivative+C*(A*U).derivative := by
    rw [sq, derivative_mul, derivative_mul, derivative_mul]
    linear_combination -CharTwo.two_eq_zero (R := F[X])*A*C*U.derivative
  have d₁ : z^(A.rootMultiplicity x+dc)*δ ∣ A*(C*U).derivative := by
    simpa only [pow_add, mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd A x) hC
  have d₂ : z^(C.rootMultiplicity x+da)*δ ∣ C*(A*U).derivative := by
    simpa only [pow_add, mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd C x) hA
  have e₁ : z^m*δ ∣ A*(C*U).derivative :=
    (mul_dvd_mul_right (pow_dvd_pow z (min_le_left _ _)) δ).trans d₁
  have e₂ : z^m*δ ∣ C*(A*U).derivative :=
    (mul_dvd_mul_right (pow_dvd_pow z (min_le_right _ _)) δ).trans d₂
  obtain ⟨J, eq⟩ : z^m*δ ∣ P^2*U := by rw [wr]; exact dvd_add e₁ e₂
  have Jn := right_ne_zero_of_mul (eq ▸ mul_ne_zero (pow_ne_zero 2 Pn) Un)
  have zn : z ≠ 0 := X_sub_C_ne_zero _
  have h := congrArg (Polynomial.rootMultiplicity x) eq
  have p2 : (P^2).rootMultiplicity x = 2*P.rootMultiplicity x := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero Pn Pn), two_mul]
  have zm' : (z^m).rootMultiplicity x = m := rootMultiplicity_X_sub_C_pow x m
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 Pn) Un), p2,
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zn) δn) Jn),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ zn) δn), zm'] at h
  rw [ord_fraction x Un δn]
  dsimp only [m] at h
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceDerivative6407

-- Source unit NativePlaceOddCharge6407.lean
section UnitOfNativePlaceOddCharge6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false

inductive OddChargeSite
  | exterior | zero | tangent | finite | regularTwo | exceptionalTwo | three

namespace OddChargeSite

def isNode : OddChargeSite → ℤ
  | exterior => 0
  | _ => 1

def contact : OddChargeSite → ℤ
  | exterior | zero => 0
  | tangent | finite => 1
  | regularTwo | exceptionalTwo => 2
  | three => 3

def base : OddChargeSite → ℤ
  | exterior | zero => 0
  | tangent | finite => 1
  | regularTwo | exceptionalTwo => 11
  | three => 29

def allowance : OddChargeSite → ℤ
  | exterior | regularTwo => 0
  | zero | three => 20
  | tangent => -4
  | finite => 12
  | exceptionalTwo => 16

def content (site : OddChargeSite) (a b c : ℤ) : ℤ :=
  match site with
  | exterior => if 0 < a ∧ 0 < b ∧ 0 < c then 10 else 0
  | _ => 0

def fibre (site : OddChargeSite) (a b c : ℤ) : Prop :=
  match site with
  | exterior | zero => True
  | tangent => (a = 0 ∨ b = 0) ∧ 2 ≤ c
  | finite | exceptionalTwo => 1 ≤ a ∧ 1 ≤ b
  | regularTwo => a = 0
  | three => a = 1

end OddChargeSite












end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddCharge6407

-- Source unit NativePlaceOddLocal6407.lean
section UnitOfNativePlaceOddLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

variable {F : Type*} [Field F] [CharP F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

theorem shifted_wronskian_squares (a b c p q r y : F[X])
    (p2 : p^2=(a*c).derivative) (q2 : q^2=(a*b).derivative) (r2 : r^2=(b*c).derivative) :
    let h := a*y^4+b*y^2+c
    (p+q*y)^2=(a*h).derivative ∧ (r+q*y^2)^2=(b*h).derivative := by
  dsimp only
  have deriv_square (P : F[X]) : (P^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm (derivative P) P]
    exact CharTwo.add_self_eq_zero _
  have deriv_fourth (P : F[X]) : (P^4).derivative=0 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,deriv_square]
  constructor
  · rw [add_pow_char _ _ 2, mul_pow, p2, q2]
    have e : a*(a*y^4+b*y^2+c) = (a*y^2)^2+(a*b)*y^2+a*c := by ring
    rw [e, derivative_add, derivative_add, deriv_square, derivative_mul (f := a*b),
      deriv_square, mul_zero, add_zero, zero_add]
    ring
  · rw [add_pow_char _ _ 2, mul_pow, r2, q2]
    have e : b*(a*y^4+b*y^2+c) = (a*b)*y^4+(b*y)^2+b*c := by ring
    rw [e, derivative_add, derivative_add, deriv_square, derivative_mul (f := a*b),
      deriv_fourth, mul_zero, add_zero, add_zero, ← pow_mul y]
    ring

/-- Select the flat ordinate lift so the orders of the translated plane,
quartic constant, and both translated minor square roots are finite. -/
theorem exists_flat_quartic_lift (x y : F) (a b c p q r v : E) (an : a ≠ 0) (qn : q ≠ 0) :
    ∃ Y : F[X], Y.derivative = 0 ∧ (X-C x)^8 ∣ Y-C y ∧
      v+ι Y ≠ 0 ∧ a*(ι Y)^4+b*(ι Y)^2+c ≠ 0 ∧ p+q*ι Y ≠ 0 ∧ r+q*(ι Y)^2 ≠ 0 := by
  let U : E[X] := X + C v
  let H : E[X] := C a*X^4 + C b*X^2 + C c
  let P : E[X] := C q*X^1 + C p
  let R : E[X] := C q*X^2 + C r
  have un : U ≠ 0 := by
    intro h
    have e := congrArg (fun f : E[X] => f.coeff 1) h
    simpa [U] using e
  have hn : H ≠ 0 := by
    intro h
    have e := congrArg (fun f : E[X] => f.coeff 4) h
    exact an (by simpa [H, coeff_C_mul_X_pow] using e)
  have pn : P ≠ 0 := by
    intro h
    have e := congrArg (fun f : E[X] => f.coeff 1) h
    exact qn (by
      simpa only [P, coeff_add, coeff_C_mul_X_pow, if_pos rfl, coeff_C, if_neg (by decide : (1:ℕ) ≠ 0),
        ite_true, add_zero, coeff_zero] using e)
  have rn : R ≠ 0 := by
    intro h
    have e := congrArg (fun f : E[X] => f.coeff 2) h
    exact qn (by simpa [R, coeff_C_mul_X_pow] using e)
  obtain ⟨Y, dy, jets, ne⟩ := exists_flat_lift_avoiding_polynomial x y (U*H*P*R)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero un hn) pn) rn)
  refine ⟨Y, dy, jets, ?_⟩
  simp only [U, H, P, R, eval_mul, eval_add, eval_pow, eval_X, eval_C] at ne
  exact ⟨by simpa only [add_comm] using left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ne)),
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ne)),
    by simpa only [add_comm, pow_one] using right_ne_zero_of_mul (left_ne_zero_of_mul ne),
    by simpa only [add_comm] using right_ne_zero_of_mul ne⟩

theorem polynomial_wronskian_relation (a b c p q r : F[X])
    (p2 : p^2=(a*c).derivative) (q2 : q^2=(a*b).derivative) (r2 : r^2=(b*c).derivative) :
    a*r^2+b*p^2+c*q^2=0 := by
  rw [p2, q2, r2, derivative_mul, derivative_mul, derivative_mul]
  linear_combination CharTwo.two_eq_zero (R := F[X]) *
    (a*derivative b*c+a*b*derivative c+b*derivative a*c)




end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceOddLocal6407
