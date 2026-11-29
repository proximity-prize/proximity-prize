import ProximityPrize.SubmissionBinaryLower.NativePlaceDerivative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddCharge6407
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

private theorem square_derivative_order (x : F) {u v d : F[X]}
    (un : u ≠ 0) (vn : v ≠ 0) (dn : d ≠ 0) (e : d^2 = (u*v).derivative) :
    derivativeOrd ((u.rootMultiplicity x : ℤ)+v.rootMultiplicity x) (2*(d.rootMultiplicity x : ℤ)) := by
  have ne : (u*v).derivative ≠ 0 := e ▸ pow_ne_zero 2 dn
  have h := derivative_order_at_place x (u*v) (mul_ne_zero un vn) ne
  dsimp only at h
  rw [rootMultiplicity_mul (mul_ne_zero un vn), ← e, pow_two,
    rootMultiplicity_mul (mul_ne_zero dn dn), Nat.cast_add, Nat.cast_add] at h
  unfold derivativeOrd
  omega

/-- Pass from the shifted polynomial Wronskians to the local 27-fold charge.
The two mixed derivative-contact bounds concern the translated free row. -/
theorem odd_leading_charge_of_translated_coefficients (x : F) (site : OddChargeSite)
    (A B C P Q R res : F[X]) (V T M K : E)
    (an : A ≠ 0) (bn : B ≠ 0) (cn : C ≠ 0) (pn : P ≠ 0) (qn : Q ≠ 0) (rn : R ≠ 0)
    (vn : V ≠ 0) (tn : T ≠ 0) (mn : M ≠ 0)
    (p2 : P^2 = (A*C).derivative) (q2 : Q^2 = (A*B).derivative) (r2 : R^2 = (B*C).derivative)
    (centre : ι R = ι Q*V^2) (sqrtK : K = ι A*T^2)
    (det : (ι P)^2 + ι Q*ι R = M^2*K^2)
    (resEq : ι res = (ι A*V^4+ι B*V^2+ι C)*M^8*K^8)
    (Mord : ord x M = site.isNode)
    (rcontent : 5*min (A.rootMultiplicity x : ℤ)
      (min (B.rootMultiplicity x : ℤ) (C.rootMultiplicity x : ℤ)) ≤ res.rootMultiplicity x)
    (cp : min ((A.rootMultiplicity x : ℤ)+2*site.contact)
      ((C.rootMultiplicity x : ℤ)+max 0 (2*site.contact-4)) ≤ 2*(P.rootMultiplicity x : ℤ)+ord x V)
    (cr : min ((B.rootMultiplicity x : ℤ)+2*site.contact)
      ((C.rootMultiplicity x : ℤ)+max 0 (2*site.contact-2)) ≤ 2*(R.rootMultiplicity x : ℤ)+ord x V)
    (horizontalC : 2*site.contact-1 ≤ (C.rootMultiplicity x : ℤ))
    (horizontalB : 2*site.contact-3 ≤ (B.rootMultiplicity x : ℤ))
    (fibre : site.fibre (A.rootMultiplicity x) (B.rootMultiplicity x) (C.rootMultiplicity x))
    (base : site.base ≤ (res.rootMultiplicity x : ℤ)) :
    27*((A.rootMultiplicity x : ℤ)%2) ≤ 7*(A.rootMultiplicity x : ℤ)+
      2*((res.rootMultiplicity x : ℤ)-site.base)+
      site.content (A.rootMultiplicity x) (B.rootMultiplicity x) (C.rootMultiplicity x)+site.allowance := by
  have nz (p : F[X]) (n : p ≠ 0) : ι p ≠ 0 :=
    fun h => n ((IsFractionRing.injective F[X] E) (by simpa using h))
  let a := ι A
  let b := ι B
  let c := ι C
  let p := ι P
  let q := ι Q
  let r := ι R
  have an₀ : a ≠ 0 := nz _ an
  have bn₀ : b ≠ 0 := nz _ bn
  have cn₀ : c ≠ 0 := nz _ cn
  have qn₀ : q ≠ 0 := nz _ qn
  have pn₀ : p ≠ 0 := nz _ pn
  have kn : K ≠ 0 := sqrtK ▸ mul_ne_zero an₀ (pow_ne_zero 2 tn)
  have co : c = a*V^4+b*(p/q)^2 := by
    have h : a*r^2+b*p^2+c*q^2=0 := by
      simpa only [a, b, c, p, q, r, map_mul, map_pow, map_add, map_zero] using
        congrArg ι (polynomial_wronskian_relation A B C P Q R p2 q2 r2)
    change r = q*V^2 at centre
    rw [centre, mul_pow, ← pow_mul] at h
    field_simp
    linear_combination h - CharTwo.two_eq_zero (R := E)*(a*(q^2*V^4)+b*p^2)
  have mk : q*V+p = M*K := by
    have d := det
    change p^2+q*r=M^2*K^2 at d
    change r=q*V^2 at centre
    rw [centre] at d
    have e : (q*V+p-M*K)^2=0 := by
      rw [CharTwo.sub_eq_add, add_pow_char _ _ 2, add_pow_char _ _ 2, mul_pow, mul_pow]
      linear_combination d + CharTwo.two_eq_zero (R := E)*(M^2*K^2)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  have facto : ι res = b*M^10*K^10/q^2 := by
    change ι res = (a*V^4+b*V^2+c)*M^8*K^8 at resEq
    rw [resEq, co]
    have h : a*V^4+b*V^2+(a*V^4+b*(p/q)^2)=b*((q*V+p)/q)^2 := by
      field_simp
      linear_combination CharTwo.two_eq_zero (R := E)*(a*V^4*q^2 - V*b*q*p)
    rw [h, mk]
    field_simp
  have tK := ord_triangle_of_add x (mul_ne_zero qn₀ vn) pn₀ (mul_ne_zero mn kn) mk
  have tC := ord_triangle_of_add x (mul_ne_zero an₀ (pow_ne_zero 4 vn))
    (mul_ne_zero bn₀ (pow_ne_zero 2 (div_ne_zero pn₀ qn₀))) cn₀ co.symm
  have rord := congrArg (ord x) centre
  have kord := congrArg (ord x) sqrtK
  have result := congrArg (ord x) facto
  rw [ord_mul _ (nz _ qn) (pow_ne_zero 2 vn), ord_pow _ vn] at rord
  rw [ord_mul _ (nz _ an) (pow_ne_zero 2 tn), ord_pow _ tn] at kord
  rw [ord_div _ (mul_ne_zero (mul_ne_zero bn₀ (pow_ne_zero 10 mn)) (pow_ne_zero 10 kn))
      (pow_ne_zero 2 qn₀), ord_mul _ (mul_ne_zero bn₀ (pow_ne_zero 10 mn)) (pow_ne_zero 10 kn),
    ord_mul _ bn₀ (pow_ne_zero 10 mn), ord_pow _ mn, ord_pow _ kn, ord_pow _ qn₀, Mord] at result
  rw [ord_mul _ qn₀ vn, ord_mul _ mn kn, Mord] at tK
  rw [ord_mul _ an₀ (pow_ne_zero 4 vn), ord_pow _ vn,
    ord_mul _ bn₀ (pow_ne_zero 2 (div_ne_zero pn₀ qn₀)), ord_pow _ (div_ne_zero pn₀ qn₀),
    ord_div _ pn₀ qn₀] at tC
  simp only [a,b,c,p,q,ord_algebraMap] at rord kord result tK tC
  refine odd_leading_charge site _ _ _ _ _ _ (ord x V) (ord x T)
    ((P.rootMultiplicity x : ℤ)-Q.rootMultiplicity x) _ (ord x K)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    kord rord rfl tK ⟨by rw [min_comm]; exact tC.2.1, by rw [min_comm]; exact tC.2.2, tC.1⟩ result rcontent
    (square_derivative_order x an bn qn q2) (square_derivative_order x an cn pn p2)
    (square_derivative_order x bn cn rn r2) cp cr horizontalC horizontalB fibre base


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
