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

def orderTriangle (a b c : ℤ) : Prop := min a b ≤ c ∧ min a c ≤ b ∧ min b c ≤ a

def derivativeOrd (u du : ℤ) : Prop :=
  u - u % 2 ≤ du ∧ (u % 2 = 1 → du = u - 1)

private theorem exterior1B (q j R res : ℤ) (j_eq : j=1+2*R)
    (resultant : res=10*j-2*q) (dq : 2*q=0) (base : 0≤ res) : 10≤ res := by omega

private theorem exterior1C (b q p V j R v res : ℤ)
    (j_eq : j=1+2*R) (v_eq : v=p-q)
    (tri : min 0 (1+4*V) ≤ b+2*v) (resultant : res=b+10*j-2*q)
    (dq : derivativeOrd (1+b) (2*q)) (dp : p=0) (cp : 0≤2*p+V)
    (base : 0≤ res) : 10≤ res := by
  unfold derivativeOrd at dq
  omega

private theorem exterior3B (c q p r V j v res : ℤ) (cn : 0≤ c) (rn : 0≤ r)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ j)
    (t₁ : min (3+4*V) (2*v) ≤ c) (t₂ : min c (3+4*V) ≤ 2*v)
    (resultant : res=10*j-2*q) (dq : 2≤2*q)
    (dp : 3+c-(3+c)%2≤2*p) (dr : derivativeOrd c (2*r))
    (cr : 0≤2*r+V) : 3≤ res := by
  unfold derivativeOrd at dr
  omega

private theorem exterior3C (b q p r V j v res : ℤ) (bn : 0≤ b) (rn : 0≤ r)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ j) (t : min 0 (3+4*V) ≤ b+2*v)
    (resultant : res=b+10*j-2*q) (dq : 3+b-(3+b)%2≤2*q) (dp : 2≤2*p)
    (cp : 0≤2*p+V) : 3≤ res := by omega

private theorem tangent_charge (b c q p r V j v res : ℤ) (bn : 0≤ b) (qn : 0≤ q) (cn : 2≤ c)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ 1+j) (t : min c (4*V) ≤ b+2*v)
    (resultant : res=b+10+10*j-2*q) (dp : c-c%2≤2*p) (dr : b+c-(b+c)%2≤2*r)
    (cp : 2≤2*p+V) : 3≤ res := by omega

private theorem tangent_leading3_charge (c q p r V j v res : ℤ) (cn : 2≤ c)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ 1+j) (t : min c (3+4*V) ≤ 2*v)
    (resultant : res=10+10*j-2*q) (dq : 2≤2*q) (cr : 2≤2*r+V) : 6≤ res := by omega

private theorem exception_charge (b c q p r V j v res : ℤ) (bn : 1≤ b) (cn : 3≤ c)
    (r_eq : r=q+2*V) (v_eq : v=p-q) (k : min (q+V) p ≤ 1+j)
    (t₁ : min c (b+2*v) ≤ 1+4*V) (t₂ : min c (1+4*V) ≤ b+2*v)
    (resultant : res=b+10+10*j-2*q) (dq : 1+b-(1+b)%2≤2*q)
    (dp : 1+c-(1+c)%2≤2*p) (dr : b+c-(b+c)%2≤2*r)
    (cp : min 5 c ≤ 2*p+V) (cr : min (b+4) (c+2) ≤ 2*r+V) : 13≤ res := by omega

set_option maxHeartbeats 1700000 in
/-- Local comparison for the 27-fold bound. All coefficient and Wronskian
orders are finite, so this statement has no convention concerning zero inputs. -/
theorem odd_leading_charge (site : OddChargeSite) (a b c q p r V R v₀ res j : ℤ)
    (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c) (qn : 0 ≤ q) (pn : 0 ≤ p) (rn : 0 ≤ r)
    (j_eq : j = a+2*R) (r_eq : r = q+2*V) (v_eq : v₀ = p-q)
    (triK : orderTriangle (q+V) p (site.isNode+j))
    (triC : orderTriangle c (a+4*V) (b+2*v₀))
    (resultant : res = b+10*site.isNode+10*j-2*q)
    (resultant_content : 5*min a (min b c) ≤ res)
    (dq : derivativeOrd (a+b) (2*q)) (dp : derivativeOrd (a+c) (2*p))
    (dr : derivativeOrd (b+c) (2*r))
    (cp : min (a+2*site.contact) (c+max 0 (2*site.contact-4)) ≤ 2*p+V)
    (cr : min (b+2*site.contact) (c+max 0 (2*site.contact-2)) ≤ 2*r+V)
    (horizontalC : 2*site.contact - 1 ≤ c) (horizontalB : 2*site.contact - 3 ≤ b)
    (fibre : site.fibre a b c) (base : site.base ≤ res) :
    27*(a%2) ≤ 7*a+2*(res-site.base)+site.content a b c+site.allowance := by
  cases site <;> simp only [OddChargeSite.isNode, OddChargeSite.contact, OddChargeSite.base,
    OddChargeSite.allowance, OddChargeSite.content, OddChargeSite.fibre, orderTriangle] at *
  case exterior =>
    have k : min (q+V) p ≤ j := by simpa using triK.1
    have cpos : 0 ≤ (if 0< a ∧ 0< b ∧ 0< c then (10:ℤ) else 0) := by split <;> omega
    by_cases a₁ : a = 1
    · subst a
      by_cases b₀ : b = 0
      · subst b
        have d : 2*q=0 := dq.2 (by decide)
        have h := exterior1B q j R res j_eq (by omega) d base
        omega
      by_cases c₀ : c = 0
      · subst c
        have d : p=0 := by have := dp.2 (by decide); omega
        have cp₀ : 0≤2*p+V := by simpa using cp
        have h := exterior1C b q p V j R v₀ res j_eq v_eq triC.1 (by omega) dq d cp₀ base
        omega
      have hbc : 0 < (1:ℤ) ∧ 0 < b ∧ 0 < c := by omega
      rw [if_pos hbc]
      have h : 5 ≤ res := by omega
      omega
    by_cases a₃ : a = 3
    · subst a
      by_cases b₀ : b = 0
      · subst b
        have d : 2≤2*q := by have := dq.1; omega
        have cr₀ : 0≤2*r+V := by omega
        have h := exterior3B c q p r V j v₀ res cn rn r_eq v_eq k
          (by simpa using triC.2.2) (by simpa using triC.1) (by omega) d dp.1
          (by simpa using dr) cr₀
        omega
      by_cases c₀ : c = 0
      · subst c
        have d : 2≤2*p := by have := dp.1; omega
        have cp₀ : 0≤2*p+V := by simpa using cp
        have h := exterior3C b q p r V j v₀ res bn rn r_eq v_eq k triC.1
          (by omega) dq.1 d cp₀
        omega
      have hbc : 0 < (3:ℤ) ∧ 0 < b ∧ 0 < c := by omega
      rw [if_pos hbc]
      omega
    clear triK triC dq dp dr cp cr resultant_content
    omega
  case zero =>
    clear triK triC dq dp dr cp cr resultant_content
    omega
  case tangent =>
    obtain ⟨ha | hb, hc⟩ := fibre
    · subst a
      have cp₂ : 2≤2*p+V := by omega
      have d := tangent_charge b c q p r V j v₀ res bn qn hc r_eq v_eq (by simpa using triK.1)
        (by simpa using triC.1) (by omega) (by simpa using dp.1) dr.1 cp₂
      omega
    · subst b
      by_cases ha : a=1
      · subst a
        have d : 2*q=0 := dq.2 (by decide)
        omega
      by_cases h3 : a=3
      · subst a
        have dq' : 2≤2*q := by have := dq.1; omega
        have cr' : 2≤2*r+V := by omega
        have d := tangent_leading3_charge c q p r V j v₀ res hc r_eq v_eq
          (by simpa using triK.1) (by simpa using triC.1) (by omega) dq' cr'
        omega
      by_cases h0 : a=0
      · subst a
        have cp₂ : 2≤2*p+V := by omega
        have d := tangent_charge 0 c q p r V j v₀ res (by decide) qn hc r_eq v_eq
          (by simpa using triK.1) (by simpa using triC.1) (by omega)
          (by simpa using dp.1) (by simpa using dr.1) cp₂
        omega
      clear triK triC dq dp dr cp cr resultant_content
      omega
  case finite =>
    obtain ⟨ha,hb⟩ := fibre
    clear triK triC dq dp dr cp cr
    omega
  case regularTwo =>
    rw [fibre]
    omega
  case exceptionalTwo =>
    obtain ⟨ha,hb⟩ := fibre
    by_cases a₁ : a=1
    · subst a
      have cpn : min 5 c ≤ 2*p+V := by simpa using cp
      have crn : min (b+4) (c+2) ≤ 2*r+V := by simpa using cr
      have h := exception_charge b c q p r V j v₀ res hb (by omega) r_eq v_eq
        (by simpa using triK.1) triC.2.1 triC.1 (by omega) dq.1 dp.1 dr.1 cpn crn
      omega
    clear triK triC dq dp dr cp cr resultant_content
    omega
  case three =>
    rw [fibre]
    omega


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
end UnitOfNativePlaceOddLocal6407
