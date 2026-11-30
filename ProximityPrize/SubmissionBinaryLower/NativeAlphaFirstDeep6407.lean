import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstPayers6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 6600

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem half_lower (offset value : ℤ) :
    offset-(max 0 (-value)+1)/2≤(2*offset+value)/2 := by
  rcases le_total 0 (-value) with h|h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

private theorem odd_scaled_quotient (x : F) {a p q : E}
    (an : a≠0) (qn : q≠0) {v : ℤ}
    (pad : p=0 ∨ v≤ord x p) :
    rationalOdd (a*p/q)=0 ∨ (ord x a+v-ord x q)/2≤ord x (rationalOdd (a*p/q)) := by
  apply alpha_odd_order_regular
  by_cases pz : p=0
  · exact Or.inl (by rw [pz,mul_zero,zero_div])
  rw [ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
  exact Or.inr (by have h := pad.resolve_left pz; omega)

private theorem odd_contact (x : F) (u : E) (h : ℤ)
    (reg : rationalDerivative u=0 ∨ 2*h≤ord x (rationalDerivative u)) :
    rationalOdd u=0 ∨ h≤ord x (rationalOdd u) := by
  by_cases z : rationalOdd u=0
  · exact Or.inl z
  have dn : rationalDerivative u≠0 := pow_ne_zero _ z
  have e := reg.resolve_left dn
  change 2*h≤ord x ((rationalOdd u)^2) at e
  rw [ord_pow x z] at e
  change 2*h≤2*ord x (rationalOdd u) at e
  exact Or.inr (by omega)

theorem alpha_middle_payer_order (x : F) {b p q v M g R gamma P : E}
    (bn : b≠0) (qn : q≠0) (Mn : M≠0) (gn : g≠0) (γn : gamma≠0)
    (Rn : R≠0) (pn : P≠0) (γ0 : ord x gamma=0)
    (bEq : rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
    (e i m : ℤ) (me : ord x M=e)
    (pOrd : p=0 ∨ (m+1)/2+(e-i)≤ord x p)
    (bD : rationalDerivative (b*v)=0 ∨ 2*(e-i)≤ord x (rationalDerivative (b*v))) :
    ord x g-i-ord x R-(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2≤ord x P := by
  let term := gamma*M*R/g*P
  have termN : term≠0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
  let d := (max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2
  have d0 : 0≤d := by unfold d; have h := le_max_left (0:ℤ) (ord x q-(m+1)/2-(ord x b-e)-i); omega
  have left := odd_contact x (b*v) (e-i) bD
  have right := odd_scaled_quotient x bn qn pOrd
  have row : (e-i)-d≤(ord x b+((m+1)/2+(e-i))-ord x q)/2 := by
    have h := half_lower (e-i) (ord x b-e+i+(m+1)/2-ord x q)
    rw [show -(ord x b-e+i+(m+1)/2-ord x q)=ord x q-(m+1)/2-(ord x b-e)-i by ring,
      show 2*(e-i)+(ord x b-e+i+(m+1)/2-ord x q)=ord x b+((m+1)/2+(e-i))-ord x q by ring] at h
    exact h
  have b₁ : rationalOdd (b*v)=0 ∨ (e-i)-d≤ord x (rationalOdd (b*v)) :=
    left.imp_right (by omega)
  have b₂ := right.imp_right (row.trans ·)
  have sum : term=rationalOdd (b*v)+rationalOdd (b*p/q) := by
    have bb : rationalOdd (b*v)=rationalOdd (b*p/q)+term := bEq
    rw [bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have L := general_ord_add_lower x (sum ▸ termN) b₁ b₂
  rw [min_self,←sum] at L
  unfold term at L
  rw [ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
    ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
    ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add,me] at L
  change ord x g-i-ord x R-d≤ord x P
  omega

theorem alpha_leading_payer_order (x : F) {a p q v g R gamma f Q : E}
    (an : a≠0) (qn : q≠0) (gn : g≠0) (γn : gamma≠0) (fn : f≠0)
    (Rn : R≠0) (Qn : Q≠0) (γ0 : ord x gamma=0)
    (aEq : rationalOdd (a*v)=rationalOdd (a*p/q)+gamma*a*R/(f*g)*Q)
    (e i m : ℤ) (shift : i≤e)
    (pOrd : p=0 ∨ (m+1)/2+(e-i)≤ord x p)
    (aD : rationalDerivative (a*v)=0 ∨ 0≤ord x (rationalDerivative (a*v))) :
    ord x f+ord x g-ord x a-ord x R-(max 0 (ord x q-(m+1)/2-ord x a)+1)/2≤ord x Q := by
  let term := gamma*a*R/(f*g)*Q
  have termN : term≠0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn
  let d := (max 0 (ord x q-(m+1)/2-ord x a)+1)/2
  have d0 : 0≤d := by unfold d; have h := le_max_left (0:ℤ) (ord x q-(m+1)/2-ord x a); omega
  have left : rationalOdd (a*v)=0 ∨ -d≤ord x (rationalOdd (a*v)) := by
    have reg : rationalDerivative (a*v)=0 ∨ 2*(0:ℤ)≤ord x (rationalDerivative (a*v)) := by simpa using aD
    exact (odd_contact x (a*v) 0 reg).imp_right (by omega)
  have pi : p=0 ∨ (m+1)/2≤ord x p := pOrd.imp_right (by omega)
  have right := odd_scaled_quotient x an qn pi
  have row : -d≤(ord x a+(m+1)/2-ord x q)/2 := by
    have h := half_lower 0 (ord x a+(m+1)/2-ord x q)
    rw [show -(ord x a+(m+1)/2-ord x q)=ord x q-(m+1)/2-ord x a by ring,
      mul_zero,zero_add,zero_sub] at h
    exact h
  have sum : term=rationalOdd (a*v)+rationalOdd (a*p/q) := by
    have aa : rationalOdd (a*v)=rationalOdd (a*p/q)+term := aEq
    rw [aa,add_comm (rationalOdd (a*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have L := general_ord_add_lower x (sum ▸ termN) left (right.imp_right (row.trans ·))
  rw [min_self,←sum] at L
  unfold term at L
  rw [ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn)) Qn,
    ord_div x (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero fn gn),
    ord_mul x (mul_ne_zero γn an) Rn,ord_mul x γn an,ord_mul x fn gn,γ0,zero_add] at L
  change ord x f+ord x g-ord x a-ord x R-d≤ord x Q
  omega

/-- Both deep-pole payer inequalities for the first discriminant. The
high-node shift is expressed by the effective pole order m. -/
theorem alpha_deep_payer_orders (x : F) {a b p q v M g R gamma f P Q : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (vn : v≠0)
    (mn : M≠0) (gn : g≠0) (γn : gamma≠0) (fn : f≠0) (pn : P≠0) (Qn : Q≠0)
    (γ0 : ord x gamma=0)
    (line : q*v+p=M*a*(gamma*R)^2)
    (bEq : rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
    (aEq : rationalOdd (a*v)=rationalOdd (a*p/q)+gamma*a*R/(f*g)*Q)
    (e i m : ℤ) (me : ord x M=e) (shift : i≤e) (m0 : 0≤m)
    (vOrd : ord x v=e-i-m) (deep : ord x q<m)
    (pOrd : p=0 ∨ (m+1)/2+(e-i)≤ord x p)
    (bD : rationalDerivative (b*v)=0 ∨ 2*(e-i)≤ord x (rationalDerivative (b*v)))
    (aD : rationalDerivative (a*v)=0 ∨ 0≤ord x (rationalDerivative (a*v))) :
    2*ord x R=ord x q-m-i-ord x a ∧
      ord x g-i-ord x R-
        (max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2≤ord x P ∧
      ord x f+ord x g-ord x a-ord x R-
        (max 0 (ord x q-(m+1)/2-ord x a)+1)/2≤ord x Q := by
  have dominates : p=0 ∨ ord x q+ord x v<ord x p := pOrd.imp_right (by rw [vOrd]; omega)
  obtain ⟨Rn,rO⟩ := general_ord_polar x qn vn mn an γn γ0 line dominates
  rw [me,vOrd] at rO
  refine ⟨by omega,?_,?_⟩
  · exact alpha_middle_payer_order x bn qn mn gn γn Rn pn γ0 bEq e i m me pOrd bD
  · exact alpha_leading_payer_order x an qn gn γn fn Rn Qn γ0 aEq e i m shift pOrd aD

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
