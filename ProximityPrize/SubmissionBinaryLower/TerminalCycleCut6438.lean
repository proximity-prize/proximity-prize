import ProximityPrize.SubmissionBinaryLower.TerminalCycleShape6438

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6438Cycle
open Polynomial
open scoped BigOperators
variable {K I : Type*} [Field K] [CharP K 2] [Fintype I]

private theorem isolate (a b c d t x y : K) (an : a ≠ 0)
    (h : a*y^2+b*y+t*(c*x^2+d*x)=0) :
    y^2 = (-b/a)*y + (-(t*c)/a)*x^2 + (-(t*d)/a)*x := by
  field_simp
  linear_combination h

theorem cut (J Y₂ : K[X]) (d : I ↪ K) (card : Fintype.card I = 2097152)
    (period : ∀ i, d i ^ (2 ^ 64 : ℕ) = d i)
    (sJ : Shape J) (sY : Shape Y₂) (dy : Y₂.natDegree=1024)
    (c γ : K) (cn : c ≠ 0) (pn : J - C c * Y₂ ≠ 0)
    (dp : (J - C c * Y₂).natDegree ≤ 512)
    (loc : ∀ i, (J.eval (d i))^2048 + γ * Y₂.eval (d i) = 0) :
    ∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
      ∀ i, J.eval (d i)=0 → Y₂.eval (d i)=0 → Q.eval (d i)=0 := by
  classical
  by_contra! h
  let P := J - C c * Y₂
  have shape : Shape P := shape_sub sJ sY
  have kill (Q : K[X]) (dq : Q.natDegree ≤ 256)
      (z : ∀ i, P.eval (d i)=0 → Y₂.eval (d i)=0 → Q.eval (d i)=0) : Q=0 := by
    by_contra qn
    obtain ⟨i,ji,yi,qi⟩ := h Q qn dq
    apply qi
    exact z i (by simp [P,ji,yi]) yi
  obtain ⟨de,a,b,an,yform⟩ := reduce shape sY dp pn dy (by
    intro Q dq z
    exact kill Q dq (fun i => z (d i)))
  let F := iterateFrobenius K 2 64
  have fx (i : I) : F (d i)=d i := period i
  have fe (i : I) : (P.map F).eval (d i) = (P.eval (d i))^(2^64 : ℕ) := by
    have e := eval_map_apply (p:=P) F (d i)
    rw [fx] at e
    exact e
  have df : (P.map F).natDegree=512 := (natDegree_map_eq_of_injective F.injective P).trans de
  obtain ⟨r,dr,rn⟩ := cancel (n:=8) _ _ (shape_twist F shape) shape df.le de
  have twist := kill _ dr (by
    intro i pi _
    rw [eval_sub,eval_mul,fe,pi,zero_pow (by decide : (2^64:ℕ)≠0),mul_zero,sub_zero])
  have rel (i : I) : (P.eval (d i))^(2^64 : ℕ) = r * P.eval (d i) := by
    rw [← fe,sub_eq_zero.mp twist,eval_mul,eval_C]
  let u : I → K := fun i => P.eval (d i)
  let A := (c*a)^2048
  let B := (1+c*b)^2048
  have na : A ≠ 0 := pow_ne_zero _ (mul_ne_zero cn an)
  refine closes u (-B/A) (-(γ*a)/A) (-(γ*b)/A) r (rn df) ?_ rel (independent d card P de)
  intro i
  have sy : Y₂.eval (d i)=a*(u i)^2+b*u i := by
    conv_lhs => rw [yform]
    simp only [eval_add,eval_mul,eval_pow,eval_C,u]
  have sj : J.eval (d i)=(c*a)*(u i)^2+(1+c*b)*u i := by
    have t : J.eval (d i)=u i+c*Y₂.eval (d i) := by
      unfold u P
      rw [eval_sub,eval_mul,eval_C,sub_add_cancel]
    rw [t,sy]
    ring
  have li := loc i
  rw [sj,sy,show (2048:ℕ)=2^11 from rfl,add_pow_char_pow,mul_pow (c*a),mul_pow (1+c*b),
    pow_right_comm (u i) 2 (2^11)] at li
  change A * (u i ^ 2048) ^ 2 + B * u i ^ 2048 + γ * (a * u i ^ 2 + b * u i) = 0 at li
  exact isolate A B a b γ (u i) (u i ^ 2048) na li

end ProximityPrize.SubmissionBinaryLower.B6438Cycle
