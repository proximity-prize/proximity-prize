import ProximityPrize.SubmissionLower.HigherCurve
import ProximityPrize.SubmissionLower.Local

/-! The pth iterate of each constant-coefficient directional derivative
vanishes on the polynomial ring in characteristic p. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6977.HigherDetect Koala6977.Shadow
open MvPolynomial
noncomputable section
variable {K:Type*} [Field K] {p:ℕ}
local notation "R" => MvPolynomial (Fin 4) K

theorem dir_mul (a:Fin 4 → K) (f g:R) :
    dir a (f*g)=dir a f*g+f*dir a g:=by
  change (∑ i,a i • pderiv i (f*g))=_
  simp only [dir,pderiv_mul,smul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    mul_smul_comm,smul_mul_assoc]
theorem dir_X (a:Fin 4 → K) (j:Fin 4) : dir a (X j) = C (a j):=by
  simp [dir,pderiv_X,smul_eq_C_mul,Pi.single_apply,ite_mul,mul_ite]
theorem iter_mul (a:Fin 4 → K) (i:Fin 4) (f:R) (n:ℕ):
    (dir a)^[n] (f*X i)=(dir a)^[n] f*X i+(n:R)*C (a i)*(dir a)^[n-1] f:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.succ_sub_one]
    rw [show (dir a) = (direction a:R → R) from rfl, map_add]
    change dir a ((dir a)^[n] f*X i) + dir a ((n:R)*C (a i)*(dir a)^[n-1] f) = _
    rw [dir_mul,dir_mul,dir_X]
    have hn:dir a ((n:R)*C (a i))=0:=by
      rw [← map_natCast (C:K→+*R),← C_mul]
      simp [dir]
    rw [hn,zero_mul,zero_add]
    change _ = (dir a)^[n+1] f*X i+((n+1:ℕ):R)*C (a i)*(dir a)^[n] f
    cases n with
    | zero => simp [Function.iterate_succ_apply',mul_comm]
    | succ n =>
      rw [Nat.succ_sub_one,←Function.iterate_succ_apply' (dir a) n,
        Function.iterate_succ_apply' (dir a) (n.succ)]
      push_cast
      ring

theorem dir_nil (p:ℕ) [CharP K p] (hp:0<p) (a:Fin 4 → K) (f:R):
    (dir a)^[p] f=0:=by
  induction f using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨q,hq⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hq,Function.iterate_succ_apply,show dir a (C x)=0 by simp [dir]]
    exact Function.iterate_fixed (show dir a 0=0 by simp [dir]) _
  | add x y hx hy =>
    have H (n:ℕ):(dir a)^[n] (x+y)=(dir a)^[n] x+(dir a)^[n] y:=by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih]; exact map_add (direction a) _ _
    rw [H,hx,hy,zero_add]
  | mul_X x i hx =>
    rw [iter_mul,hx,←map_natCast (C:K→+*R),CharP.cast_eq_zero K p,map_zero]
    simp
end
end Fro95
