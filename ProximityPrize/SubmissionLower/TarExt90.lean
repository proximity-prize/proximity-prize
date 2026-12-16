import ProximityPrize.SubmissionLower.TarEval90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
variable {W : Type*} [Field W] (D:Derivation ℕ W W)


def pd (D:Derivation ℕ W W) : Derivation ℤ W[X] W[X] :=
  let DD:Derivation ℤ W W := Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap D.leibniz
  let T:W[X]→+W[X] := AddMonoidHom.comp
    (PolynomialModule.equivPolynomial (R:=W) (S:=W)).toAddMonoidHom DD.mapCoeffs.toLinearMap.toAddMonoidHom
  Derivation.mk' T.toIntLinearMap (by
    intro x y
    apply Polynomial.ext
    intro i
    change D ((x*y).coeff i)=((x*T y)+(y*T x)).coeff i
    have cl (q:W[X]) (k:ℕ):(T q).coeff k=D (q.coeff k):=rfl
    simp only [coeff_add,coeff_mul,cl,map_sum,D.leibniz,smul_eq_mul,Finset.sum_add_distrib]
    apply congrArg₂ (·+·) rfl
    rw [←Nat.sum_antidiagonal_swap]
    rfl)
theorem pd_coeff (x:W[X]) (j:ℕ):(pd D x).coeff j=D (x.coeff j):=rfl
theorem pd_C (w:W) : pd D (C w)=C (D w):=by
  ext j
  simp [pd_coeff,coeff_C,apply_ite D]
theorem pd_X : pd D Polynomial.X=0:=by
  ext j
  simp [pd_coeff,coeff_X,apply_ite D]
theorem pd_eval (x:W) (dx:D x=1) (P:W[X]) :
    D (P.eval x)=(pd D P).eval x + P.derivative.eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>simp only [map_add,eval_add,a,b];ring
  | monomial n a =>
    induction n with
    | zero =>simp [monomial_zero_left,pd_C]
    | succ i ih =>
      rw [←monomial_mul_X]
      simp only [eval_mul,eval_X,D.leibniz,dx,ih,(pd D).leibniz,pd_X,
        smul_eq_mul,eval_add,eval_zero,derivative_mul,derivative_X,eval_one]
      ring

theorem stationary_eq [CharP W K1.p] (x:W) (dx:D x=1) (P:W[X])
    (dp:pd D P=0) (sm:P.natDegree<K1.p) (ev:P.eval x=0) : P=0:=by
  by_cases z:P.natDegree=0
  · obtain ⟨c,rfl⟩:=natDegree_eq_zero.mp z
    rw [eval_C] at ev;subst c;simp
  have hd : P.derivative.eval x=0:=by
    have e:=pd_eval D x dx P
    rw [ev,map_zero,dp,eval_zero,zero_add] at e
    exact e.symm
  have de : pd D P.derivative=0:=by
    ext i
    have d0:D (P.coeff (i+1))=0:=by
      rw [←pd_coeff,dp]
      rfl
    simp [pd_coeff,coeff_derivative,D.leibniz,d0]
  have drop:=natDegree_derivative_lt z
  have ih:=stationary_eq x dx P.derivative de (drop.trans sm) hd
  let k:=P.natDegree
  have kp:0<k:=Nat.pos_of_ne_zero z
  have d0:=congrArg (fun p:W[X]=>p.coeff (k-1)) ih
  change P.derivative.coeff _ = (0:W[X]).coeff _ at d0
  rw [coeff_derivative,Nat.sub_add_cancel kp,coeff_zero,←Nat.cast_succ,show (k-1).succ=k by omega] at d0
  have kn:(k:W)≠0:=fun e=> (not_le_of_gt sm) (Nat.le_of_dvd kp ((CharP.cast_eq_zero_iff W K1.p _).mp e))
  exact False.elim ((mul_ne_zero (show P.coeff k≠0 from leadingCoeff_ne_zero.mpr
    (by intro h;apply z;rw [h,natDegree_zero])) kn) d0)
termination_by P.natDegree

def flow (x y:W) (d:ℕ) : W[X] :=
  ∑ i∈range (d+1), C ((i.factorial:W)⁻¹*(D:W→W)^[i] y)*
    (Polynomial.X-C x)^i

theorem flow_at (x y:W) (d:ℕ) : (flow D x y d).eval x=y:=by
  rw [flow,eval_finsetSum,sum_eq_single 0]
  · simp
  · intro j _ h
    simp [zero_pow h]
  · simp

theorem flow_deg (x y:W) (d:ℕ) : (flow D x y d).natDegree ≤ d:=by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact natDegree_mul_le.trans (by
    rw [natDegree_C,natDegree_pow,natDegree_X_sub_C]
    have := mem_range.mp hi
    omega)

end TarDX

end Band78A1.Chart90
end

