import ProximityPrize.SubmissionLower.TarFlow90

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

theorem power_transport [CharP W K1.p] {g r d:ℕ} (hg:0<g) (ds:d<K1.p) (dg:r+g*d<K1.p)
    (x y:W) (dx:D x=1) (last:(D:W→W)^[d+1] y=0)
    (q:Fin (g+1)→ℕ→W) (sr:0<r)
    (sd:∀k i,D (q k i)=0)
    (rel:(∑ k:Fin (g+1),(∑i∈range r,q k i*x^i)*y^k.val)=0) :
    (∑k:Fin (g+1),q k 0*((flow D x y d).eval 0)^k.val) = 0:=by
  let G:=flow D x y d
  let M (k:Fin (g+1)):=∑i∈range r,C (q k i)*Polynomial.X^i
  let Z0:=∑ k,M k*G^k.val
  have sm : Z0.natDegree<K1.p:=by
    suffices Z0.natDegree≤r+g*d from this.trans_lt dg
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X_pow,zero_add]
      exact (mem_range.mp hi).le
    · rw [natDegree_pow]
      exact Nat.mul_le_mul (by omega) (flow_deg D x y d)
  have st : pd D Z0=0:=by
    have d0:pd D G=0:=flow_const D x y d dx ds last
    simp only [Z0,M,map_sum,(pd D).leibniz,(pd D).leibniz_pow,pd_X,pd_C,sd,
      d0,map_zero,smul_zero,add_zero,sum_const_zero]
  have rz : Z0.eval x=0:=by
    simp only [Z0,M,G,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,flow_at];exact rel
  have hn := stationary_eq D x dx Z0 st sm rz
  have mz(k:Fin (g+1)):(M k).eval 0 = q k 0 :=by
    unfold M
    rw [eval_finsetSum,sum_eq_single 0]
    · simp
    · intro i _ h;simp [zero_pow h]
    · simp [sr]
  have w:=congrArg (fun P:W[X]=>P.eval 0) hn
  simpa only [Z0,eval_finsetSum,eval_mul,mz,eval_pow,eval_zero] using w
end TarDX

end Band78A1.Chart90
end

