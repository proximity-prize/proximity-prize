import ProximityPrize.SubmissionBinaryLower.TerminalCycleSplit6438
import ProximityPrize.SubmissionBinaryLower.TerminalCycleDomain6438
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator B6438Cycle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
variable {K I L : Type*} [Field K] [CharP K 2] [Field L] [Fintype I]

theorem overlap_generic (d : I ↪ K) (jK : K →+* L)
    (card : Fintype.card I=2097152) (M : K[X])
    (deg : M.natDegree=2097152) (lin : ∀ i : ℕ, M.coeff i ≠ 0 → ∃ j : ℕ, i=2^j)
    (period : ∀ i, d i^(2^64 : ℕ)=d i)
    (root : ∀ i, M.eval (d i)=0)
    (root_from : ∀ x : L, (M.map jK).eval x=0 → ∃ i : I, x=jK (d i))
    (J Y₂ : K[X]) (b γ : K)
    (bn : b ≠ 0) (gn : γ ≠ 0) (dy : Y₂.natDegree=1024)
    (src : M * C b = C γ * Y₂ + J^2048)
    (given : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512) :
    ∃ Q : K[X], Q≠0 ∧ Q.natDegree ≤ 256 ∧
      ∀ x : L, (J.map jK).eval x=0 → (Y₂.map jK).eval x=0 → (Q.map jK).eval x=0 := by
  obtain ⟨sj,sy⟩ := split_shape J Y₂ M lin b γ gn dy src
  obtain ⟨c,pn,dp⟩ := given
  have cn : c≠0 := by
    intro z
    rw [z,map_zero,zero_mul,sub_zero] at dp
    have d := natDegree_add_le (C γ * Y₂) (J^2048)
    rw [← src,natDegree_mul_C bn,deg,natDegree_pow,natDegree_C_mul gn,dy] at d
    omega
  have loc (i : I) : (J.eval (d i))^2048 +
      γ * Y₂.eval (d i) = 0 := by
    have t := congrArg (fun p : K[X] => p.eval (d i)) src
    rw [eval_mul,root,zero_mul,eval_add,eval_mul,eval_C,eval_pow] at t
    rw [add_comm]
    exact t.symm
  obtain ⟨Q,qn,dq,qz⟩ := B6438Cycle.cut J Y₂ d
    card period sj sy dy c γ cn pn dp loc
  refine ⟨Q,qn,dq,?_⟩
  intro x jz yz
  have mx := congrArg (fun p : K[X] => (p.map jK).eval x) src
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_C,
    eval_mul,eval_add,eval_pow,eval_C,jz,yz,mul_zero,
    zero_pow (by decide : (2048:ℕ)≠0),add_zero] at mx
  have nz : jK b ≠ 0 := (map_ne_zero_iff jK (jK).injective).mpr bn
  obtain ⟨i,rfl⟩ := root_from x ((mul_eq_zero.mp mx).resolve_right nz)
  rw [eval_map_apply] at jz yz ⊢
  rw [qz i ((_root_.map_eq_zero_iff jK (jK).injective).mp jz)
    ((_root_.map_eq_zero_iff jK (jK).injective).mp yz),map_zero]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
