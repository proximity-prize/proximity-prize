import ProximityPrize.SubmissionLower.TarLift90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L seedEmbedding atX liftPoly)
open K1_14_2_4
variable {n : ℕ} {u : Type*} [Fintype u] {v:u→Fin n→L} {e m g : ℕ}

theorem shifted_mem (F:u→ L[X]) (hf:∀k,(fun a=>(F a).coeff k)∈tspace v e)
    (x:L) (j:ℕ) : (fun a=>(taylor x (F a)).coeff j)∈tspace v e := by
  let k := univ.sup fun a=> (F a).natDegree
  have eq (a:u) : F a = ∑i∈range (k+1), (F a).coeff i • (Polynomial.X : L[X])^i := by
    simp only [←C_mul']
    exact (as_sum_range_C_mul_X_pow' (F a) (Nat.lt_succ_of_le (show (F a).natDegree ≤ k from le_sup (f:=fun a=>(F a).natDegree) (mem_univ a))))
  let A (i:ℕ) : L := (taylor x ((Polynomial.X:L[X])^i)).coeff j
  have eq' : (fun a=>(taylor x (F a)).coeff j) =
      ∑i∈range (k+1), A i • (fun a=>(F a).coeff i) := by
    funext a
    conv => lhs;rw [eq a]
    simp only [map_sum,map_smul,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,A]
    exact sum_congr rfl fun i _=>mul_comm _ _
  rw [eq']
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)

theorem pick_start (F:Fin (g+1)→u→ L[X])
    (hf:∀a,∃k,F k a ≠ 0) : ∃ x:L,∀a,∃k,(taylor x (F k a)).coeff 0 ≠ 0 := by
  choose k h using hf
  let R := ∏a, F (k a) a
  have rn : R≠0:=Finset.prod_ne_zero_iff.mpr fun a _=>h a
  obtain ⟨x,hx⟩:=Infinite.exists_notMem_finset R.roots.toFinset
  have hx : R.eval x≠0:=fun hx' => hx (Multiset.mem_toFinset.mpr ((mem_roots rn).mpr hx'))
  have hh : ∏a,(F (k a) a).eval x≠0:=by rwa [←eval_prod]
  exact ⟨x, fun a=> ⟨k a,by rw [taylor_coeff_zero];exact Finset.prod_ne_zero_iff.mp hh a (mem_univ a)⟩⟩
end Band78A1.Chart90
end

