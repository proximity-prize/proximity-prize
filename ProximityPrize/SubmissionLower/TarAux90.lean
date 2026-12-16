import ProximityPrize.SubmissionLower.TarShift90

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

theorem compressed {d r:ℕ} (v:u→Fin n→ L)
    (F:Fin (g+1)→u→ L[X]) (hf:∀k j,(fun a=>(F k a).coeff j)∈tspace v 1)
    (f0:∀a,∃k,F k a ≠ 0)
    (S:u→ L[X]) (sdeg:∀a,(S a).natDegree≤d)
    (sr:∀a,(∑ k:Fin (g+1), F k a * (S a)^k.val)=0)
    [Nonempty u] (hu:Fintype.card u<2^192) (r0:0<r) (b:2*(g*d)*(g+1)<r+g*d) :
    ∃ c : Fin (g+1)→u→ L[X], (∀k i,(fun a=>(c k a).coeff i)∈tspace v 192) ∧
      (∀k a,(c k a).natDegree<r) ∧
      (∃k a,c k a≠0) ∧
      (∀a,(∑ k:Fin (g+1),c k a*(S a)^k.val)=0) := by
  obtain ⟨x,hx⟩:=pick_start F f0
  obtain ⟨c,cm,⟨k,i,a,ir,ci⟩,cr⟩:=aux_cut v (fun k a=>taylor x (F k a))
    (fun k=>shifted_mem (F k) (hf k) x) hx (fun a=>taylor x (S a))
    (fun a => (natDegree_taylor _ _).le.trans (sdeg a))
    (fun a => by simpa only [map_sum,taylor_mul,taylor_pow,map_zero] using congrArg (taylor x) (sr a))
    hu r0 b
  let P (k:Fin (g+1)) (a:u) := build r (fun i=>c k i a)
  refine ⟨fun k a=> taylor (-x) (P k a),?_,?_,⟨k,a,?_⟩,?_⟩
  · intro l
    apply shifted_mem
    intro j
    simp only [P,build_coeff]
    by_cases h : j<r
    · simp only [if_pos h];exact cm l j
    · simp only [if_neg h];exact Submodule.zero_mem _
  · intro l a
    rw [natDegree_taylor]
    exact lt_of_le_of_lt (build_lt r0 _) (by omega)
  · intro e
    have e' := congrArg (taylor x) e
    rw [taylor_taylor, add_neg_cancel,taylor_zero,map_zero] at e'
    apply ci
    have ez := congrArg (fun p:L[X] => p.coeff i) e'
    simpa only [P,build_coeff,ir,if_true, coeff_zero] using ez
  intro a
  simpa only [map_sum,taylor_mul,taylor_pow,map_zero,taylor_taylor,neg_add_cancel,taylor_zero,P]
    using congrArg (taylor (-x)) (cr a)

end Band78A1.Chart90
end

