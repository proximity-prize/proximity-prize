import ProximityPrize.SubmissionBinaryLower.TerminalCycle6438

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6600

namespace ProximityPrize.SubmissionBinaryLower.B6438Cycle
open Polynomial Module
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I]

theorem independent (d : I ↪ K) (card : Fintype.card I = 2097152) (P : K[X])
    (deg : P.natDegree=512) :
    LinearIndependent K (fun n : Fin 9 => (fun i => P.eval (d i)) ^ (2 ^ n.val : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf m
  let R (n : Fin 9) := C (f n) * P ^ (2 ^ n.val : ℕ)
  let Q := ∑ n, R n
  have zero : Q=0 := by
    by_contra nz
    have incl : Finset.univ.map d ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots nz]
      have h := congrFun hf i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply] at h
      simpa only [Q, R, IsRoot, eval_finsetSum, eval_mul, eval_C, eval_pow] using h
    have degQ : Q.natDegree ≤ 131072 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      unfold R
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_pow, deg]
      have ht : 2^i.val ≤ (256:ℕ) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i.val ≤ 8)
      omega
    have n := (Finset.card_le_card incl).trans
      (Q.roots.toFinset_card_le.trans ((card_roots' Q).trans degQ))
    rw [Finset.card_map, Finset.card_univ, card] at n
    omega
  by_contra hm
  let S := Finset.univ.filter (fun j => f j ≠ 0)
  have nonempty : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  let j := S.max' nonempty
  have hj : f j ≠ 0 := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  have h := congrArg (fun T : K[X] => T.coeff ((2^j.val)*512)) zero
  simp only [Q,R,finsetSum_coeff,coeff_C_mul,coeff_zero] at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at h
  · have pn : P ≠ 0 := fun h => by rw [h,natDegree_zero] at deg; omega
    have dj : (P ^ (2^j.val : ℕ)).natDegree = (2^j.val)*512 := by rw [natDegree_pow,deg]
    rw [← dj] at h
    exact (mul_ne_zero hj (leadingCoeff_ne_zero.mpr (pow_ne_zero _ pn))) h
  · intro l _ ne
    by_cases fl : f l = 0
    · rw [fl,zero_mul]
    have lt : l < j := lt_of_le_of_ne (Finset.le_max' S l (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fl⟩)) ne
    have hlt : (P ^ (2^l.val : ℕ)).natDegree < (2^j.val)*512 := by
      rw [natDegree_pow,deg]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) lt) (by decide)
    rw [coeff_eq_zero_of_natDegree_lt hlt,mul_zero]

end ProximityPrize.SubmissionBinaryLower.B6438Cycle
