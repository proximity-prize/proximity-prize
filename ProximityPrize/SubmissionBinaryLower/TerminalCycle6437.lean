import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial Module B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem ten_powers (W : K[X]) (d : W.natDegree = 512) :
    let s : I → K := fun i => W.eval (BinaryIRSProfile.domain i)
    LinearIndependent K (fun j : Fin 10 => s^(2^(j:ℕ))) := by
  intro s
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let P : K[X] := ∑ k : Fin 10, C (c k) * Polynomial.X^(2^(k:ℕ))
  have deg : P.natDegree ≤ 512 := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro i _
    have lo : 2^(i:ℕ) ≤ 512 := by
      exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show (i:ℕ)≤9 by omega)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,natDegree_X,mul_one]; exact lo)
  have van : P.comp W = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ BinaryIRSProfile.domain.injective
    · intro i
      have z := congrFun hc i
      rw [eval_comp]
      simpa only [P,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,Finset.sum_apply,
        Pi.smul_apply,Pi.pow_apply,smul_eq_mul,Pi.zero_apply,s] using z
    · rw [natDegree_comp,d,BinaryIRSProfile.card_index]
      omega
  have pn : P = 0 := by
    have h := congrArg natDegree van
    rw [natDegree_comp,d,natDegree_zero] at h
    obtain ⟨b,hb⟩ := natDegree_eq_zero.mp (show P.natDegree=0 by omega)
    rw [← hb,C_comp] at van
    exact hb.symm.trans van
  have h := congrArg (fun p : K[X] => p.coeff (2^(j:ℕ))) pn
  simp only [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro i _ ni
    have ne : 2^(j:ℕ) ≠ 2^(i:ℕ) := fun z =>
      ni (Fin.ext ((Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) z).symm)
    rw [ite_eq_right ne,mul_zero]
  · simp

private theorem dim_cycle {I₁ K₁ : Type} [Fintype I₁] [Field K₁] [CharP K₁ 2]
    (s : I₁ → K₁) (u v w d : K₁)
    (qu : ∀ i, (s i)^4096 = u*(s i)^2048 + v*(s i)^2 + w*s i)
    (fix : ∀ i, (s i)^(2^64) = s i + d) :
    ¬ LinearIndependent K₁ (fun j : Fin 10 => s^(2^(j:ℕ))) := by
  classical
  let t (n : ℕ) := s^(2^(11*n))
  let F : Finset (I₁ → K₁) := {1, s, s^2, s^4, t 1, t 2, t 3, t 4, t 5}
  let L := Submodule.span K₁ (F : Set (I₁ → K₁))
  have one : (1:I₁ → K₁) ∈ L := Submodule.subset_span (by simp [F])
  have hs : s ∈ L := Submodule.subset_span (by simp [F])
  have hs2 : s^2 ∈ L := Submodule.subset_span (by simp [F])
  have hs4 : s^4 ∈ L := Submodule.subset_span (by simp [F])
  have ht6 : t 6 = s^4 + d^4 • (1:I₁ → K₁) := by
    funext i
    simp only [t,Pi.add_apply,Pi.pow_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    rw [show 11*6=64+2 from rfl,pow_add, pow_mul,fix,add_pow_char_pow]
    rfl
  have ht (n : ℕ) (hn : n ≤ 6) : t n ∈ L := by
    interval_cases n
    · simpa [t] using hs
    · exact Submodule.subset_span (by simp [F])
    · exact Submodule.subset_span (by simp [F])
    · exact Submodule.subset_span (by simp [F])
    · exact Submodule.subset_span (by simp [F])
    · exact Submodule.subset_span (by simp [F])
    · rw [ht6]; exact L.add_mem hs4 (L.smul_mem _ one)
  have ht2 (n : ℕ) (hn : n ≤ 6) : t n ^ 2 ∈ L := by
    induction n with
    | zero => simpa [t] using hs2
    | succ n ih =>
      let q := (2:ℕ)^(11*n)
      have rel : t (n+1)^2 = u^q • t (n+1) + v^q • t n^2 + w^q • t n := by
        funext i
        have hn1 : 2^(11*(n+1)) = 2048*q := by
          rw [Nat.mul_succ,add_comm,pow_add]
          rfl
        have r := congrArg (fun a : K₁ => a^q) (qu i)
        change ((s i)^4096)^q = (u*(s i)^2048 + v*(s i)^2 + w*s i)^q at r
        rw [show 4096=2048*2 from rfl,pow_mul,show q=(2:ℕ)^(11*n) from rfl,
          add_pow_char_pow,add_pow_char_pow,mul_pow,mul_pow,mul_pow] at r
        simp only [t,Pi.smul_apply,Pi.pow_apply,Pi.add_apply,smul_eq_mul,hn1]
        have sw (x : K₁) (a b : ℕ) : (x^a)^b=(x^b)^a := by rw [←pow_mul,←pow_mul,mul_comm]
        rw [pow_mul (s i) 2048 q, sw ((s i)^2048) q 2, sw (s i) (2^(11*n)) 2]
        exact r
      rw [rel]
      exact L.add_mem (L.add_mem (L.smul_mem _ (ht _ hn)) (L.smul_mem _ (ih (by omega))))
        (L.smul_mem _ (ht _ (by omega)))
  have add2 (a b : I₁ → K₁) : (a+b)^2 = a^2 + b^2 := by
    funext i
    simp only [Pi.pow_apply,Pi.add_apply,CharTwo.add_sq]
  have hs8 : (s^4)^2 ∈ L := by
    have h := ht2 6 le_rfl
    rw [ht6,add2,smul_pow,one_pow] at h
    exact (L.add_mem_iff_left (L.smul_mem _ one)).mp h
  have closed (x : I₁ → K₁) (hx : x ∈ L) : x^2 ∈ L := by
    refine Submodule.span_induction (p := fun y _ => y^2 ∈ L) ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Finset.mem_coe,F,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simpa using one
      · exact hs2
      · rw [← pow_mul]; exact hs4
      · exact hs8
      · exact ht2 1 (by decide)
      · exact ht2 2 (by decide)
      · exact ht2 3 (by decide)
      · exact ht2 4 (by decide)
      · exact ht2 5 (by decide)
    · simp
    · intro a b _ _ ha hb
      rw [add2]
      exact L.add_mem ha hb
    · intro a y _ hy
      rw [smul_pow]
      exact L.smul_mem _ hy
  have mem (n : ℕ) : s^(2^n) ∈ L := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [pow_succ,pow_mul]
      exact closed _ ih
  intro li
  have sub : Submodule.span K₁ (Set.range (fun j : Fin 10 => s^(2^(j:ℕ)))) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem _
  have h := Submodule.finrank_mono sub
  rw [finrank_span_eq_card li,Fintype.card_fin] at h
  have upper : finrank K₁ L ≤ F.card := by
    simpa only [Finset.toFinset_coe] using finrank_span_le_card (R:=K₁) (F : Set (I₁ → K₁))
  have cnt : F.card ≤ 9 := by
    unfold F
    repeat' refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    simp
  omega

theorem terminal_cycle6437 (W : K[X]) (d : W.natDegree = 512)
    (u v w δ : K)
    (qu : ∀ i, let s := W.eval (BinaryIRSProfile.domain i); s^4096 = u*s^2048 + v*s^2 + w*s)
    (fix : ∀ i, (W.eval (BinaryIRSProfile.domain i))^(2^64) = W.eval (BinaryIRSProfile.domain i) + δ) :
    False := dim_cycle _ u v w δ qu fix (ten_powers W d)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
