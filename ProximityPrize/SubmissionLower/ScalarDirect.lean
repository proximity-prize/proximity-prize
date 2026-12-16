import ProximityPrize.SubmissionLower.ScalarRecover
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Koala6978.ScalarRecover
noncomputable section
open i4 MvPolynomial Finset
abbrev agreement : ℕ := 179516
theorem ok : aRk agreement := ⟨by decide, by decide, by decide, by decide⟩

def common (T : Finset (Polynomial K)) (w : Node → K) : Finset Node := by
  classical
  exact univ.filter fun i => ∀ f ∈ T, f.eval (node i) = w i

theorem direct {w : Node → K} {T : Finset (Polynomial K)}
    (ht : (T : Set (Polynomial K)) ⊆ close agreement w)
    (hs : (common T w).card ≤ spare) {P : Ideal jo} (hp : P.IsPrime)
    (hd : (affineHilbertPolynomial P).natDegree = 2)
    (hpts : ∀ f ∈ T, Gp f ∈ zeroLocus nU P) :
    (T.card : ℚ) ≤ 3 * affineDegree P := by
  classical
  let z := affineDegree P
  have hz : 0 ≤ z := affineDegree_nonneg P
  by_contra! hbad
  change 3 * z < (T.card : ℚ) at hbad
  let hit (i : Node) (f : Polynomial K) : ℚ := if f.eval (node i) = w i then 1 else 0
  have hlo (f : Polynomial K) (hf : f ∈ T) : (179516 : ℚ) ≤ ∑ i, hit i f := by
    simp only [hit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (ht hf).2
  have hhi (i : Node) : (∑ f ∈ T, hit i f) ≤
      2*z + if i ∈ common T w then (T.card : ℚ) - 2*z else 0 := by
    simp only [hit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    by_cases hi : i ∈ common T w
    · rw [ite_eq_left hi,add_sub_cancel]
      exact_mod_cast Finset.card_filter_le ..
    rw [ite_eq_right hi,add_zero]
    simp only [common,mem_filter,mem_univ,true_and] at hi
    push Not at hi
    exact bv5 ht hp hpts (node i) (w i) hi (c:=2) (by decide)
      (fun _ hV _ hQ hdim hpts' =>
        (aTZ (fun _ hf => ht (hV hf)) ok hQ (by omega) hpts').2)
  have h := Finset.sum_le_sum hlo
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at h
  have h' := h.trans (Finset.sum_le_sum fun i _ => hhi i)
  rw [Finset.sum_add_distrib,Finset.sum_const,card_univ,
      ProximityPrize.Benchmark.IRSProfile.card_index,← Finset.sum_filter,
      Finset.filter_mem_eq_inter,univ_inter,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at h'
  have hmul := mul_le_mul_of_nonneg_right (show ((common T w).card : ℚ) ≤ 14072 by
    exact_mod_cast hs) (show (0 : ℚ) ≤ T.card - 2*z by linarith)
  change (T.card : ℚ) * 179516 ≤ 262144 * (2*z) + (common T w).card * ((T.card : ℚ) - 2*z) at h'
  linarith
end
end Koala6978.ScalarRecover
