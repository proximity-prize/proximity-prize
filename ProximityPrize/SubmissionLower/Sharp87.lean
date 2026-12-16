import ProximityPrize.SubmissionLower.Curve87
/-! Charged elimination in the top jet. The determinant estimate is
the Fast076 Sylvester weight calculation over the rational function field. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4
open scoped Polynomial BigOperators

open MvPolynomial
open Elim (sd asPoly res)
private theorem resultant_weight {r : ℕ} (w : Fin r → ℕ) (a : ℕ)
    (P Q : Polynomial (MvPolynomial (Fin r) GenericX)) (m n B D : ℕ)
    (hP : ∀ i ≤ m, (P.coeff i).weightedTotalDegree w + a * i ≤ B)
    (hQ : ∀ i ≤ n, (Q.coeff i).weightedTotalDegree w + a * i ≤ D) :
    (P.resultant Q m n).weightedTotalDegree w + a * (m * n) ≤ n * B + m * D := by
  classical
  let M := Polynomial.sylvester P Q m n
  let W : Fin (m + n) → ℕ :=
    Fin.addCases (fun j : Fin m => D + a * j.val) (fun j : Fin n => B + a * j.val)
  have hentry (σ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n))
      (hne : M (σ i) i ≠ 0) :
      (M (σ i) i).weightedTotalDegree w + a * (σ i).val ≤ W i := by
    cases i using Fin.addCases with
    | left j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hj : j.val ≤ (σ (j.castAdd n)).val := h.1
        have hh := hQ ((σ (j.castAdd n)).val - j.val) (by have := h.2; omega)
        simp only [W, Fin.addCases_left]
        have hid : a * ((σ (j.castAdd n)).val - j.val) + a * j.val =
            a * (σ (j.castAdd n)).val := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]
        omega
      · exact absurd rfl hne
    | right j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hj : j.val ≤ (σ (j.natAdd m)).val := h.1
        have hh := hP ((σ (j.natAdd m)).val - j.val) (by have := h.2; omega)
        simp only [W, Fin.addCases_right]
        have hid : a * ((σ (j.natAdd m)).val - j.val) + a * j.val =
            a * (σ (j.natAdd m)).val := by rw [← Nat.mul_add, Nat.sub_add_cancel hj]
        omega
      · exact absurd rfl hne
  let S := (∑ j : Fin m, a * j.val) + ∑ j : Fin n, a * j.val
  have hW : ∑ i, W i = m * D + n * B + S := by
    simp only [W, S, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum : ∑ i : Fin (m + n), a * i.val = a * (m * n) + S := by
    simp only [S, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, Nat.mul_add,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hbase : a * (m * n) ≤ n * B := by
    rw [show a * (m * n) = n * (a * m) by ring]
    exact Nat.mul_le_mul_left n ((Nat.le_add_left _ _).trans (hP m le_rfl))
  have hterm (σ : Equiv.Perm (Fin (m + n))) :
      (∏ i, M (σ i) i).weightedTotalDegree w ≤ n * B + m * D - a * (m * n) := by
    by_cases hz : ∃ i, M (σ i) i = 0
    · obtain ⟨i, hi⟩ := hz
      have hp : (∏ j, M (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hp, weightedTotalDegree_zero]
      exact Nat.zero_le _
    · simp only [not_exists] at hz
      rw [weightedTotalDegree_prod _ _ _ (fun i _ => hz i)]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hentry σ i (hz i))
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => a * i.val), hW, hsum] at h
      omega
  have hdet : M.det.weightedTotalDegree w ≤ n * B + m * D - a * (m * n) := by
    rw [Matrix.det_apply]
    refine AddMonoidAlgebra.supDegree_sum_le.trans (Finset.sup_le fun σ _ => ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]
      exact hterm σ
    · have hsign : Equiv.Perm.sign σ • (∏ i, M (σ i) i) = -(∏ i, M (σ i) i) := by
        simp [hs]
      rw [hsign, AddMonoidAlgebra.supDegree_neg]
      exact hterm σ
  change M.det.weightedTotalDegree w + a * (m * n) ≤ _
  omega

theorem coeff_iv (f:GenericRow) (k:ℕ) (hk:k ≤ sd f) :
    ((asPoly f).coeff k).weightedTotalDegree Fin.val + 3*k ≤ f.weightedTotalDegree iv := by
  classical
  have hc (j:ℕ) (hj:(asPoly f).coeff j ≠ 0) :
      ((asPoly f).coeff j).weightedTotalDegree Fin.val + 3*j ≤ f.weightedTotalDegree iv := by
    obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup
      _ (support_nonempty.mpr hj) (fun m => m.weight (Fin.val : Fin 3 → ℕ))
    rw [weightedTotalDegree,hmax]
    have hs : m.optionElim j ∈ f.support := by
      rw [mem_support_iff] at hm ⊢
      simpa only [asPoly,optionEquivLeft_coeff_coeff] using hm
    have h := le_weightedTotalDegree iv hs
    unfold iv at h
    rw [Finsupp.weight_optionElim] at h
    unfold iv
    simpa only [Nat.add_comm,Nat.mul_comm] using h
  by_cases hz : (asPoly f).coeff k = 0
  · rw [hz,weightedTotalDegree_zero,bot_eq_zero,zero_add]
    by_cases hn : asPoly f = 0
    · have hsize : (asPoly f).natDegree = sd f := by simp [asPoly,sd]
      rw [← hsize,hn,Polynomial.natDegree_zero] at hk;omega
    have hl := hc _ (Polynomial.leadingCoeff_ne_zero.mpr hn)
    have hsize : (asPoly f).natDegree = sd f := by simp [asPoly,sd]
    omega
  · exact hc _ hz

theorem iv_top (f:GenericRow) : 3*sd f ≤ f.weightedTotalDegree iv :=
  (Nat.le_add_left _ _).trans (coeff_iv f _ le_rfl)

theorem index_bound {f g:GenericRow} (hf:f.weightedTotalDegree iv ≤ 12)
    (hg:g.weightedTotalDegree iv ≤ 40) (hg':sd g ≤ 8)
    (tiny: f.weightedTotalDegree iv ≤ 11 ∨ g.weightedTotalDegree iv ≤ 25 ∧ sd g ≤ 5) :
    (res f g).weightedTotalDegree Fin.val ≤ 136 := by
  have ht:=iv_top f
  rcases tiny with hj|⟨hj,hk⟩
  · have hv:=resultant_weight Fin.val 3 (asPoly f) (asPoly g) (sd f) (sd g) 11 40
      (fun i hi => (coeff_iv f i hi).trans hj) (fun i hi => (coeff_iv g i hi).trans hg)
    change (res f g).weightedTotalDegree Fin.val + 3*(sd f*sd g) ≤ sd g * 11 + sd f * 40 at hv
    have h : sd f ≤ 3:=by omega
    interval_cases hd:sd f <;> omega
  · have hv:=resultant_weight Fin.val 3 (asPoly f) (asPoly g) (sd f) (sd g) 12 25
      (fun i hi => (coeff_iv f i hi).trans hf) (fun i hi => (coeff_iv g i hi).trans hj)
    change (res f g).weightedTotalDegree Fin.val + 3*(sd f*sd g) ≤ sd g * 12 + sd f * 25 at hv
    have h : sd f ≤ 4:=by omega
    interval_cases hd:sd f <;> omega

end Koala6987
end
