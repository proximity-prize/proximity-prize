import ProximityPrize.SubmissionLower.Layer6971Tropical

set_option Elab.async false
namespace Koala6971.LayerHull2579
open Polynomial
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def f (i : ℕ) := slopeValue 7737 48651 4305441 i
def g (i : ℕ) := slopeValue 7737 48651 1667758 i
def row (i : ℕ) := max (slopeValue 2 13 1546 i) (max (slopeValue 24 151 18532 i) (max (slopeValue 59 371 45552 i) (max (slopeValue 7 44 5403 i) (max (slopeValue 4 25 3071 i) (max (slopeValue 1 6 738 i) (max (slopeValue 1 4 494 i) (slopeValue 1 2 248 i)))))))
private theorem f_support0 (i : ℕ) : 1114 ≤ 2*i+13*f i := by
  have minimum : ∀ l : Fin 89, 1114 ≤ 2*((4305441+7736-48651*l.val)/7737)+13*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 1114 ≤ 2*((4305441+7736-48651*f i)/7737)+13*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support1 (i : ℕ) : 13358 ≤ 24*i+151*f i := by
  have minimum : ∀ l : Fin 89, 13358 ≤ 24*((4305441+7736-48651*l.val)/7737)+151*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 13358 ≤ 24*((4305441+7736-48651*f i)/7737)+151*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support2 (i : ℕ) : 32833 ≤ 59*i+371*f i := by
  have minimum : ∀ l : Fin 89, 32833 ≤ 59*((4305441+7736-48651*l.val)/7737)+371*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 32833 ≤ 59*((4305441+7736-48651*f i)/7737)+371*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support3 (i : ℕ) : 3894 ≤ 7*i+44*f i := by
  have minimum : ∀ l : Fin 89, 3894 ≤ 7*((4305441+7736-48651*l.val)/7737)+44*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 3894 ≤ 7*((4305441+7736-48651*f i)/7737)+44*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support4 (i : ℕ) : 2213 ≤ 4*i+25*f i := by
  have minimum : ∀ l : Fin 89, 2213 ≤ 4*((4305441+7736-48651*l.val)/7737)+25*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 2213 ≤ 4*((4305441+7736-48651*f i)/7737)+25*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support5 (i : ℕ) : 532 ≤ 1*i+6*f i := by
  have minimum : ∀ l : Fin 89, 532 ≤ 1*((4305441+7736-48651*l.val)/7737)+6*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 532 ≤ 1*((4305441+7736-48651*f i)/7737)+6*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support6 (i : ℕ) : 356 ≤ 1*i+4*f i := by
  have minimum : ∀ l : Fin 89, 356 ≤ 1*((4305441+7736-48651*l.val)/7737)+4*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 356 ≤ 1*((4305441+7736-48651*f i)/7737)+4*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support7 (i : ℕ) : 178 ≤ 1*i+2*f i := by
  have minimum : ∀ l : Fin 89, 178 ≤ 1*((4305441+7736-48651*l.val)/7737)+2*l.val := by decide
  by_cases h : f i < 89
  · have ht := minimum ⟨f i,h⟩
    change 178 ≤ 1*((4305441+7736-48651*f i)/7737)+2*f i at ht
    have hi : (4305441+7736-48651*f i)/7737 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support0 (i : ℕ) : 432 ≤ 2*i+13*g i := by
  have minimum : ∀ l : Fin 35, 432 ≤ 2*((1667758+7736-48651*l.val)/7737)+13*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 432 ≤ 2*((1667758+7736-48651*g i)/7737)+13*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support1 (i : ℕ) : 5174 ≤ 24*i+151*g i := by
  have minimum : ∀ l : Fin 35, 5174 ≤ 24*((1667758+7736-48651*l.val)/7737)+151*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 5174 ≤ 24*((1667758+7736-48651*g i)/7737)+151*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support2 (i : ℕ) : 12719 ≤ 59*i+371*g i := by
  have minimum : ∀ l : Fin 35, 12719 ≤ 59*((1667758+7736-48651*l.val)/7737)+371*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 12719 ≤ 59*((1667758+7736-48651*g i)/7737)+371*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support3 (i : ℕ) : 1509 ≤ 7*i+44*g i := by
  have minimum : ∀ l : Fin 35, 1509 ≤ 7*((1667758+7736-48651*l.val)/7737)+44*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 1509 ≤ 7*((1667758+7736-48651*g i)/7737)+44*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support4 (i : ℕ) : 858 ≤ 4*i+25*g i := by
  have minimum : ∀ l : Fin 35, 858 ≤ 4*((1667758+7736-48651*l.val)/7737)+25*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 858 ≤ 4*((1667758+7736-48651*g i)/7737)+25*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support5 (i : ℕ) : 206 ≤ 1*i+6*g i := by
  have minimum : ∀ l : Fin 35, 206 ≤ 1*((1667758+7736-48651*l.val)/7737)+6*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 206 ≤ 1*((1667758+7736-48651*g i)/7737)+6*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support6 (i : ℕ) : 138 ≤ 1*i+4*g i := by
  have minimum : ∀ l : Fin 35, 138 ≤ 1*((1667758+7736-48651*l.val)/7737)+4*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 138 ≤ 1*((1667758+7736-48651*g i)/7737)+4*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support7 (i : ℕ) : 70 ≤ 1*i+2*g i := by
  have minimum : ∀ l : Fin 35, 70 ≤ 1*((1667758+7736-48651*l.val)/7737)+2*l.val := by decide
  by_cases h : g i < 35
  · have ht := minimum ⟨g i,h⟩
    change 70 ≤ 1*((1667758+7736-48651*g i)/7737)+2*g i at ht
    have hi : (1667758+7736-48651*g i)/7737 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
theorem row_le (i j : ℕ) : row (i+j) ≤ f i+g j := by
  unfold row
  simp only [max_le_iff]
  have h0 : slopeValue 2 13 1546 (i+j) ≤ f i+g j := by
    have hp := f_support0 i
    have hq := g_support0 j
    unfold slopeValue
    omega
  have h1 : slopeValue 24 151 18532 (i+j) ≤ f i+g j := by
    have hp := f_support1 i
    have hq := g_support1 j
    unfold slopeValue
    omega
  have h2 : slopeValue 59 371 45552 (i+j) ≤ f i+g j := by
    have hp := f_support2 i
    have hq := g_support2 j
    unfold slopeValue
    omega
  have h3 : slopeValue 7 44 5403 (i+j) ≤ f i+g j := by
    have hp := f_support3 i
    have hq := g_support3 j
    unfold slopeValue
    omega
  have h4 : slopeValue 4 25 3071 (i+j) ≤ f i+g j := by
    have hp := f_support4 i
    have hq := g_support4 j
    unfold slopeValue
    omega
  have h5 : slopeValue 1 6 738 (i+j) ≤ f i+g j := by
    have hp := f_support5 i
    have hq := g_support5 j
    unfold slopeValue
    omega
  have h6 : slopeValue 1 4 494 (i+j) ≤ f i+g j := by
    have hp := f_support6 i
    have hq := g_support6 j
    unfold slopeValue
    omega
  have h7 : slopeValue 1 2 248 (i+j) ≤ f i+g j := by
    have hp := f_support7 i
    have hq := g_support7 j
    unfold slopeValue
    omega
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
private theorem f_sum : (∑ i : Fin 24400, f i.val) = 24948 := by
  exact sum_trim _ _ 557 _ (by decide) (by intro i hi; unfold f slopeValue; omega) (by decide)
private theorem g_sum : (∑ i : Fin 35200, g i.val) = 3820 := by
  exact sum_trim _ _ 216 _ (by decide) (by intro i hi; unfold g slopeValue; omega) (by decide)
private theorem row_sum : (∑ i : Fin (24400+35200), row i.val) = 47849 := by
  exact sum_trim _ _ 773 _ (by decide) (by intro i hi; unfold row slopeValue; omega) (by decide)
def column {m n : ℕ} (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i : Fin m => f i) (fun i : Fin n => g i)

theorem resultant_order {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7737*i+48651*l<4305441 → (F.coeff i).coeff l=0)
    (hG : ∀ i l : ℕ, 7737*i+48651*l<1667758 → (G.coeff i).coeff l=0) :
    (X : Polynomial R)^19081 ∣ resultant F G 24400 35200 := by
  have hf : ∀ i, (X : Polynomial R)^(f i) ∣ F.coeff i := by
    intro i
    apply X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold f slopeValue at hl
    omega
  have hg : ∀ i, (X : Polynomial R)^(g i) ∣ G.coeff i := by
    intro i
    apply X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold g slopeValue at hl
    omega
  unfold resultant
  apply determinant _ (fun i => row i.val) (column (m:=24400) (n:=35200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, column, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := row_le j.val (i.val-j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show row i.val - f j.val ≤ g (i.val-j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [sylvester, Matrix.of_apply, column, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := row_le (i.val-j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show row i.val - g j.val ≤ f (i.val-j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, row_sum]
    simp only [column, Fin.addCases_left, Fin.addCases_right, f_sum, g_sum]
    decide

end Koala6971.LayerHull2579
#print axioms Koala6971.LayerHull2579.resultant_order
