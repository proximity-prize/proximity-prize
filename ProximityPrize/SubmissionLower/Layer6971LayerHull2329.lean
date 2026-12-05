import ProximityPrize.SubmissionLower.Layer6971Tropical

set_option Elab.async false
namespace Koala6971.LayerHull2329
open Polynomial
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def f (i : ℕ) := slopeValue 6987 48651 4427663 i
def g (i : ℕ) := slopeValue 6987 48651 2045533 i
def row (i : ℕ) := max (slopeValue 1 7 927 i) (max (slopeValue 27 188 25015 i) (max (slopeValue 9 62 8257 i) (max (slopeValue 2 13 1733 i) (slopeValue 1 1 135 i))))
private theorem f_support0 (i : ℕ) : 634 ≤ 1*i+7*f i := by
  have minimum : ∀ l : Fin 92, 634 ≤ 1*((4427663+6986-48651*l.val)/6987)+7*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 634 ≤ 1*((4427663+6986-48651*f i)/6987)+7*f i at ht
    have hi : (4427663+6986-48651*f i)/6987 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support1 (i : ℕ) : 17110 ≤ 27*i+188*f i := by
  have minimum : ∀ l : Fin 92, 17110 ≤ 27*((4427663+6986-48651*l.val)/6987)+188*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 17110 ≤ 27*((4427663+6986-48651*f i)/6987)+188*f i at ht
    have hi : (4427663+6986-48651*f i)/6987 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support2 (i : ℕ) : 5644 ≤ 9*i+62*f i := by
  have minimum : ∀ l : Fin 92, 5644 ≤ 9*((4427663+6986-48651*l.val)/6987)+62*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 5644 ≤ 9*((4427663+6986-48651*f i)/6987)+62*f i at ht
    have hi : (4427663+6986-48651*f i)/6987 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support3 (i : ℕ) : 1185 ≤ 2*i+13*f i := by
  have minimum : ∀ l : Fin 92, 1185 ≤ 2*((4427663+6986-48651*l.val)/6987)+13*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 1185 ≤ 2*((4427663+6986-48651*f i)/6987)+13*f i at ht
    have hi : (4427663+6986-48651*f i)/6987 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support4 (i : ℕ) : 92 ≤ 1*i+1*f i := by
  have minimum : ∀ l : Fin 92, 92 ≤ 1*((4427663+6986-48651*l.val)/6987)+1*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 92 ≤ 1*((4427663+6986-48651*f i)/6987)+1*f i at ht
    have hi : (4427663+6986-48651*f i)/6987 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support0 (i : ℕ) : 293 ≤ 1*i+7*g i := by
  have minimum : ∀ l : Fin 43, 293 ≤ 1*((2045533+6986-48651*l.val)/6987)+7*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 293 ≤ 1*((2045533+6986-48651*g i)/6987)+7*g i at ht
    have hi : (2045533+6986-48651*g i)/6987 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support1 (i : ℕ) : 7905 ≤ 27*i+188*g i := by
  have minimum : ∀ l : Fin 43, 7905 ≤ 27*((2045533+6986-48651*l.val)/6987)+188*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 7905 ≤ 27*((2045533+6986-48651*g i)/6987)+188*g i at ht
    have hi : (2045533+6986-48651*g i)/6987 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support2 (i : ℕ) : 2613 ≤ 9*i+62*g i := by
  have minimum : ∀ l : Fin 43, 2613 ≤ 9*((2045533+6986-48651*l.val)/6987)+62*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 2613 ≤ 9*((2045533+6986-48651*g i)/6987)+62*g i at ht
    have hi : (2045533+6986-48651*g i)/6987 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support3 (i : ℕ) : 548 ≤ 2*i+13*g i := by
  have minimum : ∀ l : Fin 43, 548 ≤ 2*((2045533+6986-48651*l.val)/6987)+13*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 548 ≤ 2*((2045533+6986-48651*g i)/6987)+13*g i at ht
    have hi : (2045533+6986-48651*g i)/6987 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support4 (i : ℕ) : 43 ≤ 1*i+1*g i := by
  have minimum : ∀ l : Fin 43, 43 ≤ 1*((2045533+6986-48651*l.val)/6987)+1*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 43 ≤ 1*((2045533+6986-48651*g i)/6987)+1*g i at ht
    have hi : (2045533+6986-48651*g i)/6987 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
theorem row_le (i j : ℕ) : row (i+j) ≤ f i+g j := by
  unfold row
  simp only [max_le_iff]
  have h0 : slopeValue 1 7 927 (i+j) ≤ f i+g j := by
    have hp := f_support0 i
    have hq := g_support0 j
    unfold slopeValue
    omega
  have h1 : slopeValue 27 188 25015 (i+j) ≤ f i+g j := by
    have hp := f_support1 i
    have hq := g_support1 j
    unfold slopeValue
    omega
  have h2 : slopeValue 9 62 8257 (i+j) ≤ f i+g j := by
    have hp := f_support2 i
    have hq := g_support2 j
    unfold slopeValue
    omega
  have h3 : slopeValue 2 13 1733 (i+j) ≤ f i+g j := by
    have hp := f_support3 i
    have hq := g_support3 j
    unfold slopeValue
    omega
  have h4 : slopeValue 1 1 135 (i+j) ≤ f i+g j := by
    have hp := f_support4 i
    have hq := g_support4 j
    unfold slopeValue
    omega
  exact ⟨h0, h1, h2, h3, h4⟩
private theorem f_sum : (∑ i : Fin 24400, f i.val) = 29196 := by
  exact sum_trim _ _ 634 _ (by decide) (by intro i hi; unfold f slopeValue; omega) (by decide)
private theorem g_sum : (∑ i : Fin 35200, g i.val) = 6323 := by
  exact sum_trim _ _ 293 _ (by decide) (by intro i hi; unfold g slopeValue; omega) (by decide)
private theorem row_sum : (∑ i : Fin (24400+35200), row i.val) = 62169 := by
  exact sum_trim _ _ 927 _ (by decide) (by intro i hi; unfold row slopeValue; omega) (by decide)
def column {m n : ℕ} (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i : Fin m => f i) (fun i : Fin n => g i)

theorem resultant_order {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 6987*i+48651*l<4427663 → (F.coeff i).coeff l=0)
    (hG : ∀ i l : ℕ, 6987*i+48651*l<2045533 → (G.coeff i).coeff l=0) :
    (X : Polynomial R)^26650 ∣ resultant F G 24400 35200 := by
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

end Koala6971.LayerHull2329
#print axioms Koala6971.LayerHull2329.resultant_order
