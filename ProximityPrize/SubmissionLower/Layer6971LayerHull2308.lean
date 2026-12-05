import ProximityPrize.SubmissionLower.Layer6971Tropical

set_option Elab.async false
namespace Koala6971.LayerHull2308
open Polynomial
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def f (i : ℕ) := slopeValue 6924 48651 4437929 i
def g (i : ℕ) := slopeValue 6924 48651 2077267 i
def row (i : ℕ) := max (slopeValue 1 8 942 i) (max (slopeValue 36 253 33877 i) (max (slopeValue 38 267 35757 i) (max (slopeValue 1 7 938 i) (max (slopeValue 1 5 672 i) (slopeValue 1 2 270 i)))))
private theorem f_support0 (i : ℕ) : 641 ≤ 1*i+8*f i := by
  have minimum : ∀ l : Fin 92, 641 ≤ 1*((4437929+6923-48651*l.val)/6924)+8*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 641 ≤ 1*((4437929+6923-48651*f i)/6924)+8*f i at ht
    have hi : (4437929+6923-48651*f i)/6924 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support1 (i : ℕ) : 23076 ≤ 36*i+253*f i := by
  have minimum : ∀ l : Fin 92, 23076 ≤ 36*((4437929+6923-48651*l.val)/6924)+253*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 23076 ≤ 36*((4437929+6923-48651*f i)/6924)+253*f i at ht
    have hi : (4437929+6923-48651*f i)/6924 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support2 (i : ℕ) : 24356 ≤ 38*i+267*f i := by
  have minimum : ∀ l : Fin 92, 24356 ≤ 38*((4437929+6923-48651*l.val)/6924)+267*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 24356 ≤ 38*((4437929+6923-48651*f i)/6924)+267*f i at ht
    have hi : (4437929+6923-48651*f i)/6924 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support3 (i : ℕ) : 639 ≤ 1*i+7*f i := by
  have minimum : ∀ l : Fin 92, 639 ≤ 1*((4437929+6923-48651*l.val)/6924)+7*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 639 ≤ 1*((4437929+6923-48651*f i)/6924)+7*f i at ht
    have hi : (4437929+6923-48651*f i)/6924 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support4 (i : ℕ) : 457 ≤ 1*i+5*f i := by
  have minimum : ∀ l : Fin 92, 457 ≤ 1*((4437929+6923-48651*l.val)/6924)+5*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 457 ≤ 1*((4437929+6923-48651*f i)/6924)+5*f i at ht
    have hi : (4437929+6923-48651*f i)/6924 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support5 (i : ℕ) : 184 ≤ 1*i+2*f i := by
  have minimum : ∀ l : Fin 92, 184 ≤ 1*((4437929+6923-48651*l.val)/6924)+2*l.val := by decide
  by_cases h : f i < 92
  · have ht := minimum ⟨f i,h⟩
    change 184 ≤ 1*((4437929+6923-48651*f i)/6924)+2*f i at ht
    have hi : (4437929+6923-48651*f i)/6924 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support0 (i : ℕ) : 301 ≤ 1*i+8*g i := by
  have minimum : ∀ l : Fin 43, 301 ≤ 1*((2077267+6923-48651*l.val)/6924)+8*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 301 ≤ 1*((2077267+6923-48651*g i)/6924)+8*g i at ht
    have hi : (2077267+6923-48651*g i)/6924 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support1 (i : ℕ) : 10801 ≤ 36*i+253*g i := by
  have minimum : ∀ l : Fin 43, 10801 ≤ 36*((2077267+6923-48651*l.val)/6924)+253*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 10801 ≤ 36*((2077267+6923-48651*g i)/6924)+253*g i at ht
    have hi : (2077267+6923-48651*g i)/6924 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support2 (i : ℕ) : 11401 ≤ 38*i+267*g i := by
  have minimum : ∀ l : Fin 43, 11401 ≤ 38*((2077267+6923-48651*l.val)/6924)+267*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 11401 ≤ 38*((2077267+6923-48651*g i)/6924)+267*g i at ht
    have hi : (2077267+6923-48651*g i)/6924 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support3 (i : ℕ) : 299 ≤ 1*i+7*g i := by
  have minimum : ∀ l : Fin 43, 299 ≤ 1*((2077267+6923-48651*l.val)/6924)+7*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 299 ≤ 1*((2077267+6923-48651*g i)/6924)+7*g i at ht
    have hi : (2077267+6923-48651*g i)/6924 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support4 (i : ℕ) : 215 ≤ 1*i+5*g i := by
  have minimum : ∀ l : Fin 43, 215 ≤ 1*((2077267+6923-48651*l.val)/6924)+5*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 215 ≤ 1*((2077267+6923-48651*g i)/6924)+5*g i at ht
    have hi : (2077267+6923-48651*g i)/6924 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support5 (i : ℕ) : 86 ≤ 1*i+2*g i := by
  have minimum : ∀ l : Fin 43, 86 ≤ 1*((2077267+6923-48651*l.val)/6924)+2*l.val := by decide
  by_cases h : g i < 43
  · have ht := minimum ⟨g i,h⟩
    change 86 ≤ 1*((2077267+6923-48651*g i)/6924)+2*g i at ht
    have hi : (2077267+6923-48651*g i)/6924 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
theorem row_le (i j : ℕ) : row (i+j) ≤ f i+g j := by
  unfold row
  simp only [max_le_iff]
  have h0 : slopeValue 1 8 942 (i+j) ≤ f i+g j := by
    have hp := f_support0 i
    have hq := g_support0 j
    unfold slopeValue
    omega
  have h1 : slopeValue 36 253 33877 (i+j) ≤ f i+g j := by
    have hp := f_support1 i
    have hq := g_support1 j
    unfold slopeValue
    omega
  have h2 : slopeValue 38 267 35757 (i+j) ≤ f i+g j := by
    have hp := f_support2 i
    have hq := g_support2 j
    unfold slopeValue
    omega
  have h3 : slopeValue 1 7 938 (i+j) ≤ f i+g j := by
    have hp := f_support3 i
    have hq := g_support3 j
    unfold slopeValue
    omega
  have h4 : slopeValue 1 5 672 (i+j) ≤ f i+g j := by
    have hp := f_support4 i
    have hq := g_support4 j
    unfold slopeValue
    omega
  have h5 : slopeValue 1 2 270 (i+j) ≤ f i+g j := by
    have hp := f_support5 i
    have hq := g_support5 j
    unfold slopeValue
    omega
  exact ⟨h0, h1, h2, h3, h4, h5⟩
private theorem f_sum : (∑ i : Fin 24400, f i.val) = 29596 := by
  exact sum_trim _ _ 641 _ (by decide) (by intro i hi; unfold f slopeValue; omega) (by decide)
private theorem g_sum : (∑ i : Fin 35200, g i.val) = 6576 := by
  exact sum_trim _ _ 301 _ (by decide) (by intro i hi; unfold g slopeValue; omega) (by decide)
private theorem row_sum : (∑ i : Fin (24400+35200), row i.val) = 63543 := by
  exact sum_trim _ _ 942 _ (by decide) (by intro i hi; unfold row slopeValue; omega) (by decide)
def column {m n : ℕ} (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i : Fin m => f i) (fun i : Fin n => g i)

theorem resultant_order {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 6924*i+48651*l<4437929 → (F.coeff i).coeff l=0)
    (hG : ∀ i l : ℕ, 6924*i+48651*l<2077267 → (G.coeff i).coeff l=0) :
    (X : Polynomial R)^27371 ∣ resultant F G 24400 35200 := by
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

end Koala6971.LayerHull2308
#print axioms Koala6971.LayerHull2308.resultant_order
