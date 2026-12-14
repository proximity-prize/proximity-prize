import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

set_option Elab.async false
namespace Koala6971.DiscreteResultant
open Polynomial
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
def slopeValue (u v c i : ℕ) := (c + v - 1 - u*i)/v
def f (i : ℕ) := slopeValue 6921 48661 3925818 i
def g (i : ℕ) := slopeValue 6921 48661 1765862 i
def row (i : ℕ) := max (slopeValue 5 36 4120 i) (max (slopeValue 8 57 6589 i) (max (slopeValue 32 225 26317 i) (max (slopeValue 33 232 27138 i) (max (slopeValue 1 7 820 i) (max (slopeValue 1 5 588 i) (slopeValue 1 3 354 i))))))
private theorem f_support0 (i : ℕ) : 2840 ≤ 5*i + 36*f i := by
  have minimum : ∀ l : Fin 81, 2840 ≤
      5*(((3925818+6920-48661*l.val)/6921)) + 36*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 2840 ≤ 5*((3925818+6920-48661*f i)/6921) + 36*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support1 (i : ℕ) : 4544 ≤ 8*i + 57*f i := by
  have minimum : ∀ l : Fin 81, 4544 ≤
      8*(((3925818+6920-48661*l.val)/6921)) + 57*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 4544 ≤ 8*((3925818+6920-48661*f i)/6921) + 57*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support2 (i : ℕ) : 18152 ≤ 32*i + 225*f i := by
  have minimum : ∀ l : Fin 81, 18152 ≤
      32*(((3925818+6920-48661*l.val)/6921)) + 225*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 18152 ≤ 32*((3925818+6920-48661*f i)/6921) + 225*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support3 (i : ℕ) : 18718 ≤ 33*i + 232*f i := by
  have minimum : ∀ l : Fin 81, 18718 ≤
      33*(((3925818+6920-48661*l.val)/6921)) + 232*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 18718 ≤ 33*((3925818+6920-48661*f i)/6921) + 232*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support4 (i : ℕ) : 565 ≤ 1*i + 7*f i := by
  have minimum : ∀ l : Fin 81, 565 ≤
      1*(((3925818+6920-48661*l.val)/6921)) + 7*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 565 ≤ 1*((3925818+6920-48661*f i)/6921) + 7*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support5 (i : ℕ) : 405 ≤ 1*i + 5*f i := by
  have minimum : ∀ l : Fin 81, 405 ≤
      1*(((3925818+6920-48661*l.val)/6921)) + 5*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 405 ≤ 1*((3925818+6920-48661*f i)/6921) + 5*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem f_support6 (i : ℕ) : 243 ≤ 1*i + 3*f i := by
  have minimum : ∀ l : Fin 81, 243 ≤
      1*(((3925818+6920-48661*l.val)/6921)) + 3*l.val := by decide
  by_cases h : f i < 81
  · have ht := minimum ⟨f i,h⟩
    change 243 ≤ 1*((3925818+6920-48661*f i)/6921) + 3*f i at ht
    have hi : (3925818+6920-48661*f i)/6921 ≤ i := by unfold f slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support0 (i : ℕ) : 1280 ≤ 5*i + 36*g i := by
  have minimum : ∀ l : Fin 37, 1280 ≤
      5*(((1765862+6920-48661*l.val)/6921)) + 36*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 1280 ≤ 5*((1765862+6920-48661*g i)/6921) + 36*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support1 (i : ℕ) : 2045 ≤ 8*i + 57*g i := by
  have minimum : ∀ l : Fin 37, 2045 ≤
      8*(((1765862+6920-48661*l.val)/6921)) + 57*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 2045 ≤ 8*((1765862+6920-48661*g i)/6921) + 57*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support2 (i : ℕ) : 8165 ≤ 32*i + 225*g i := by
  have minimum : ∀ l : Fin 37, 8165 ≤
      32*(((1765862+6920-48661*l.val)/6921)) + 225*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 8165 ≤ 32*((1765862+6920-48661*g i)/6921) + 225*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support3 (i : ℕ) : 8420 ≤ 33*i + 232*g i := by
  have minimum : ∀ l : Fin 37, 8420 ≤
      33*(((1765862+6920-48661*l.val)/6921)) + 232*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 8420 ≤ 33*((1765862+6920-48661*g i)/6921) + 232*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support4 (i : ℕ) : 255 ≤ 1*i + 7*g i := by
  have minimum : ∀ l : Fin 37, 255 ≤
      1*(((1765862+6920-48661*l.val)/6921)) + 7*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 255 ≤ 1*((1765862+6920-48661*g i)/6921) + 7*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support5 (i : ℕ) : 183 ≤ 1*i + 5*g i := by
  have minimum : ∀ l : Fin 37, 183 ≤
      1*(((1765862+6920-48661*l.val)/6921)) + 5*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 183 ≤ 1*((1765862+6920-48661*g i)/6921) + 5*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem g_support6 (i : ℕ) : 111 ≤ 1*i + 3*g i := by
  have minimum : ∀ l : Fin 37, 111 ≤
      1*(((1765862+6920-48661*l.val)/6921)) + 3*l.val := by decide
  by_cases h : g i < 37
  · have ht := minimum ⟨g i,h⟩
    change 111 ≤ 1*((1765862+6920-48661*g i)/6921) + 3*g i at ht
    have hi : (1765862+6920-48661*g i)/6921 ≤ i := by unfold g slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
theorem row_le (i j : ℕ) : row (i+j) ≤ f i + g j := by
  unfold row
  simp only [max_le_iff]
  have h0 : slopeValue 5 36 4120 (i+j) ≤ f i + g j := by
    have ha := f_support0 i
    have hb := g_support0 j
    unfold slopeValue
    omega
  have h1 : slopeValue 8 57 6589 (i+j) ≤ f i + g j := by
    have ha := f_support1 i
    have hb := g_support1 j
    unfold slopeValue
    omega
  have h2 : slopeValue 32 225 26317 (i+j) ≤ f i + g j := by
    have ha := f_support2 i
    have hb := g_support2 j
    unfold slopeValue
    omega
  have h3 : slopeValue 33 232 27138 (i+j) ≤ f i + g j := by
    have ha := f_support3 i
    have hb := g_support3 j
    unfold slopeValue
    omega
  have h4 : slopeValue 1 7 820 (i+j) ≤ f i + g j := by
    have ha := f_support4 i
    have hb := g_support4 j
    unfold slopeValue
    omega
  have h5 : slopeValue 1 5 588 (i+j) ≤ f i + g j := by
    have ha := f_support5 i
    have hb := g_support5 j
    unfold slopeValue
    omega
  have h6 : slopeValue 1 3 354 (i+j) ≤ f i + g j := by
    have ha := f_support6 i
    have hb := g_support6 j
    unfold slopeValue
    omega
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

def volumePrefix (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => volumePrefix v n + v n

theorem prefix_fin (v : ℕ → ℕ) (n : ℕ) :
    volumePrefix v n = ∑ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [volumePrefix]
  | succ n ih => rw [volumePrefix, ih, Finset.sum_range_succ]

theorem sum_trim (v : ℕ → ℕ) (n k cap : ℕ) (hk : k≤n)
    (hv : ∀ (i : ℕ), k ≤ i → v i = 0) (value : volumePrefix v k = cap) :
    (∑ i : Fin n, v i.val) = cap := by
  rw [Fin.sum_univ_eq_sum_range, ← value, prefix_fin]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  exact hv i (by simpa using hi)









def column {m n : ℕ} (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i : Fin m => f i) (fun i : Fin n => g i)

theorem determinant {R : Type*} [CommRing R] {N D : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial R)) (r c : Fin N → ℕ)
    (hm : ∀ i j, (X : Polynomial R)^(r i-c j) ∣ M i j)
    (hb : (∑ i, c i) + D ≤ ∑ i, r i) :
    (X : Polynomial R)^D ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  let a (j : Fin N) := r (σ j)-c j
  have hp : (X : Polynomial R)^(∑ j, a j) ∣ ∏ j, M (σ j) j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hm (σ j) j)
  have hs : (∑ i, r i) ≤ (∑ j, c j) + ∑ j, a j := by
    rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [a]
    omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (show D ≤ ∑ j, a j by omega)).trans hp) _










































end Koala6971.DiscreteResultant

