import Mathlib.Algebra.AffineMonoid.UniqueSums
import ProximityPrize.SubmissionLower.Fast017
import ProximityPrize.SubmissionLower.Fast015
set_option Elab.async false

-- merged module Fast022
section Merged_Fast022
set_option Elab.async false
set_option autoImplicit true
section
namespace K1_13_2_3
open K1_13_2
open scoped BigOperators
def baseline (i : BlockIndex) : ℕ := blockBound i (fun _ => 0)
structure Powers where
  value : ℕ
  top : ℕ
  cubic : ℕ
def Powers.expand (p : Powers) : Fin 11 → ℕ :=
  ![p.value, 0, 0, p.top, 0, 0, 0, 0, 0, 0, p.cubic]
structure Window where
  gradeLo : ℕ
  gradeHi : ℕ
  offsetLo : ℕ
  offsetHi : ℕ
  diagonalLo : ℕ
  diagonalHi : ℕ
def Window.Contains (w : Window) (i : BlockIndex) : Prop :=
  w.gradeLo ≤ i.1.val ∧ i.1.val < w.gradeHi ∧
  w.offsetLo ≤ i.2.val ∧ i.2.val ≤ w.offsetHi ∧
  w.diagonalLo ≤ i.1.val + i.2.val ∧ i.1.val + i.2.val ≤ w.diagonalHi
instance (w : Window) (i : BlockIndex) : Decidable (w.Contains i) := by
  unfold Window.Contains
  infer_instance
def w1 : Window := ⟨1004, 2008, 993, 1581, 3000, 3070⟩
def w2 : Window := ⟨2008, 3012, 322, 1062, 3000, 3419⟩
def w3 : Window := ⟨3012, 3514, 23, 408, 3333, 3796⟩
def w4 : Window := ⟨3514, 4013, 0, 282, 3537, 4170⟩
def baselineSumOn (S : Finset BlockIndex) (lo hi : ℕ) : ℕ :=
  ∑ i ∈ S, if lo ≤ i.1.val ∧ i.1.val < hi then baseline i else 0
abbrev baselineSum (lo hi : ℕ) : ℕ := baselineSumOn Finset.univ lo hi
def savings (i : BlockIndex) (p : Powers) : ℕ := baseline i - blockBound i p.expand
def savingsSum (w : Window) (p : BlockIndex → Powers) : ℕ :=
  ∑ i : BlockIndex, if w.Contains i then savings i (p i) else 0
theorem residualFlag_expand (F : Flag) (p : Powers) :
    residualFlag F p.expand =
      ⟨F.degree - ((p.value : ℤ) + p.top + 3 * p.cubic),
        F.lower - (3 * (p.top : ℤ) + 2 * p.cubic),
        F.upper - (3 * (p.top : ℤ) + 3 * p.cubic),
        F.cap - ((p.top : ℤ) + p.cubic),
        F.order - (2 * (p.top : ℤ) + 3 * p.cubic)⟩ := by
  simp [residualFlag, Powers.expand, Fin.sum_univ_succ, factorFlag]
  ring_nf
  simp
end K1_13_2_3
end
section
namespace K1_13_2_3
open K1_13_2
open scoped BigOperators
private def difference (k : ℕ) (f : ℤ → ℤ) (u : ℤ) : ℤ := f u - f (u - k)
private theorem difference_comm (a b : ℕ) (f : ℤ → ℤ) :
    difference a (difference b f) = difference b (difference a f) := by
  funext u
  unfold difference
  rw [show u - (a : ℤ) - b = u - (b : ℤ) - a by ring]
  ring
private theorem difference_mul (k n : ℕ) (f : ℤ → ℤ) (u : ℤ) :
    difference (k * n) f u = ∑ j ∈ Finset.range n, difference k f (u - (k : ℤ) * j) := by
  induction n with
  | zero => simp [difference]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [difference, Nat.cast_mul, Nat.cast_succ]
    rw [show u - (k : ℤ) * ((n : ℤ) + 1) = u - (k : ℤ) * n - k by ring]
    ring
private theorem difference_mono_of_dvd {a b : ℕ} {f : ℤ → ℤ} (h : a ∣ b)
    (hm : Monotone (difference a f)) : Monotone (difference b f) := by
  obtain ⟨n, rfl⟩ := h
  intro u v huv
  rw [difference_mul, difference_mul]
  exact Finset.sum_le_sum fun j _ => hm (sub_le_sub_right huv _)
private theorem mono_of_difference_nonneg {f : ℤ → ℤ}
    (h : ∀ u, 0 ≤ difference 1 f u) : Monotone f := by
  intro u v huv
  let n := (v - u).toNat
  have hn : (n : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
  have hz : 0 ≤ difference (1 * n) f v := by
    rw [difference_mul]
    exact Finset.sum_nonneg fun _ _ => h _
  simpa only [difference, Nat.cast_one, Nat.cast_mul, one_mul, hn, sub_sub_cancel,
    sub_nonneg] using hz
def polyDen (q r : ℤ) : ℤ :=
  2 + r * (r + 1) + q * (44 + 14 * r + r * (r - 1)) +
    (57 + 6 * r) * (q * (q - 1)) + 12 * q * (q - 1) * (q - 2)
private theorem twice_half (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  have h : (2 : ℤ) ∣ x * (x - 1) := by
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · exact dvd_mul_of_dvd_left (by omega : (2 : ℤ) ∣ x) _
    · exact dvd_mul_of_dvd_right (by omega : (2 : ℤ) ∣ x - 1) _
  rw [mul_comm, Int.ediv_mul_cancel h]
theorem scaled_denominator (u : ℤ) (hu : 0 ≤ u) :
    2 * denominator u = polyDen (u / 6) (u % 6) := by
  let q := u / 6
  let r := u % 6
  simp only [denominator, not_lt.mpr hu, ite_false, polyDen]
  change 2 * (1 + r * (r + 1) / 2 + q * (22 + 7 * r + r * (r - 1) / 2) +
    (57 + 6 * r) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)) = _
  have h := twice_half (r + 1)
  rw [show (r + 1) * (r + 1 - 1) = r * (r + 1) by ring] at h
  change _ = 2 + r * (r + 1) + q * (44 + 14 * r + r * (r - 1)) +
    (57 + 6 * r) * (q * (q - 1)) + 12 * q * (q - 1) * (q - 2)
  linear_combination h + q * twice_half r + (57 + 6 * r) * twice_half q
private theorem scaled_shift (u k : ℤ) (h : k ≤ u) :
    2 * denominator (u - k) = polyDen (u / 6 + (u % 6 - k) / 6) ((u % 6 - k) % 6) := by
  rw [scaled_denominator _ (by omega)]
  congr 1 <;> omega
theorem denominator_of_neg (u : ℤ) (h : u < 0) : denominator u = 0 := by
  simp only [denominator, ite_eq_left h]
private theorem simple_step (u : ℤ) :
    difference 1 (difference 2 (difference 3 denominator)) u = if u < 0 then 0 else 1 := by
  by_cases hu : u < 0
  · simp (disch := omega) only [difference, denominator_of_neg, hu, sub_self, ite_true]
  by_cases hs : u < 8
  · interval_cases u <;> decide
  rw [ite_eq_right hu]
  have hf : difference 1 (difference 2 (difference 3 denominator)) u =
      denominator u - denominator (u - 1) - denominator (u - 2) +
        denominator (u - 4) + denominator (u - 5) - denominator (u - 6) := by
    simp only [difference, Nat.cast_ofNat, Nat.cast_one]
    rw [show u - 2 - 3 = u - 5 by ring, show u - 1 - 3 = u - 4 by ring,
      show u - 1 - 2 = u - 3 by ring, show u - 3 - 3 = u - 6 by ring]
    ring
  rw [hf]
  apply (mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide))
  have hh (k : ℤ) (hk : k ≤ 8) := scaled_shift u k (by omega)
  have h0 := hh 0 (by decide)
  rw [sub_zero] at h0
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  have h4 := hh 4 (by decide)
  have h5 := hh 5 (by decide)
  have h6 := hh 6 (by decide)
  have hd : 0 ≤ u % 6 := by omega
  have hb : u % 6 < 6 := by omega
  generalize u % 6 = r at h0 h1 h2 h4 h5 h6 hd hb
  interval_cases r <;> norm_num [polyDen] at h0 h1 h2 h4 h5 h6 <;>
    linear_combination (norm := ring_nf) h0 - h1 - h2 + h4 + h5 - h6
private theorem missing_one_step (u : ℤ) :
    difference 1 (difference 1 (difference 6 denominator)) u =
      if u < 0 ∨ u = 1 then 0 else 1 := by
  by_cases hu : u < 0
  · simp (disch := omega) only [difference, denominator_of_neg, hu, sub_self, true_or, ite_true]
  by_cases hs : u < 8
  · interval_cases u <;> decide
  rw [ite_eq_right (by omega)]
  have hf : difference 1 (difference 1 (difference 6 denominator)) u =
      denominator u - 2 * denominator (u - 1) + denominator (u - 2) -
        denominator (u - 6) + 2 * denominator (u - 7) - denominator (u - 8) := by
    simp only [difference, Nat.cast_ofNat, Nat.cast_one]
    rw [show u - 1 - 6 = u - 7 by ring, show u - 1 - 1 = u - 2 by ring,
      show u - 2 - 6 = u - 8 by ring]
    ring
  rw [hf]
  apply (mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide))
  have hh (k : ℤ) (hk : k ≤ 8) := scaled_shift u k (by omega)
  have h0 := hh 0 (by decide)
  rw [sub_zero] at h0
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  have h6 := hh 6 (by decide)
  have h7 := hh 7 (by decide)
  have h8 := hh 8 (by decide)
  have hd : 0 ≤ u % 6 := by omega
  have hb : u % 6 < 6 := by omega
  generalize u % 6 = r at h0 h1 h2 h6 h7 h8 hd hb
  interval_cases r <;> norm_num [polyDen] at h0 h1 h2 h6 h7 h8 <;>
    linear_combination (norm := ring_nf) h0 - 2*h1 + h2 - h6 + 2*h7 - h8
private theorem difference_mono_three {a b c k l m : ℕ} (f : ℤ → ℤ)
    (ha : k ∣ a) (hb : l ∣ b) (hc : m ∣ c)
    (hm : Monotone (difference k (difference l (difference m f)))) :
    Monotone (difference a (difference b (difference c f))) := by
  have H₁ := difference_mono_of_dvd ha hm
  rw [difference_comm a l] at H₁
  have H₂ := difference_mono_of_dvd hb H₁
  rw [difference_comm b a, difference_comm b m, difference_comm a m] at H₂
  have H₃ := difference_mono_of_dvd hc H₂
  rwa [difference_comm c a, difference_comm c b] at H₃
private theorem simple_step_mono : Monotone (difference 1 (difference 2 (difference 3 denominator))) := by
  intro u v huv
  rw [simple_step, simple_step]
  split <;> split <;> omega
private theorem special_step_mono (a : ℕ) (ha : 2 ≤ a) :
    Monotone (difference a (difference 1 (difference 6 denominator))) := by
  apply mono_of_difference_nonneg
  intro u
  rw [difference_comm 1 a]
  simp only [difference]
  change 0 ≤ difference 1 (difference 1 (difference 6 denominator)) u -
    difference 1 (difference 1 (difference 6 denominator)) (u - a)
  rw [missing_one_step, missing_one_step]
  split <;> split <;> omega
private def rawCount (d : ℕ) : ℤ → ℤ :=
  difference (d + 1) (difference (d + 2) (difference (d + 3) denominator))
private theorem rawCount_mono (d : ℕ) : Monotone (rawCount d) := by
  unfold rawCount
  have hmod : d % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases hr : d % 6
  · exact difference_mono_three _ (one_dvd _) (by omega) (by omega) simple_step_mono
  · rw [difference_comm (d+2) (d+3), difference_comm (d+1) (d+3)]
    exact difference_mono_three _ (one_dvd _) (by omega) (by omega) simple_step_mono
  · rw [difference_comm (d+1) (d+2), difference_comm (d+1) (d+3), difference_comm (d+2) (d+3)]
    exact difference_mono_three _ (one_dvd _) (by omega) (by omega) simple_step_mono
  · rw [difference_comm (d+1) (d+2)]
    exact difference_mono_three _ (one_dvd _) (by omega) (by omega) simple_step_mono
  · have ha : 2 ≤ d + 1 := by omega
    rw [difference_comm (d+2) (d+3)]
    exact difference_mono_three _ (dvd_refl _) (one_dvd _) (by omega) (special_step_mono _ ha)
  · rw [difference_comm (d+1) (d+2), difference_comm (d+1) (d+3)]
    exact difference_mono_three _ (one_dvd _) (by omega) (by omega) simple_step_mono
private theorem rawCount_eq_zero (d : ℕ) (u : ℤ) (h : u < 0) : rawCount d u = 0 := by
  simp (disch := omega) only [rawCount, difference, denominator_of_neg, sub_self]
private theorem cumulative_eq_raw (d : ℕ) (u : ℤ) :
    cumulative d u = rawCount d (min u (3 * (d : ℤ))) := by
  by_cases hu : u < 0
  · rw [min_eq_left (by omega), rawCount_eq_zero _ _ hu]
    simp [cumulative, hu]
  · have hd : ¬ (d : ℤ) < 0 := by omega
    simp [cumulative, hu, hd, rawCount, difference]
    ring_nf
theorem cumulative_mono (d : ℕ) : Monotone (cumulative (d : ℤ)) := by
  intro u v huv
  rw [cumulative_eq_raw, cumulative_eq_raw]
  exact rawCount_mono d (min_le_min_right _ huv)















































































private def gradeTotal (s : ℕ) : ℕ :=
  (3000 - s) * (cumulative (s : ℤ) (3 * s)).toNat
private def lowTotal : ℕ → ℕ
  | 0 => 0
  | n + 1 => lowTotal n + gradeTotal n




private def auxLowChunk (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => auxLowChunk start count + gradeTotal (start + count)
















































































private theorem sum_cutoff (f : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    (∑ j ∈ Finset.range n, if j < m then f j else 0) = ∑ j ∈ Finset.range m, f j := by
  calc
    _ = ∑ j ∈ Finset.range m, if j < m then f j else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [ite_eq_right hj]
    _ = _ := Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)















end K1_13_2_3
end
section
namespace K1_13_2_3
open K1_13_2
open scoped BigOperators
def c1 : Prop := baselineSum 551 1650 ≤ 196232494523570
def c2 : Prop := baselineSum 1650 2510 ≤ 101832665783054
def c3 : Prop := baselineSum 2510 4013 ≤ 36565173831277
def c4 : Prop := ∃ p : BlockIndex → Powers, 9573892230 ≤ savingsSum w1 p
theorem bound_le_baseline (i : BlockIndex) (p : Fin 11 → ℕ) :
    blockBound i p ≤ baseline i := by
  have hz (F : Flag) : residualFlag F (fun _ => 0) = F := by
    cases F
    simp [residualFlag]
  unfold baseline blockBound
  simp only [hz, max_self]
  split
  · rfl
  · apply Int.toNat_le_toNat
    apply min_le_min_left
    apply sub_le_sub_left
    exact max_le_max_left _ (le_max_left _ _)
private theorem sum_four_le {α : Type*} (S : Finset α)
    (a b c d f : α → ℕ) (h : ∀ i ∈ S, a i + b i + c i + d i ≤ f i) :
    (∑ i ∈ S, a i) + (∑ i ∈ S, b i) + (∑ i ∈ S, c i) + (∑ i ∈ S, d i) ≤
      ∑ i ∈ S, f i := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h
private theorem sum_four_eq {α : Type*} (S : Finset α)
    (a b c d f : α → ℕ) (h : ∀ i ∈ S, f i = a i + b i + c i + d i) :
    (∑ i ∈ S, f i) = (∑ i ∈ S, a i) + (∑ i ∈ S, b i) + (∑ i ∈ S, c i) + (∑ i ∈ S, d i) := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h
theorem sum_add_pointwise_eq {α : Type*} (S : Finset α)
    (f g t : α → ℕ) (h : ∀ i ∈ S, f i + g i = t i) :
    (∑ i ∈ S, f i) + (∑ i ∈ S, g i) = ∑ i ∈ S, t i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h
private theorem baseline_parts_on (S : Finset BlockIndex) :
    (∑ i ∈ S, baseline i) = baselineSumOn S 0 551 + baselineSumOn S 551 1650 +
      baselineSumOn S 1650 2510 + baselineSumOn S 2510 4013 := by
  unfold baselineSumOn
  exact sum_four_eq S
    (fun i => if 0 ≤ i.1.val ∧ i.1.val < 551 then baseline i else 0)
    (fun i => if 551 ≤ i.1.val ∧ i.1.val < 1650 then baseline i else 0)
    (fun i => if 1650 ≤ i.1.val ∧ i.1.val < 2510 then baseline i else 0)
    (fun i => if 2510 ≤ i.1.val ∧ i.1.val < 4013 then baseline i else 0)
    baseline (fun i _ => by
      have h := i.1.isLt
      by_cases hs₁ : i.1.val < 551
      · have hn : ¬ 551 ≤ i.1.val := by omega
        have hn' : ¬ 1650 ≤ i.1.val := by omega
        have hn'' : ¬ 2510 ≤ i.1.val := by omega
        simp [hs₁, hn, hn', hn'']
      · have ha : 551 ≤ i.1.val := by omega
        by_cases hs₂ : i.1.val < 1650
        · have hn : ¬ 1650 ≤ i.1.val := by omega
          have hn' : ¬ 2510 ≤ i.1.val := by omega
          simp [hs₁, ha, hs₂, hn, hn']
        · have hb : 1650 ≤ i.1.val := by omega
          by_cases hs₃ : i.1.val < 2510
          · have hn : ¬ 2510 ≤ i.1.val := by omega
            simp [hs₁, hs₂, hb, hs₃, hn]
          · have hc : 2510 ≤ i.1.val := by omega
            simp [hs₁, hs₂, hs₃, hc, h])
theorem baseline_budget_on (S : Finset BlockIndex)
    (h₀ : baselineSumOn S 0 551 ≤ 9939265602560)
    (h₁ : baselineSumOn S 551 1650 ≤ 196232494523570)
    (h₂ : baselineSumOn S 1650 2510 ≤ 101832665783054)
    (h₃ : baselineSumOn S 2510 4013 ≤ 36565173831277) :
    (∑ i ∈ S, baseline i) ≤ 344569599740461 := calc
  _ = _ := baseline_parts_on S
  _ ≤ (9939265602560 + 196232494523570 + 101832665783054 + 36565173831277) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂) h₃
  _ ≤ _ := by decide
def combine (p₁ p₂ p₃ p₄ : BlockIndex → Powers) (i : BlockIndex) : Powers :=
  if i.1.val < 2008 then p₁ i else if i.1.val < 3012 then p₂ i
  else if i.1.val < 3514 then p₃ i else p₄ i
theorem savings_parts (p₁ p₂ p₃ p₄ : BlockIndex → Powers) :
    savingsSum w1 p₁ + savingsSum w2 p₂ + savingsSum w3 p₃ + savingsSum w4 p₄ ≤
      ∑ i : BlockIndex, savings i (combine p₁ p₂ p₃ p₄ i) := by
  exact sum_four_le Finset.univ
    (fun i => if w1.Contains i then savings i (p₁ i) else 0)
    (fun i => if w2.Contains i then savings i (p₂ i) else 0)
    (fun i => if w3.Contains i then savings i (p₃ i) else 0)
    (fun i => if w4.Contains i then savings i (p₄ i) else 0)
    (fun i => savings i (combine p₁ p₂ p₃ p₄ i)) (fun i _ => by
      by_cases hs₁ : i.1.val < 2008
      · have hn₂ : ¬ w2.Contains i := by simp [w2, Window.Contains]; omega
        have hn₃ : ¬ w3.Contains i := by simp [w3, Window.Contains]; omega
        have hn₄ : ¬ w4.Contains i := by simp [w4, Window.Contains]; omega
        simp only [combine, hs₁, ite_true, hn₂, hn₃, hn₄, ite_false, add_zero]
        split <;> simp
      · have hn₁ : ¬ w1.Contains i := by simp [w1, Window.Contains, hs₁]
        by_cases hs₂ : i.1.val < 3012
        · have hn₃ : ¬ w3.Contains i := by simp [w3, Window.Contains]; omega
          have hn₄ : ¬ w4.Contains i := by simp [w4, Window.Contains]; omega
          simp only [combine, hs₁, hs₂, ite_false, ite_true, hn₁, hn₃, hn₄, zero_add, add_zero]
          split <;> simp
        · have hn₂ : ¬ w2.Contains i := by simp [w2, Window.Contains, hs₂]
          by_cases hs₃ : i.1.val < 3514
          · have hn₄ : ¬ w4.Contains i := by simp [w4, Window.Contains]; omega
            simp only [combine, hs₁, hs₂, hs₃, ite_false, ite_true, hn₁, hn₂, hn₄, zero_add, add_zero]
            split <;> simp
          · have hn₃ : ¬ w3.Contains i := by simp [w3, Window.Contains, hs₃]
            simp only [combine, hs₁, hs₂, hs₃, ite_false, hn₁, hn₂, hn₃, zero_add]
            split <;> simp)
end K1_13_2_3
end

end Merged_Fast022

-- merged module PortFoundation
section Merged_PortFoundation
set_option Elab.async false
set_option autoImplicit true
section
namespace CJ0
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
abbrev K := FrobeniusLocator.Native.K
abbrev Node := FrobeniusLocator.Native.I
abbrev node := ProximityPrize.Benchmark.IRSProfile.domain
abbrev p : ℕ := 2130706433
abbrev n : ℕ := 262144
abbrev k : ℕ := 131072
abbrev N : ℕ := 131071
abbrev Jet := Sigma fun _ : ℕ => Sigma fun _ : ℕ => ℕ
def Jet.a (j : Jet) : ℕ := j.2.2
def Jet.b (j : Jet) : ℕ := j.2.1
def Jet.c (j : Jet) : ℕ := j.1
def Jet.q (j : Jet) : ℕ := j.a + j.b + j.c
def Jet.v (j : Jet) : ℕ := j.b + 2 * j.c
structure Source where
  m : ℕ
  B : ℕ
  J : ℕ
  C : ℕ
  E : Finset Jet
def fullBox (B J C : ℕ) : Finset Jet :=
  (Finset.range (C + 1)).sigma fun c =>
    (Finset.range (J - 2*c + 1)).sigma fun b => Finset.range (B - (b+c) + 1)
structure ShapeOK (s : Source) : Prop where
  multiplicity : 0 < s.m
  top_pos : 0 < s.C
  index_top : 2*s.C ≤ s.J
  total_index : s.J ≤ s.B
  characteristic : max N (s.B*(s.B-1)) < p
  support : ∀ j ∈ s.E, j.q ≤ s.B ∧ j.v ≤ s.J ∧ j.c ≤ s.C
  lower : ∀ j ∈ s.E, 0 < j.a → (⟨j.c, j.b, j.a-1⟩ : Jet) ∈ s.E
def errors (A : ℕ) := n - A
def gap (A : ℕ) := A - N
structure AgreementOK (A : ℕ) : Prop where
  gt_degree : N < A
  lt_length : A < n
  one_le_beta : gap A ≤ errors A
  beta_lt_two : errors A < 2 * gap A
def width (A : ℕ) (s : Source) (j : Jet) := s.m*A - N*j.q + j.v
abbrev ColumnIndex (A : ℕ) (s : Source) := (j : s.E) × Fin (width A s j.val)
def column (A : ℕ) (s : Source) (i : ColumnIndex A s) : SourceColumn 2 :=
  ⟨i.2.val, i.1.val.a, ![i.1.val.b, i.1.val.c]⟩
def Surplus (A : ℕ) (s : Source) (R : ℕ) : Prop :=
  n*R + N*(∑ j ∈ s.E, j.q) < s.m*A*s.E.card + ∑ j ∈ s.E, j.v
def originRank (A : ℕ) (s : Source) : ℕ :=
  (localConstraintMatrix s.m (fun _ : Unit => (0 : ZMod p)) (fun _ => 0) (column A s)).rank
def stackRank (A : ℕ) (s : Source) (w : Node → K) : ℕ :=
  (localConstraintMatrix s.m (fun i => node i) w (column A s)).rank
def blockRows (m q : ℕ) (g : ℤ) : Finset Jet :=
  ((Finset.range (q+1)).sigma fun c =>
    (Finset.range (q-c+1)).sigma fun b => {q-(b+c)}).filter fun j : Jet =>
      0 ≤ g + (j.v : ℤ) + 3*(j.a : ℤ) ∧ g + (j.v : ℤ) + 3*(j.a : ℤ) < (m : ℤ)
def blockCols (s : Source) (q : ℕ) (g : ℤ) : Finset Jet :=
  s.E.filter fun j => j.q = q ∧ 0 ≤ g + (j.v : ℤ)
def blockEntry (row col : Jet) : ZMod p :=
  if col.b ≤ row.b ∧ col.c ≤ row.c ∧ row.a + (row.b-col.b) + (row.c-col.c) = col.a
  then (-1)^(row.c-col.c) * (col.a.choose row.a : ℕ) * ((col.a-row.a).choose (row.b-col.b) : ℕ)
  else 0
def blockMatrix (s : Source) (q : ℕ) (g : ℤ) :
    Matrix (blockRows s.m q g) (blockCols s q g) (ZMod p) :=
  fun r c => blockEntry r.val c.val
def prefixRank (s : Source) (cut : ℕ) : ℕ :=
  ∑ q ∈ Finset.range cut, ∑ u ∈ Finset.range (s.m+s.J-q),
    (blockMatrix s q ((u : ℤ) - s.J)).rank
def SilentTail (s : Source) (cut : ℕ) : Prop :=
  ∀ j ∈ s.E, cut ≤ j.q → s.m ≤ j.a
def RankCertificate (A : ℕ) (s : Source) (R : ℕ) : Prop :=
  originRank A s ≤ R ∨ ∃ cut ≤ s.B+1, SilentTail s cut ∧ prefixRank s cut ≤ R
def t : ℕ := max (2*k-7) (k-2)
def t₁ : ℕ := 2*k-5
def a₀ (s : Source) := 1 + t*(s.B-1)
def D (s : Source) := t*(s.J-2) + k-1
def e (s : Source) := min (t*(s.C-1) + k-2) (D s / 2)
def R₂ (s : Source) :=
  (s.C*D s + e s*s.J - 2*s.C*e s)*(2*a₀ s - D s) +
    e s*(D s-e s)*(2*s.B-s.J)
def H (s : Source) := max s.B ((2*s.C-1)*s.B - s.C^2)
def I₁ (s : Source) := max s.J ((2*s.C-1)*s.J - 2*s.C^2)
def a₁ (s : Source) := 1+t₁*(H s-1)
def d₁ (s : Source) := min (a₁ s) (t₁*(I₁ s-1)+k-1)
def R₁ (s : Source) := H s*d₁ s + I₁ s*a₁ s - I₁ s*d₁ s
abbrev close (A : ℕ) (w : Node → K) := ReedSolomon.closePolynomialSet node w k A
def ScalarList (A cap : ℕ) : Prop :=
  ∀ w : Node → K, (close A w).Finite ∧ (close A w).ncard ≤ cap
def indexWeight {r : ℕ} : JetVariable r → ℕ := fun j => j.elim 0 Fin.val
def OrderTwo (s : Source) (Q : DifferentialPolynomial K 2) : Prop :=
  Q ≠ 0 ∧ jetTotalDegree Q ≤ s.B ∧ Q.weightedTotalDegree indexWeight ≤ s.J ∧
    jetDegree Q (Fin.last 2) ≤ s.C
def OrderOne (s : Source) (Q : DifferentialPolynomial K 1) : Prop :=
  Q ≠ 0 ∧ jetTotalDegree Q ≤ H s ∧ jetDegree Q (Fin.last 1) ≤ I₁ s
def RegularRoot {r : ℕ} (Q : DifferentialPolynomial K r) (f : (Polynomial K)) : Prop :=
  ∃ G : DifferentialPolynomial K r, Irreducible G ∧ G ∣ Q ∧
    differentialSpecialization G f = 0 ∧ differentialSpecialization (separant G (Fin.last r)) f ≠ 0
abbrev FX := FractionRing (Polynomial K)
abbrev Geo := AlgebraicClosure FX
abbrev CoeffRing := MvPolynomial (Fin k) Geo
abbrev InitialRing (r : ℕ) := MvPolynomial (Fin (r+1)) Geo
def embed : K →+* Geo :=
  (algebraMap FX Geo).comp ((algebraMap (Polynomial K) FX).comp Polynomial.C)
def center : Geo := algebraMap FX Geo (algebraMap (Polynomial K) FX Polynomial.X)
def coeffPoint (f : (Polynomial K)) (i : Fin k) : Geo := embed (f.coeff i.val)
def readJet (y : Fin k → Geo) (j : ℕ) : Geo :=
  ∑ i : Fin k, (i.val.choose j : Geo) * center^(i.val-j) * y i
structure Chart (r : ℕ) where
  equation : InitialRing r
  denominator : InitialRing r
  numerator : Fin k → InitialRing r
def Chart.locus {r} (T : Chart r) : Set (Fin (r+1) → Geo) :=
  {u | MvPolynomial.eval u T.equation = 0 ∧ MvPolynomial.eval u T.denominator ≠ 0}
def Chart.output {r} (T : Chart r) (u : Fin (r+1) → Geo) (i : Fin k) : Geo :=
  MvPolynomial.eval u (T.numerator i) / MvPolynomial.eval u T.denominator
def Chart.imageSet {r} (T : Chart r) := T.output '' T.locus
def Chart.ideal {r} (T : Chart r) : Ideal CoeffRing := MvPolynomial.vanishingIdeal Geo T.imageSet
structure ChartOK {r} (T : Chart r) : Prop where
  irreducible : Irreducible T.equation
  nonvanishing : ¬ T.equation ∣ T.denominator
  recover : ∀ u ∈ T.locus, ∀ j : Fin (r+1), readJet (T.output u) j.val = u j
structure Family (r : ℕ) where
  count : ℕ
  chart : Fin count → Chart r
def inBand₁ (s : Source) (P : InitialRing 1) : Prop :=
  P.totalDegree ≤ a₁ s ∧ P.degreeOf (Fin.last 1) ≤ d₁ s
structure Family₁ (s : Source) (F : Family 1) : Prop where
  count : F.count ≤ H s
  chart_ok : ∀ i, ChartOK (F.chart i)
  total : (∑ i, (F.chart i).equation.totalDegree) ≤ H s
  index : (∑ i, (F.chart i).equation.degreeOf (Fin.last 1)) ≤ I₁ s
  bands : ∀ i, inBand₁ s (F.chart i).denominator ∧ ∀ j, inBand₁ s ((F.chart i).numerator j)
def CoversRegular {r} (F : Family r) (Q : DifferentialPolynomial K r) : Prop :=
  ∀ f : (Polynomial K), f.degree < k → RegularRoot Q f → ∃ i, coeffPoint f ∈ (F.chart i).imageSet
structure ImageDegrees {r} (F : Family r) (budget : ℕ) : Prop where
  prime : ∀ i, (F.chart i).ideal.IsPrime
  dimension : ∀ i, (MvPolynomial.affineHilbertPolynomial (F.chart i).ideal).natDegree = r
  total : (∑ i, MvPolynomial.affineDegree (F.chart i).ideal) ≤ (budget : ℚ)
end
end CJ0
end
section
namespace CJ0
noncomputable section
open Finset
open scoped BigOperators
theorem mem_fullBox {B J C : ℕ} (hBJ : J ≤ B) (hJC : 2*C ≤ J) (j : Jet) :
    j ∈ fullBox B J C ↔ j.q ≤ B ∧ j.v ≤ J ∧ j.c ≤ C := by
  rcases j with ⟨c, b, a⟩
  simp only [fullBox, mem_sigma, mem_range, Jet.q, Jet.v, Jet.c, Jet.b, Jet.a]
  omega
end
end CJ0
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace P0
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open FrobeniusLocator
open ProximityPrize.Benchmark
open scoped BigOperators NNReal
abbrev K := Native.K
abbrev I := Native.I
abbrev Words := Fin 2 → I → K
abbrev node := IRSProfile.domain
abbrev p := Native.p
abbrev blockLength : ℕ := 262144
abbrev k : ℕ := 131072
abbrev agreement : ℕ := 180217
abbrev t : ℕ := blockLength - agreement
abbrev L : ℕ := agreement - k
abbrev frontLimit : ℕ := 16
abbrev heightCap : ℕ := t + 1 - L - (frontLimit + 1)
abbrev lowCutoff : ℤ := 2480
abbrev Frac := GenericLayer.GenericField K
abbrev Bivar := Polynomial (Polynomial K)
structure BadMark (u : Words) (γ : K) where
  support : Finset I
  decoder : (Polynomial K)
  agreement : P0.agreement ≤ support.card
  degree : decoder.degree < k
  hits : ∀ i ∈ support, decoder.eval (node i) = u 0 i + γ * u 1 i
  nonjoint : ¬ (ExtendsOn node (u 0) k support ∧ ExtendsOn node (u 1) k support)
def ordinary (u : Words) := hankel node (u 0) (u 1) L t
def twoBlock (u : Words) := stacked p node (u 0) (u 1) L t
def firstRank (u : Words) := GenericLayer.genericRank (ordinary u)
def stackRank (u : Words) := GenericLayer.genericRank (twoBlock u)
def nullity (u : Words) := GenericLayer.genericNullity (twoBlock u)
def Normal (u : Words) (γ : K) : Prop :=
  ((twoBlock u).map (evalRingHom γ)).rank = stackRank u
def TypeAtMostOne (u : Words) : Prop :=
  Principal.TypeOneSyndromes node (u 0) (u 1) k p
def HomogeneousPrincipal (u : Words) : Prop :=
  ∃ (a : ℕ) (g : (Polynomial Frac)), g ≠ 0 ∧ g.natDegree ≤ a ∧ a ≤ t ∧
    ∀ P : (Polynomial Frac), P.natDegree ≤ t →
      (((twoBlock u).map (algebraMap (Polynomial K) Frac)).mulVec (fun i => P.coeff i.val) = 0 ↔
        ∃ Q : (Polynomial Frac), Q.natDegree ≤ t - a ∧ P = g * Q)
def coefficientBlocks {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (p : ℕ) (x u v : ι → F) (l t : ℕ) : Matrix (Fin 4 × Fin l) (Fin (t + 1)) F :=
  fun i j =>
    if i.1 = 0 then syndrome x u (i.2.val + j.val) else
    if i.1 = 1 then syndrome x v (i.2.val + j.val) else
    if i.1 = 2 then syndrome x u (i.2.val + j.val) ^ p else
      syndrome x v (i.2.val + j.val) ^ p
abbrev coefficientStack (u : Words) := coefficientBlocks p node (u 0) (u 1) L t
def ConstantKernel (u : Words) : Prop :=
  stackRank u = (coefficientStack u).rank
def FrontRemainder (u : Words) : Prop :=
  frontLimit < nullity u ∧ firstRank u = L ∧ ¬ TypeAtMostOne u ∧
    ¬ HomogeneousPrincipal u ∧ ¬ ConstantKernel u
structure TwoActive (u : Words) where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a ≤ b
  active : b ≤ t
  inactive : t < c
  top : c ≤ k
  degreeSum : a + b + c = 2 * k + 2
  nullitySum : nullity u + a + b = 2 * (t + 1)
  level : Strata.HasLevelHilbertFunction
    (fun s j => algebraMap (Polynomial K) Frac (Principal.parameterSyndromes p node (u 0) (u 1) s j))
    k a b c
def TwoActive.height {u : Words} (T : TwoActive u) := (k + 1) - T.c
abbrev Relation {u : Words} (T : TwoActive u) :=
  Strata.PolynomialRelationCertificate p node (u 0) (u 1) k T.height
def leftU {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (0, j))
def leftV {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (1, j))
def fixedNodes {u : Words} {T : TwoActive u} (R : Relation T) : Finset I := by
  classical
  exact Finset.univ.filter fun i =>
    (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0
def extendSeed (U : Bivar) : (Polynomial Frac) :=
  U.map (algebraMap (Polynomial K) Frac)
def IsCommonGCD {F : Type} [Field F] (G U V : (Polynomial F)) : Prop :=
  G ≠ 0 ∧ G ∣ U ∧ G ∣ V ∧ ∀ H : (Polynomial F), H ∣ U → H ∣ V → H ∣ G
def atSlope (P : Bivar) (γ : K) : (Polynomial K) := P.map (evalRingHom γ)
def seed : Bivar := Polynomial.C (R := (Polynomial K)) (Polynomial.X (R := K))
def liftX (P : (Polynomial K)) : Bivar := P.map Polynomial.C
def twist : K →+* K := frobenius K p
def amplitudeDegree (a₀ a₁ : (Polynomial K)) : ℕ := max a₀.natDegree a₁.natDegree
def sixNorm (a : (Polynomial K)) : (Polynomial K) :=
  ∏ j : Fin 6, a.map (iterateFrobenius K p j.val)
structure Reduction (u : Words) (T : TwoActive u) (R : Relation T) where
  U : Bivar
  V : Bivar
  output : Bivar
  height : ℕ
  height_eq : height + (fixedNodes R).card = T.height
  max_degree : max U.natDegree V.natDegree = height
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  coprime : IsCoprime (extendSeed U) (extendSeed V)
  U_factor : leftU R = liftX (locator node (fixedNodes R)) * U
  V_factor : leftV R = liftX (locator node (fixedNodes R)) * V
  output_factor : R.output = liftX (locator node (fixedNodes R)) * output
  output_degree : output.degree < (k + height : ℕ)
  deleted_error : ∀ γ, Normal u γ → ∀ M : BadMark u γ, ∀ i ∈ fixedNodes R,
    M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i
def columnRank (U V : Bivar) : ℕ :=
  Module.finrank Frac (Submodule.span Frac (Set.range fun j : Fin 4 =>
    extendSeed (Polynomial.Bivariate.swap
      (if j = 0 then U else if j = 1 then seed * U else if j = 2 then V else seed ^ p * V))))
def _root_.P0_4.columnRankAt (q : ℕ) (U V : Bivar) : ℕ :=
  Module.finrank Frac (Submodule.span Frac (Set.range fun j : Fin 4 =>
    extendSeed (Polynomial.Bivariate.swap
      (if j = 0 then U else if j = 1 then seed * U else if j = 2 then V else seed ^ q * V))))
def threeU (a : (Polynomial K)) (β : Fin 2 → (Polynomial K)) : Bivar :=
  liftX a * (liftX ((β 0).map twist) + seed ^ p * liftX ((β 1).map twist))
def _root_.P0_4.threeUAt (q : ℕ) (a : (Polynomial K)) (β : Fin 2 → (Polynomial K)) : Bivar :=
  liftX a * (liftX ((β 0).map twist) + seed ^ q * liftX ((β 1).map twist))
def _root_.P0_5.threeUAt (q : ℕ) (a : (Polynomial K)) (β : Fin 2 → (Polynomial K)) : Bivar :=
  liftX a * (liftX ((β 0).map twist) + seed ^ q * liftX ((β 1).map twist))
def threeV (b : (Polynomial K)) (α : Fin 2 → (Polynomial K)) : Bivar :=
  -(liftX b * (liftX (α 0) + seed * liftX (α 1)))
def sameDirection (U V U' V' : Bivar) : Prop := U * V' = V * U'
def relationOn (u : Words) (deleted : Finset I) (U V output : Bivar) : Prop :=
  ∀ i ∉ deleted,
    U.eval (C (node i)) * (C (u 0 i) + Polynomial.X (R := K) * C (u 1 i)) +
    V.eval (C (node i)) * (C (u 0 i ^ p) + Polynomial.X (R := K) ^ p * C (u 1 i ^ p)) =
      output.eval (C (node i))
def _root_.P0_4.relationOnAt (q : ℕ) (u : Words) (deleted : Finset I) (U V output : Bivar) : Prop :=
  ∀ i ∉ deleted,
    U.eval (C (node i)) * (C (u 0 i) + Polynomial.X (R := K) * C (u 1 i)) +
    V.eval (C (node i)) * (C (u 0 i ^ q) + Polynomial.X (R := K) ^ q * C (u 1 i ^ q)) =
      output.eval (C (node i))
def _root_.P0_5.relationOnAt (q : ℕ) (u : Words) (deleted : Finset I) (U V output : Bivar) : Prop :=
  ∀ i ∉ deleted,
    U.eval (C (node i)) * (C (u 0 i) + Polynomial.X (R := K) * C (u 1 i)) +
    V.eval (C (node i)) * (C (u 0 i ^ q) + Polynomial.X (R := K) ^ q * C (u 1 i ^ q)) =
      output.eval (C (node i))
structure RankThree (u : Words) (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) where
  rank_eq : columnRank D.U D.V = 3
  α : Fin 2 → (Polynomial K)
  β : Fin 2 → (Polynomial K)
  a : (Polynomial K)
  b : (Polynomial K)
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  α_primitive : IsCoprime (α 0) (α 1)
  β_primitive : IsCoprime (β 0) (β 1)
  first_degree : a.natDegree + amplitudeDegree (β 0) (β 1) ≤ D.height
  second_degree : b.natDegree + amplitudeDegree (α 0) (α 1) ≤ D.height
  same_direction : sameDirection D.U D.V (threeU a β) (threeV b α)
  output : Bivar
  output_degree : output.degree < (k + D.height : ℕ)
  nodes : relationOn u (fixedNodes R) (threeU a β) (threeV b α) output
structure AnchorModel (u : Words) (deleted : Finset I) where
  shift : K
  pencil₀ : (Polynomial K)
  pencil₁ : (Polynomial K)
  pencil₀_degree : pencil₀.degree < k
  pencil₁_degree : pencil₁.degree < k
  E : (Polynomial K)
  factor : (Polynomial K)
  Q : (Polynomial K)
  A₀ : (Polynomial K)
  A₁ : (Polynomial K)
  word : I → K
  word_fixed : ∀ i, twist (word i) = word i
  word_deleted : ∀ i ∈ deleted, word i = 0
  E_monic : E.Monic
  E_nodes : ∀ i, E.eval (node i) ≠ 0
  factor_nodes : ∀ i ∉ deleted, factor.eval (node i) ≠ 0
  coprime_factor : IsCoprime E factor
  offset_proper : Q.degree < E.degree
  offset_reduced : IsCoprime Q E
  adjacent_coprime : IsCoprime E (E.map twist)
  amplitudes_primitive : IsCoprime A₀ A₁
  first_amplitude_unit : IsCoprime A₀ E
  height_bound : E.natDegree + amplitudeDegree A₀ A₁ ≤ heightCap
  first_word : ∀ i ∉ deleted,
    E.eval (node i) * (u 0 i + shift * u 1 i - pencil₀.eval (node i)) =
      factor.eval (node i) * A₀.eval (node i) * word i
  second_word : ∀ i ∉ deleted,
    E.eval (node i) * (u 1 i - pencil₁.eval (node i)) =
      Q.eval (node i) + factor.eval (node i) * A₁.eval (node i) * word i
def AnchorModel.overhead {u deleted} (M : AnchorModel u deleted) : ℤ :=
  (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁
def AnchorModel.label {u deleted} (M : AnchorModel u deleted) (γ : K) : K :=
  γ - M.shift
def AnchorModel.amplitude {u deleted} (M : AnchorModel u deleted) (γ : K) : (Polynomial K) :=
  M.A₀ + Polynomial.C (M.label γ) * M.A₁
def AnchorModel.decoder {u deleted} (M : AnchorModel u deleted) {γ : K}
    (B : BadMark u γ) : (Polynomial K) :=
  B.decoder - M.pencil₀ - Polynomial.C (M.label γ) * M.pencil₁
structure AnchorMark {u deleted} (M : AnchorModel u deleted) (γ : K) (S : (Polynomial K)) where
  bad : BadMark u γ
  avoids_deleted : Disjoint bad.support deleted
  scalar_fixed : S.map twist = S
  scalar_degree : S = 0 ∨ (S.natDegree : ℤ) ≤ (k : ℤ) - 1 + M.overhead
  scalar_hits : ∀ i ∈ bad.support, S.eval (node i) = M.word i
  pole_unit : IsCoprime (M.amplitude γ) M.E
  identity : M.E * M.decoder bad - Polynomial.C (M.label γ) * M.Q =
    M.factor * M.amplitude γ * S
structure AnchoredFamily {u deleted} (M : AnchorModel u deleted) (Γ : Finset K) where
  scalar : K → (Polynomial K)
  mark : ∀ γ ∈ Γ, AnchorMark M γ (scalar γ)
  distinct : Set.InjOn scalar (Γ : Set K)
def highPrefix (w : ℤ) : ℕ :=
  if w ≤ 3554 then 72330561486509196
  else if w ≤ 8249 then 83625638374831363
  else if w ≤ 23999 then 88272853155571659
  else 94479354514532614
end
end P0
end
section
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
namespace P0
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem
open FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
theorem dyadic_mul {a i j x y u v z w e s : ℕ}
    (hi : a ^ i ≤ x * 2 ^ u) (hj : a ^ j ≤ y * 2 ^ v)
    (hc : x * y ≤ z * 2 ^ w) (he : i + j = e) (hs : u + v + w = s) :
    a ^ e ≤ z * 2 ^ s := by
  subst e
  subst s
  calc
    a ^ (i + j) = a ^ i * a ^ j := pow_add ..
    _ ≤ (x * 2 ^ u) * (y * 2 ^ v) := Nat.mul_le_mul hi hj
    _ = (x * y) * 2 ^ (u + v) := by rw [pow_add]; ac_rfl
    _ ≤ (z * 2 ^ w) * 2 ^ (u + v) := Nat.mul_le_mul_right _ hc
    _ = z * (2 ^ (u + v) * 2 ^ w) := by ac_rfl
    _ = z * 2 ^ (u + v + w) := congrArg (z * ·) (pow_add (2 : ℕ) (u + v) w).symm
end
end P0
end

end Merged_PortFoundation
