import Mathlib.Algebra.AffineMonoid.UniqueSums
import ProximityPrize.SubmissionLower.Fast015
import ProximityPrize.SubmissionLower.Fast017

set_option Elab.async true
-- merged module: PortFoundation
section
set_option Elab.async true

-- merged module Fast022
section Merged_Fast022
set_option Elab.async true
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
private theorem baseline_le_target (i : BlockIndex) :
    baseline i ≤ (targetCount (initialFlag i)).toNat := by
  have hk : kernelLower (initialFlag i) = oldCount (initialFlag i) - targetCount (initialFlag i) := by
    simp [kernelLower, initialFlag]
  unfold baseline blockBound
  dsimp
  split
  · exact Nat.zero_le _
  · apply Int.toNat_le_toNat
    apply (min_le_right _ _).trans
    have hm : kernelLower (initialFlag i) ≤ max 0 (max (kernelLower (initialFlag i))
        (kernelLower (residualFlag (initialFlag i) (fun _ => 0)))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
private theorem targetCount_low (s : Fin 4013) (j : Fin 4650) (hs : s.val < 551) :
    targetCount (initialFlag (s,j)) = cumulative (s.val : ℤ) (4649 - (s.val : ℤ) - j.val) -
      cumulative (s.val : ℤ) (1649 - (j.val : ℤ)) := by
  simp only [targetCount, initialFlag, offset, min_eq_left (show (s.val : ℤ) ≤ 1650 by omega)]
  rw [show 3000 - (s.val : ℤ) - ((j.val : ℤ) - 1650) - 1 -
    (-((j.val : ℤ) - 1650)) + s.val = (2999 : ℤ) by ring]
  norm_num only [Int.reduceLT, ite_false, Int.reduceDiv]
  rw [min_eq_left (show (s.val : ℤ) ≤ 749 by omega)]
  have hz (u : ℤ) : cumulative ((s.val : ℤ) - ((s.val : ℤ) + 1)) u = 0 := by
    simp [cumulative, show (s.val : ℤ) - ((s.val : ℤ) + 1) = -1 by ring]
  simp only [hz, sub_zero, add_zero]
  congr 1 <;> congr 1 <;> ring
private theorem sum_reverse_truncate (d a n : ℕ) (ha : a < n) :
    (∑ j ∈ Finset.range n, cumulative (d : ℤ) ((a : ℤ) - (j : ℤ))) =
      ∑ j ∈ Finset.range (a + 1), cumulative (d : ℤ) j := by
  calc
    _ = ∑ j ∈ Finset.range (a + 1), cumulative (d : ℤ) ((a : ℤ) - (j : ℤ)) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hja
      have hlt : (a : ℤ) - (j : ℤ) < 0 := by rw [Finset.mem_range] at hja; omega
      simp [cumulative, hlt]
    _ = _ := by
      conv_rhs => rw [← Finset.sum_range_reflect (fun j => cumulative (d : ℤ) (j : ℤ)) (a+1)]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      have hja := Finset.mem_range.mp hj
      rw [show a + 1 - 1 - j = a - j by omega, Nat.cast_sub (by omega)]
private theorem sum_target_low (s : Fin 4013) (hs : s.val < 551) :
    (∑ j : Fin 4650, targetCount (initialFlag (s,j))) =
      ((3000 - s.val : ℕ) : ℤ) * cumulative (s.val : ℤ) (3 * s.val) := by
  simp_rw [targetCount_low s _ hs]
  rw [Finset.sum_sub_distrib,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => cumulative (s.val : ℤ) (4649 - (s.val : ℤ) - j)),
    Fin.sum_univ_eq_sum_range (fun j : ℕ => cumulative (s.val : ℤ) (1649 - (j : ℤ)))]
  rw [show (4649 : ℤ) - (s.val : ℤ) = ((4649 - s.val : ℕ) : ℤ) by omega]
  rw [sum_reverse_truncate _ _ _ (by omega)]
  have hr := sum_reverse_truncate s.val 1649 4650 (by decide)
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr]
  rw [show 4649 - s.val + 1 = 1650 + (3000 - s.val) by omega, Finset.sum_range_add]
  rw [add_sub_cancel_left]
  have heq (j : ℕ) : cumulative (s.val : ℤ) ((1650 + j : ℕ) : ℤ) =
      cumulative (s.val : ℤ) (3 * s.val) := by
    rw [cumulative_eq_raw, cumulative_eq_raw, min_self, min_eq_right (by omega)]
  simp_rw [heq]
  simp
private theorem bound_grade_low (s : Fin 4013) (hs : s.val < 551) :
    (∑ j : Fin 4650, baseline (s,j)) ≤ (3000 - s.val) *
      (cumulative (s.val : ℤ) (3 * s.val)).toNat := by
  have hn (j : Fin 4650) : 0 ≤ targetCount (initialFlag (s,j)) := by
    rw [targetCount_low s j hs]
    exact sub_nonneg.mpr (cumulative_mono _ (by omega))
  have hc : 0 ≤ cumulative (s.val : ℤ) (3 * s.val) := by
    apply le_trans _ (cumulative_mono (s.val) (show -1 ≤ 3 * (s.val : ℤ) by omega))
    simp [cumulative]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4650)))
    (fun j _ => baseline_le_target (s,j))
  refine h.trans ?_
  exact_mod_cast (show ((∑ j : Fin 4650, (targetCount (initialFlag (s,j))).toNat : ℕ) : ℤ) ≤
    (((3000 - s.val) * (cumulative (s.val : ℤ) (3 * s.val)).toNat : ℕ) : ℤ) by
      rw [Nat.cast_sum, Nat.cast_mul]
      simp_rw [Int.toNat_of_nonneg (hn _)]
      rw [Int.toNat_of_nonneg hc, sum_target_low s hs])
private def gradeTotal (s : ℕ) : ℕ :=
  (3000 - s) * (cumulative (s : ℤ) (3 * s)).toNat
private def lowTotal : ℕ → ℕ
  | 0 => 0
  | n + 1 => lowTotal n + gradeTotal n
private theorem lowTotal_eq (n : ℕ) : lowTotal n = ∑ j ∈ Finset.range n, gradeTotal j := by
  induction n with
  | zero => simp [lowTotal]
  | succ n ih => rw [lowTotal, Finset.sum_range_succ, ih]
private def auxLowChunk (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | count + 1 => auxLowChunk start count + gradeTotal (start + count)
private theorem auxLowChunk_eq (start count : ℕ) :
    lowTotal (start + count) = lowTotal start + auxLowChunk start count := by
  induction count with
  | zero => simp [auxLowChunk]
  | succ count ih => rw [Nat.add_succ, lowTotal, auxLowChunk, ih, Nat.add_assoc]
private theorem auxLowChunk_extend {start count initial delta : ℕ}
    (hi : lowTotal start = initial) (hd : auxLowChunk start count = delta) :
    lowTotal (start + count) = initial + delta :=
  (auxLowChunk_eq start count).trans (congrArg₂ Nat.add hi hd)
private theorem auxLow_total_0 : lowTotal 0 = 0 := rfl
private theorem auxLow_total_16 : lowTotal 16 = 11581488 :=
  auxLowChunk_extend (count := 16) (delta := 11581488) auxLow_total_0 (by decide +kernel)
private theorem auxLow_total_32 : lowTotal 32 = 155781472 :=
  auxLowChunk_extend (count := 16) (delta := 144199984) auxLow_total_16 (by decide +kernel)
private theorem auxLow_total_48 : lowTotal 48 = 740303760 :=
  auxLowChunk_extend (count := 16) (delta := 584522288) auxLow_total_32 (by decide +kernel)
private theorem auxLow_total_64 : lowTotal 64 = 2260809408 :=
  auxLowChunk_extend (count := 16) (delta := 1520505648) auxLow_total_48 (by decide +kernel)
private theorem auxLow_total_80 : lowTotal 80 = 5396722416 :=
  auxLowChunk_extend (count := 16) (delta := 3135913008) auxLow_total_64 (by decide +kernel)
private theorem auxLow_total_96 : lowTotal 96 = 11007035424 :=
  auxLowChunk_extend (count := 16) (delta := 5610313008) auxLow_total_80 (by decide +kernel)
private theorem auxLow_total_112 : lowTotal 112 = 20126115408 :=
  auxLowChunk_extend (count := 16) (delta := 9119079984) auxLow_total_96 (by decide +kernel)
private theorem auxLow_total_128 : lowTotal 128 = 33959509376 :=
  auxLowChunk_extend (count := 16) (delta := 13833393968) auxLow_total_112 (by decide +kernel)
private theorem auxLow_total_144 : lowTotal 144 = 53879750064 :=
  auxLowChunk_extend (count := 16) (delta := 19920240688) auxLow_total_128 (by decide +kernel)
private theorem auxLow_total_160 : lowTotal 160 = 81422161632 :=
  auxLowChunk_extend (count := 16) (delta := 27542411568) auxLow_total_144 (by decide +kernel)
private theorem auxLow_total_176 : lowTotal 176 = 118280665360 :=
  auxLowChunk_extend (count := 16) (delta := 36858503728) auxLow_total_160 (by decide +kernel)
private theorem auxLow_total_192 : lowTotal 192 = 166303585344 :=
  auxLowChunk_extend (count := 16) (delta := 48022919984) auxLow_total_176 (by decide +kernel)
private theorem auxLow_total_208 : lowTotal 208 = 227489454192 :=
  auxLowChunk_extend (count := 16) (delta := 61185868848) auxLow_total_192 (by decide +kernel)
private theorem auxLow_total_224 : lowTotal 224 = 303982818720 :=
  auxLowChunk_extend (count := 16) (delta := 76493364528) auxLow_total_208 (by decide +kernel)
private theorem auxLow_total_240 : lowTotal 240 = 398070045648 :=
  auxLowChunk_extend (count := 16) (delta := 94087226928) auxLow_total_224 (by decide +kernel)
private theorem auxLow_total_256 : lowTotal 256 = 512175127296 :=
  auxLowChunk_extend (count := 16) (delta := 114105081648) auxLow_total_240 (by decide +kernel)
private theorem auxLow_total_272 : lowTotal 272 = 648855487280 :=
  auxLowChunk_extend (count := 16) (delta := 136680359984) auxLow_total_256 (by decide +kernel)
private theorem auxLow_total_288 : lowTotal 288 = 810797786208 :=
  auxLowChunk_extend (count := 16) (delta := 161942298928) auxLow_total_272 (by decide +kernel)
private theorem auxLow_total_304 : lowTotal 304 = 1000813727376 :=
  auxLowChunk_extend (count := 16) (delta := 190015941168) auxLow_total_288 (by decide +kernel)
private theorem auxLow_total_320 : lowTotal 320 = 1221835862464 :=
  auxLowChunk_extend (count := 16) (delta := 221022135088) auxLow_total_304 (by decide +kernel)
private theorem auxLow_total_336 : lowTotal 336 = 1476913397232 :=
  auxLowChunk_extend (count := 16) (delta := 255077534768) auxLow_total_320 (by decide +kernel)
private theorem auxLow_total_352 : lowTotal 352 = 1769207997216 :=
  auxLowChunk_extend (count := 16) (delta := 292294599984) auxLow_total_336 (by decide +kernel)
private theorem auxLow_total_368 : lowTotal 368 = 2101989593424 :=
  auxLowChunk_extend (count := 16) (delta := 332781596208) auxLow_total_352 (by decide +kernel)
private theorem auxLow_total_384 : lowTotal 384 = 2478632188032 :=
  auxLowChunk_extend (count := 16) (delta := 376642594608) auxLow_total_368 (by decide +kernel)
private theorem auxLow_total_400 : lowTotal 400 = 2902609660080 :=
  auxLowChunk_extend (count := 16) (delta := 423977472048) auxLow_total_384 (by decide +kernel)
private theorem auxLow_total_416 : lowTotal 416 = 3377491571168 :=
  auxLowChunk_extend (count := 16) (delta := 474881911088) auxLow_total_400 (by decide +kernel)
private theorem auxLow_total_432 : lowTotal 432 = 3906938971152 :=
  auxLowChunk_extend (count := 16) (delta := 529447399984) auxLow_total_416 (by decide +kernel)
private theorem auxLow_total_448 : lowTotal 448 = 4494700203840 :=
  auxLowChunk_extend (count := 16) (delta := 587761232688) auxLow_total_432 (by decide +kernel)
private theorem auxLow_total_464 : lowTotal 464 = 5144606712688 :=
  auxLowChunk_extend (count := 16) (delta := 649906508848) auxLow_total_448 (by decide +kernel)
private theorem auxLow_total_480 : lowTotal 480 = 5860568846496 :=
  auxLowChunk_extend (count := 16) (delta := 715962133808) auxLow_total_464 (by decide +kernel)
private theorem auxLow_total_496 : lowTotal 496 = 6646571665104 :=
  auxLowChunk_extend (count := 16) (delta := 786002818608) auxLow_total_480 (by decide +kernel)
private theorem auxLow_total_512 : lowTotal 512 = 7506670745088 :=
  auxLowChunk_extend (count := 16) (delta := 860099079984) auxLow_total_496 (by decide +kernel)
private theorem auxLow_total_528 : lowTotal 528 = 8444987985456 :=
  auxLowChunk_extend (count := 16) (delta := 938317240368) auxLow_total_512 (by decide +kernel)
private theorem auxLow_total_544 : lowTotal 544 = 9465707413344 :=
  auxLowChunk_extend (count := 16) (delta := 1020719427888) auxLow_total_528 (by decide +kernel)
private theorem lowTotal_check : lowTotal 551 = 9939265602560 :=
  auxLowChunk_extend (count := 7) (delta := 473558189216) auxLow_total_544 (by decide +kernel)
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
theorem baseline_low : baselineSum 0 551 ≤ 9939265602560 := by
  unfold baselineSum baselineSumOn
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [zero_le, true_and]
  calc
    _ ≤ ∑ s : Fin 4013, if s.val < 551 then gradeTotal s else 0 := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s.val < 551
      · simpa only [ite_eq_left hs, gradeTotal] using bound_grade_low s hs
      · simp [hs]
    _ = ∑ j ∈ Finset.range 551, gradeTotal j := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < 551 then gradeTotal j else 0)]
      exact sum_cutoff gradeTotal (by decide)
    _ = _ := (lowTotal_eq _).symm.trans lowTotal_check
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
set_option Elab.async true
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

end

-- merged module: LocalFrobenius6978
section
set_option Elab.async true
set_option autoImplicit true
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978LocalFrobenius
noncomputable section
open Polynomial K1 FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators
theorem eval_unit_of_dvd {P Q : (Polynomial K)} (h : P ∣ Q) {a : K}
    (hu : Q.eval a ≠ 0) : P.eval a ≠ 0 := by
  obtain ⟨L, rfl⟩ := h
  rw [eval_mul] at hu
  exact left_ne_zero_of_mul hu
private def conjugate : ℕ → (Polynomial K) → (Polynomial K)
  | 0, P => P
  | n+1, P => (conjugate n P).map twist
private theorem conjugate_six (P : (Polynomial K)) : conjugate 6 P = P := by
  have iter (n : ℕ) : conjugate n P = P.map (iterateFrobenius K p n) := by
    induction n with
    | zero => simp [conjugate]
    | succ n ih =>
      rw [conjugate, ih, map_map, add_comm n 1,
        iterateFrobenius_add K p 1 n, iterateFrobenius_one, twist]
  have card : Fintype.card K = p^6 := KoalaBear.card_ext6
  have hs : iterateFrobenius K p 6 = RingHom.id K := by
    apply RingHom.ext
    intro x
    change x ^ p ^ 6 = x
    rw [← card]
    exact FiniteField.pow_card x
  rw [iter, hs, map_id]
theorem twist_node (i : I) : twist (node i) = node i := Native.native_domain_fixed i
theorem eval_twist (P : (Polynomial K)) (i : I) : (P.map twist).eval (node i) = twist (P.eval (node i)) :=
  Strata.eval_coefficient_map twist P (node i) (twist_node i)
private theorem conjugate_nodes {W : (Polynomial K)} (hu : ∀ i, W.eval (node i) ≠ 0)
    (n : ℕ) (i : I) : (conjugate n W).eval (node i) ≠ 0 := by
  induction n with
  | zero => exact hu i
  | succ n ih => rw [conjugate, eval_twist]; exact (map_ne_zero twist).mpr ih
private theorem conjugate_dvd {W T : (Polynomial K)} (h : W ∣ T) (ht : T.map twist = T)
    (n : ℕ) : conjugate n W ∣ T := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [conjugate, ← ht]
    exact Polynomial.map_dvd twist ih
theorem invariant_multiple (W : (Polynomial K)) (hu : ∀ i, W.eval (node i) ≠ 0) :
    ∃ L C₀ : (Polynomial K), L = W * C₀ ∧ L.map twist = L ∧ (∀ i, L.eval (node i) ≠ 0) ∧
      ∀ N : (Polynomial K), (W*N).map twist = W*N → ∃ S : (Polynomial K), S.map twist = S ∧ N = C₀*S := by
  classical
  let f := fun j : Fin 6 => conjugate j.val W
  let rawL := Finset.univ.lcm f
  let L := normalize rawL
  have hdiv (j : Fin 6) : f j ∣ L :=
    dvd_normalize_iff.mpr (Finset.dvd_lcm (Finset.mem_univ j))
  have hnode (i : I) : L.eval (node i) ≠ 0 := by
    apply eval_unit_of_dvd (normalize_dvd_iff.mpr (Finset.lcm_dvd_prod Finset.univ f))
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => conjugate_nodes hu j.val i)
  have hne : L ≠ 0 := fun h => hnode 0 (by rw [h, eval_zero])
  have hm : L.Monic := monic_normalize (by simpa [L] using hne)
  have hcross : L ∣ L.map twist := by
    apply normalize_dvd_iff.mpr
    apply Finset.lcm_dvd
    intro j _
    have step (i : Fin 6) : conjugate (i.val+1) W ∣ L.map twist :=
      Polynomial.map_dvd twist (hdiv i)
    by_cases hz : j.val = 0
    · change conjugate j.val W ∣ _
      rw [hz]
      change W ∣ _
      simpa only [show (5 : Fin 6).val+1 = 6 by decide, conjugate_six] using step 5
    · let i : Fin 6 := ⟨j.val-1, by omega⟩
      have hi : i.val+1 = j.val := by dsimp [i]; omega
      simpa only [hi, f] using step i
  have hfix : L.map twist = L := (eq_of_dvd_of_natDegree_le_of_leadingCoeff hcross
    natDegree_map_le (hm.trans (hm.map twist).symm)).symm
  obtain ⟨C₀, hc⟩ := hdiv 0
  change L = W * C₀ at hc
  refine ⟨L, C₀, hc, hfix, hnode, ?_⟩
  intro N ht
  have hL : L ∣ W*N := normalize_dvd_iff.mpr (Finset.lcm_dvd (fun j _ =>
    conjugate_dvd (dvd_mul_right W N) ht j.val))
  obtain ⟨S, hs⟩ := hL
  refine ⟨S, ?_, ?_⟩
  · apply mul_left_cancel₀ hne
    rw [hs, Polynomial.map_mul, hfix] at ht
    exact ht
  · have hW : W ≠ 0 := fun h => hu 0 (by rw [h, eval_zero])
    apply mul_left_cancel₀ hW
    simpa only [hc, mul_assoc] using hs
end
end Koala6978LocalFrobenius
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978LocalFrobenius
noncomputable section
open Polynomial K1 FrobeniusLocator ProximityPrize.Benchmark
theorem eq_on_puncture {deleted : Finset I} {P Q : (Polynomial K)} {d : ℕ}
    (hroom : d + deleted.card ≤ 262144) (hP : P.natDegree < d) (hQ : Q.natDegree < d)
    (hn : ∀ i ∉ deleted, P.eval (node i) = Q.eval (node i)) : P = Q := by
  classical
  apply sub_eq_zero.mp
  by_contra hne
  have hcount := Strata.root_nodes_card_le node IRSProfile.domain.injective (P-Q) hne
    (Finset.univ \ deleted) (by
      intro i hi
      rw [eval_sub, hn i (Finset.mem_sdiff.mp hi).2, sub_self])
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    IRSProfile.card_index] at hcount
  have h := natDegree_sub_le P Q
  omega
theorem natDegree_lt_of_degree_lt_pos {P : (Polynomial K)} {n : ℕ} (hn : 0 < n) (hd : P.degree < n) :
    P.natDegree < n := by
  by_cases h : P = 0
  · simpa [h] using hn
  exact (natDegree_lt_iff_degree_lt h).mpr hd
private theorem top_amplitude {A : Fin 2 → (Polynomial K)} (hp : IsCoprime (A 0) (A 1)) :
    ∃ j, A j ≠ 0 ∧ (A j).natDegree = max (A 0).natDegree (A 1).natDegree := by
  by_cases h0 : A 0 = 0
  · exact ⟨1,hp.ne_zero_or_ne_zero.resolve_left (not_not.mpr h0),by simp [h0]⟩
  by_cases h1 : A 1 = 0
  · exact ⟨0,h0,by simp [h1]⟩
  rcases le_total (A 0).natDegree (A 1).natDegree with h|h
  · exact ⟨1,h1,(max_eq_right h).symm⟩
  · exact ⟨0,h0,(max_eq_left h).symm⟩
theorem cancel_pair (deleted : Finset I) (w : I → K) (A P : Fin 2 → (Polynomial K)) (d s : ℕ)
    (hs : max (A 0).natDegree (A 1).natDegree = s) (hcop : IsCoprime (A 0) (A 1))
    (hpos : 0 < d) (hroom : d+2*s+deleted.card ≤ 262144)
    (hP : ∀ j, (P j).natDegree < d+s)
    (hn : ∀ i ∉ deleted, ∀ j, (P j).eval (node i) = (A j).eval (node i) * w i) :
    ∃ leftLift : (Polynomial K), leftLift.natDegree < d ∧ ∀ i ∉ deleted, leftLift.eval (node i) = w i := by
  have hA0 : (A 0).natDegree ≤ s := hs ▸ le_max_left _ _
  have hA1 : (A 1).natDegree ≤ s := hs ▸ le_max_right _ _
  have cross : A 1 * P 0 = A 0 * P 1 := by
    apply eq_on_puncture hroom
    · exact natDegree_mul_le.trans_lt (by have := hP 0; omega)
    · exact natDegree_mul_le.trans_lt (by have := hP 1; omega)
    · intro i hi
      simp only [eval_mul, hn i hi]
      ring
  obtain ⟨j,hj,hjs⟩ := top_amplitude hcop
  obtain ⟨x,y,hxy⟩ := hcop
  let leftLift := x * P 0 + y * P 1
  have eqj : leftLift * A j = P j := by
    unfold leftLift
    fin_cases j
    · change (x*P 0 + y*P 1) * A 0 = P 0
      linear_combination P 0 * hxy - y * cross
    · change (x*P 0 + y*P 1) * A 1 = P 1
      linear_combination P 1 * hxy + x * cross
  refine ⟨leftLift, ?_, ?_⟩
  · by_cases hY : leftLift = 0
    · simpa [hY] using hpos
    have hd := natDegree_mul hY hj
    rw [eqj,hjs,hs] at hd
    have := hP j
    omega
  · intro i hi
    have h := congrArg (eval (node i)) hxy
    simp only [eval_add, eval_mul, eval_one] at h
    simp only [leftLift, eval_add, eval_mul, hn i hi]
    linear_combination w i * h
end
end Koala6978LocalFrobenius
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Koala6978LocalFrobenius
noncomputable section
open Polynomial K1 FrobeniusLocator
theorem coprime_factor_of_label {E Q P c a S : (Polynomial K)} {z : K} (hz : z ≠ 0)
    (reduced : IsCoprime Q E) (hid : E * P - C z * Q = c * a * S) :
    IsCoprime E c := by
  obtain ⟨x,y,hxy⟩ := reduced
  have inv : C z⁻¹ * C z = (1 : (Polynomial K)) := by rw [← C_mul, inv_mul_cancel₀ hz, C_1]
  have eqQ : Q = C z⁻¹ * (E * P - c * a * S) := by
    have he : C z * Q = E * P - c * a * S := by linear_combination -hid
    rw [← he, ← mul_assoc, inv, one_mul]
  rw [eqQ] at hxy
  exact ⟨x * C z⁻¹ * P + y, -(x * C z⁻¹ * a * S), by linear_combination hxy⟩
end
end Koala6978LocalFrobenius
end

end
