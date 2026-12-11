import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411TangentPrice

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500

abbrev multiplicity : ℕ := 5600
abbrev spatial : ℕ := 8299356799
abbrev ordinate : ℕ := 7914
abbrev seed (q : ℕ) : ℕ := 35000000 * q
abbrev coeffCap (q : ℕ) : ℕ := 45 * q

private theorem affine_sum (n : ℕ) (A B C D : ℤ) :
    6 * (∑ j ∈ Finset.range n, (A - B * j) * (C - D * j)) =
      6 * n * A * C - 3 * n * (n - 1) * (A * D + B * C) + n * (n - 1) * (2 * n - 1) * B * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum6 (n A B C D : ℕ) (hB : ∀ j < n, B * j ≤ A) (hD : ∀ j < n, D * j ≤ C) :
    6 * ((∑ j ∈ Finset.range n, (A - B * j) * (C - D * j) : ℕ) : ℤ) =
      6 * n * A * C - 3 * n * (n - 1) * (A * D + B * C) + n * (n - 1) * (2 * n - 1) * B * D := by
  have eq : ((∑ j ∈ Finset.range n, (A - B * j) * (C - D * j) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range n, ((A : ℤ) - B * j) * ((C : ℤ) - D * j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul, Nat.cast_sub (hB j jn), Nat.cast_sub (hD j jn), Nat.cast_mul, Nat.cast_mul]
  rw [eq, affine_sum]

def cols (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (ordinate + 1), (spatial - 1048575 * j + 1) * (seed q - q * j + 1)

def ordinaryCost (m q T : ℕ) : ℕ :=
  ∑ j : Fin m, (m - j.val) * (T - q * j.val + 1)

def markedCost (m T : ℕ) : ℕ :=
  ∑ j : Fin m, (j.val + 1) * (T + 1)

def multiplierGain (m r T H : ℕ) : ℕ :=
  ∑ k : Fin m, if r * (m - k.val) ≤ k.val then
    (k.val - r * (m - k.val) + 1) * (T - H * (m - k.val) + 1) else 0

private theorem price_columns (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (cols q : ℤ) =
      if q = 1 then 1149607444021038153750 else 2299214855193674477125 := by
  unfold cols
  have h := sum6 (ordinate + 1) (spatial + 1) 1048575 (seed q + 1) q
    (by intro j hj; change j < 7915 at hj; change 1048575 * j ≤ 8299356800; omega)
    (by intro j hj; have e := Nat.mul_le_mul_left q (show j ≤ 35000000 by change j < 7915 at hj; omega)
        simpa [seed, mul_comm] using e.trans (Nat.le_add_right _ 1))
  have eq (j : ℕ) (hj : j ∈ Finset.range (ordinate + 1)) :
      (spatial + 1 - 1048575 * j) * (seed q + 1 - q * j) =
        (spatial - 1048575 * j + 1) * (seed q - q * j + 1) := by
    have je := Finset.mem_range.mp hj
    have t : q * j ≤ seed q := by
      simpa [seed, mul_comm] using Nat.mul_le_mul_left q (show j ≤ 35000000 by change j < 7915 at je; omega)
    have w : 1048575 * j ≤ spatial := by change j < 7915 at je; change 1048575 * j ≤ 8299356799; omega
    have a : spatial + 1 - 1048575 * j = spatial - 1048575 * j + 1 := by omega
    have b : seed q + 1 - q * j = seed q - q * j + 1 := by omega
    rw [a, b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j ∈ Finset.range (ordinate + 1), (spatial - 1048575 * j + 1) * (seed q - q * j + 1)) : ℤ) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, spatial, ordinate] at h ⊢ <;> omega

private theorem price_ordinary (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryCost multiplicity q (seed q) : ℤ) =
      if q = 1 then 548868746350400 else 1097737477018000 := by
  unfold ordinaryCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (multiplicity - j) * (seed q - q * j + 1)) multiplicity]
  have qcap (j : ℕ) (hj : j < multiplicity) : q * j ≤ seed q := by
    simpa [seed, mul_comm] using Nat.mul_le_mul_left q (show j ≤ 35000000 by change j < 5600 at hj; omega)
  have h := sum6 multiplicity multiplicity 1 (seed q + 1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; exact (qcap j hj).trans (Nat.le_add_right _ 1))
  simp only [one_mul] at h
  have eq (j : ℕ) (hj : j ∈ Finset.range multiplicity) :
      (multiplicity - j) * (seed q + 1 - q * j) = (multiplicity - j) * (seed q - q * j + 1) := by
    have e := qcap j (Finset.mem_range.mp hj)
    have b : seed q + 1 - q * j = seed q - q * j + 1 := by omega
    rw [b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j ∈ Finset.range multiplicity, (multiplicity - j) * (seed q - q * j + 1)) : ℤ) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, multiplicity] at h ⊢ <;> omega

private theorem price_marked (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (markedCost multiplicity (seed q) : ℤ) =
      if q = 1 then 548898015682800 else 1097796015682800 := by
  unfold markedCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j + 1) * (seed q + 1)) multiplicity]
  have h := affine_sum multiplicity 1 (-1) (seed q + 1) 0
  have eq : ((∑ j ∈ Finset.range multiplicity, (j + 1) * (seed q + 1) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range multiplicity, (1 - (-1 : ℤ) * j) * (((seed q : ℤ) + 1) - 0 * j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [eq]
  generalize (∑ j ∈ Finset.range multiplicity, (1 - (-1 : ℤ) * j) * (((seed q : ℤ) + 1) - 0 * j)) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, multiplicity] at h ⊢ <;> omega

private theorem price_gain_1 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (multiplierGain multiplicity 1 (seed q) (coeffCap q) : ℤ) =
      if q = 1 then 274070551419000 else 548141094998000 := by
  let term (k : ℕ) := if 1 * (multiplicity - k) ≤ k then
    (k - 1 * (multiplicity - k) + 1) * (seed q - coeffCap q * (multiplicity - k) + 1) else 0
  change (↑(∑ k : Fin multiplicity, term k.val) : ℤ) = _
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k ∈ Finset.range multiplicity, term k) =
    (∑ k ∈ Finset.range 2800, term k) + ∑ j ∈ Finset.range 2800, term (2800 + j) :=
    Finset.sum_range_add term 2800 2800
  rw [split]
  have low : (∑ k ∈ Finset.range 2800, term k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬1 * (5600 - k) ≤ k; omega)]
  rw [low, zero_add, Nat.cast_sum]
  have sumRewrite :
      (∑ j ∈ Finset.range 2800,
        (↑(if 1 * (multiplicity - (2800 + j)) ≤ 2800 + j then
          (2800 + j - 1 * (multiplicity - (2800 + j)) + 1) * (seed q - coeffCap q * (multiplicity - (2800 + j)) + 1)
           else 0) : ℤ)) =
      ∑ j ∈ Finset.range 2800, (1 - (-2 : ℤ) * j) *
        (((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 2800) - (-(coeffCap q : ℤ)) * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 1 * (multiplicity - (2800 + j)) ≤ 2800 + j := by change 1 * (5600 - (2800 + j)) ≤ 2800 + j; omega
    have v : 2800 + j - 1 * (multiplicity - (2800 + j)) + 1 = 1 + 2 * j := by
      change 2800 + j - 1 * (5600 - (2800 + j)) + 1 = _
      omega
    have cap : coeffCap q * (multiplicity - (2800 + j)) ≤ seed q := by
      have b := Nat.mul_le_mul_left q (show 45 * (multiplicity - (2800 + j)) ≤ 35000000 by
        change 45 * (5600 - (2800 + j)) ≤ 35000000; omega)
      rw [← Nat.mul_assoc, mul_comm q 45, mul_comm q 35000000] at b
      exact b
    have width : multiplicity - (2800 + j) = 2800 - j := by change 5600 - (2800 + j) = _; omega
    have hc : (↑(seed q - coeffCap q * (multiplicity - (2800 + j)) + 1) : ℤ) =
        ((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 2800) - (-(coeffCap q : ℤ)) * j := by
      rw [Nat.cast_add, Nat.cast_sub cap, width]
      simp only [Nat.cast_mul, Nat.cast_sub (show j ≤ 2800 by omega), Nat.cast_one]
      ring
    rw [if_pos e, v, Nat.cast_mul, hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 2800 1 (-2) ((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 2800) (-(coeffCap q : ℤ))
  generalize (∑ j ∈ Finset.range 2800, (1 - (-2 : ℤ) * j) *
    (((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 2800) - (-(coeffCap q : ℤ)) * j)) = v at e ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, coeffCap] at e ⊢ <;> omega

private theorem price_gain_3 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (multiplierGain multiplicity 3 (seed q) (coeffCap q) : ℤ) =
      if q = 1 then 137068639829100 else 274137275739600 := by
  let term (k : ℕ) := if 3 * (multiplicity - k) ≤ k then
    (k - 3 * (multiplicity - k) + 1) * (seed q - coeffCap q * (multiplicity - k) + 1) else 0
  change (↑(∑ k : Fin multiplicity, term k.val) : ℤ) = _
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k ∈ Finset.range multiplicity, term k) =
    (∑ k ∈ Finset.range 4200, term k) + ∑ j ∈ Finset.range 1400, term (4200 + j) :=
    Finset.sum_range_add term 4200 1400
  rw [split]
  have low : (∑ k ∈ Finset.range 4200, term k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬3 * (5600 - k) ≤ k; omega)]
  rw [low, zero_add, Nat.cast_sum]
  have sumRewrite :
      (∑ j ∈ Finset.range 1400,
        (↑(if 3 * (multiplicity - (4200 + j)) ≤ 4200 + j then
          (4200 + j - 3 * (multiplicity - (4200 + j)) + 1) * (seed q - coeffCap q * (multiplicity - (4200 + j)) + 1)
           else 0) : ℤ)) =
      ∑ j ∈ Finset.range 1400, (1 - (-4 : ℤ) * j) *
        (((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 1400) - (-(coeffCap q : ℤ)) * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 3 * (multiplicity - (4200 + j)) ≤ 4200 + j := by change 3 * (5600 - (4200 + j)) ≤ 4200 + j; omega
    have v : 4200 + j - 3 * (multiplicity - (4200 + j)) + 1 = 1 + 4 * j := by
      change 4200 + j - 3 * (5600 - (4200 + j)) + 1 = _
      omega
    have cap : coeffCap q * (multiplicity - (4200 + j)) ≤ seed q := by
      have b := Nat.mul_le_mul_left q (show 45 * (multiplicity - (4200 + j)) ≤ 35000000 by
        change 45 * (5600 - (4200 + j)) ≤ 35000000; omega)
      rw [← Nat.mul_assoc, mul_comm q 45, mul_comm q 35000000] at b
      exact b
    have width : multiplicity - (4200 + j) = 1400 - j := by change 5600 - (4200 + j) = _; omega
    have hc : (↑(seed q - coeffCap q * (multiplicity - (4200 + j)) + 1) : ℤ) =
        ((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 1400) - (-(coeffCap q : ℤ)) * j := by
      rw [Nat.cast_add, Nat.cast_sub cap, width]
      simp only [Nat.cast_mul, Nat.cast_sub (show j ≤ 1400 by omega), Nat.cast_one]
      ring
    rw [if_pos e, v, Nat.cast_mul, hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 1400 1 (-4) ((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 1400) (-(coeffCap q : ℤ))
  generalize (∑ j ∈ Finset.range 1400, (1 - (-4 : ℤ) * j) *
    (((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 1400) - (-(coeffCap q : ℤ)) * j)) = v at e ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, coeffCap] at e ⊢ <;> omega

theorem mixed_price_surplus (q n₀ n₁ : ℕ) (hq : q = 1 ∨ q = 2)
    (size : n₀ + n₁ ≤ 2097152) (charge : 31830 ≤ 6 * n₀ + 3 * n₁) :
    (2097152 - (n₀ + n₁)) * ordinaryCost multiplicity q (seed q) + (n₀ + n₁) * markedCost multiplicity (seed q) <
      cols q +
        n₀ * multiplierGain multiplicity 1 (seed q) (coeffCap q) +
        n₁ * multiplierGain multiplicity 3 (seed q) (coeffCap q) := by
  apply (Int.ofNat_lt).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub size, Nat.cast_ofNat]
  rw [price_ordinary q hq, price_marked q hq, price_columns q hq, price_gain_1 q hq, price_gain_3 q hq]
  have ch : (31830 : ℤ) ≤ 6 * (n₀ : ℤ) + 3 * n₁ := by exact_mod_cast charge
  have zx : 0 ≤ (n₀ : ℤ) := by positivity
  have zy : 0 ≤ (n₁ : ℤ) := by positivity
  rcases hq with rfl | rfl <;> norm_num <;> linarith only [ch, zx, zy]

def p64Side6411 (q deficit h aux slack p₀ m₀ cd ch : ℕ) : Prop :=
  let w := 1048575
  let n := 2097152
  let mW := 4 * spatial / w
  let excess := 433453 + deficit
  let slope := n - w
  let psi := 1 + (2 * w - 1) * (2 * h - 1) + 2 * (h - (2 * w + 1))
  (2 * ordinate * spatial < 2 ^ 64) ∧ ((mW + ordinate) * (4 * spatial) < 2 ^ 64) ∧
  1 ≤ h ∧ 1 ≤ aux ∧ 0 < m₀ ∧ ordinate ≤ 5600 * (h + 1) ∧
  1482028 + 4 * deficit + 1 ≤ 4 * (h + 1) * w ∧ 4 * ordinate ≤ aux ∧ mW * (8 * n) ≤ aux * slack ∧
  8 * w * slack * (h + 1) ^ 2 + 16 * w * (433453 + 10000) * (h + 1) + (w + 2) ^ 2 ≤ 64 * w * p₀ * (h + 1) ^ 2 ∧
  p₀ + m₀ = 433453 ∧ 2 * excess ≤ m₀ * (h + 1) ∧
  (2 * h - 1) * 433453 + slope * psi ≤ cd * 433453 ∧ 208984 ≤ cd ∧
  2 * excess * n * 6 + n * m₀ ≤ cd * m₀ ∧ 16 * excess * n + n * 10000 ^ 2 ≤ cd * 10000 ^ 2 ∧
  q * (aux + mW) ≤ ch ∧ 136000000000 ≤ ch * (h + 1) ∧
  q * (slope + (n - w - 1) * 433453) ≤ ch * 433453 ∧
  2 * excess * n * (2 * q + 2) ≤ ch * m₀ ∧ 2 * excess * (4 * q + 1) ≤ ch * 10000

private instance (q deficit h aux slack p₀ m₀ cd ch : ℕ) :
    Decidable (p64Side6411 q deficit h aux slack p₀ m₀ cd ch) := by
  unfold p64Side6411
  infer_instance

def price (q cd ch : ℕ) : ℕ :=
  let c := cd + max ((4 * spatial) / 1048575) (4 * ordinate) + ordinate
  (c + 1) * seed q + c * q * ordinate + ch * ordinate

theorem zero_deficit_price (q : ℕ) (hq : q = 1 ∨ q = 2) :
    p64Side6411 q 0 3 13278747034 40 28745 404708 29050417 34000000000 ∧
      price q 29050417 34000000000 ≤ 10000000000000000 * q := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem marked_price (q : ℕ) (hq : q = 1 ∨ q = 2) :
    p64Side6411 q 14854000 88 663937352 800 1348 432105 892439434 1528089888 ∧
      price q 892439434 1528089888 ≤ 35000000000000000 * q := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem select_counts (n₀ n₁ : ℕ) (large : 31830 ≤ 6 * n₀ + 3 * n₁) :
    ∃ c₀ ≤ n₀, ∃ c₁ ≤ n₁, 31830 ≤ 6 * c₀ + 3 * c₁ ∧ 2 * c₀ + c₁ ≤ 10610 := by
  let c₀ := min n₀ 5305
  let c₁ := 10610 - 2 * c₀
  refine ⟨c₀, min_le_left _ _, c₁, ?_, ?_, ?_⟩ <;> dsimp only [c₀, c₁] <;> omega

end ProximityPrize.SubmissionBinaryLower.B6411TangentPrice
