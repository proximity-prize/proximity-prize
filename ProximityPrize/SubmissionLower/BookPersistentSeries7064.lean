import ProximityPrize.SubmissionLower.BookPersistentBill7064

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1560000
set_option maxRecDepth 22000

namespace Koala7054.Layer.Persistent
noncomputable section
open Finset
open scoped BigOperators

/-- At layer r the progression ends at r and is maximal in its residue class. -/
def prog (r i : ℕ) := r % 47729 + 47729 * i
def ticks (r : ℕ) := r / 47729 + 1

lemma prog_count (r v : ℕ) :
    (copies r v : ℚ) =
    ∑ i ∈ range (ticks r), if v ≤ prog r i then (1:ℚ) else 0 := by
  suffices h : ∀ a : ℕ, a < 47729 → ∀ k : ℕ,
      (copies (a+47729*k) v : ℚ) =
        ∑ i ∈ range (k+1), if v ≤ a+47729*i then (1:ℚ) else 0 by
    have hi := h (r%47729) (Nat.mod_lt _ (by decide)) (r/47729)
    rw [Nat.mod_add_div] at hi
    exact hi
  intro a ha k
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,zero_add,sum_range_one]
    split
    · rw [show copies a v = 1 from by unfold copies; omega,Nat.cast_one]
    · rw [show copies a v = 0 from by unfold copies; omega,Nat.cast_zero]
  | succ k ih =>
    rw [sum_range_succ,←ih]
    split
    · rw [show copies (a+47729*(k+1)) v = copies (a+47729*k) v + 1 from
        by unfold copies; omega,Nat.cast_add,Nat.cast_one]
    · rw [show copies (a+47729*(k+1)) v = copies (a+47729*k) v from
        by unfold copies; omega,add_zero]

variable {v : ℕ → ℕ} {seriesX Q seriesZ b : ℕ → ℚ} {G B : ℚ} {R n : ℕ}

lemma used_mono (hX : ∀ i < n, 0 ≤ seriesX i) (v : ℕ → ℕ) : Monotone (used v seriesX n) := by
  intro a b h
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (copies_mono h _)) (hX _ (mem_range.mp hi))

lemma telescope (y : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range n, (y (i+1) - y i) = y n - y 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

lemma threshold (hv : Monotone v) (hQ : Monotone Q) (hq : ∀ t, 0 ≤ Q t)
    (hx : ∀ i, v i ≤ R → seriesX i = Q (v i) - (if i = 0 then 0 else Q (v (i-1))))
    {t : ℕ} (ht : t ≤ R) (n : ℕ) :
    ∑ i ∈ range n, (if v i ≤ t then (1:ℚ) else 0) * seriesX i ≤ Q t := by
  induction n with
  | zero => simpa using hq t
  | succ n ih =>
    by_cases hn : v n ≤ t
    · let y (i : ℕ) := if i = 0 then 0 else Q (v (i-1))
      have he : ∑ i ∈ range (n+1), (if v i ≤ t then (1:ℚ) else 0) * seriesX i =
          ∑ i ∈ range (n+1), (y (i+1) - y i) := by
        refine sum_congr rfl fun i hi => ?_
        have hu := (hv (Nat.le_of_lt_succ (mem_range.mp hi))).trans hn
        rw [if_pos hu,one_mul,hx i (hu.trans ht)]
        simp [y]
      rw [he,telescope]
      simpa [y] using hQ hn
    · rw [sum_range_succ,if_neg hn,zero_mul,add_zero]
      exact ih

lemma series (hv : Monotone v) (hQ : Monotone Q) (hq : ∀ t, 0 ≤ Q t)
    (hx : ∀ i, v i ≤ R → seriesX i = Q (v i) - (if i = 0 then 0 else Q (v (i-1))))
    {r : ℕ} (hr : r ≤ R) (n : ℕ) :
    used v seriesX n r ≤ ∑ i ∈ range (ticks r), Q (prog r i) := by
  unfold used
  simp only [prog_count,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i hi => threshold hv hQ hq hx ?_ _
  have := mem_range.mp hi
  unfold ticks at this
  unfold prog
  omega

lemma slack (hg : 0 < G) (hb : 0 ≤ B) {z : ℚ} (hz : 0 ≤ z) :
    z ≤ price G B (1 + z/G) := by
  have hq : 0 ≤ z/G := div_nonneg hz hg.le
  let y := 1 + z/G
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have ha : 0 ≤ (y^2+y) * (y-1) :=
    mul_nonneg (by positivity) (by dsimp [y]; linarith)
  have hl : G * y ≤ G * y^3 := mul_le_mul_of_nonneg_left (by linarith only [ha]) hg.le
  have he : G*y = G+z := by dsimp [y]; rw [mul_add,mul_one,mul_div_cancel₀ _ hg.ne']
  change z ≤ G * y^3 + B * y^2
  linarith only [hl,he,hg,mul_nonneg hb (sq_nonneg y)]

/-- Continue the charge table after the last live layer. These artificial
    increments never enter the rank bound of a live layer. -/
theorem extend (hg : 0 < G) (hb : 0 ≤ B) (hv : Monotone v) (hQ : Monotone Q)
    (hq : ∀ t, 0 ≤ Q t) (hz : ∀ t, 0 ≤ seriesZ t)
    (hc : ∀ t, seriesZ t ≤ price G B (Q t))
    (hd : ∀ i j, i ≤ j → seriesZ j - seriesZ i ≤ price G B (Q j - Q i))
    (hb₀ : b 0 = 0) (hbp : ∀ i, 0 ≤ b i)
    (hf : ∀ i < n, v i ≤ R → b (i+1) ≤ seriesZ (v i)) :
    ∃ seriesX seriesY : ℕ → ℚ, seriesY 0 = 0 ∧ (∀ i < n, 0 ≤ seriesX i) ∧
      (∀ j ≤ n, b j ≤ seriesY j) ∧ (∀ i < n, seriesY (i+1) - seriesY i ≤ price G B (seriesX i)) ∧
      (∀ r ≤ R, used v seriesX n r ≤ ∑ i ∈ range (ticks r), Q (prog r i)) := by
  let seriesX (i : ℕ) := if v i ≤ R then Q (v i) - (if i = 0 then 0 else Q (v (i-1)))
    else 1 + b (i+1)/G
  let seriesY (i : ℕ) := if i = 0 then (0:ℚ) else
    if v (i-1) ≤ R then seriesZ (v (i-1)) else b i
  have hY : seriesY 0 = 0 := by simp [seriesY]
  have hYp (i : ℕ) : 0 ≤ seriesY i := by
    unfold seriesY
    split_ifs <;> first | exact le_rfl | exact hz _ | exact hbp _
  have hx (i : ℕ) (hi : v i ≤ R) :
      seriesX i = Q (v i) - (if i = 0 then 0 else Q (v (i-1))) := if_pos hi
  refine ⟨seriesX,seriesY,hY,?_,?_,?_,fun _ hr => series hv hQ hq hx hr n⟩
  · intro i _
    by_cases hi : v i ≤ R
    · rw [hx i hi]
      exact sub_nonneg.mpr (by split; exact hq _; exact hQ (hv (Nat.sub_le ..)))
    rw [show seriesX i = 1+b (i+1)/G from if_neg hi]
    exact add_nonneg (by norm_num) (div_nonneg (hbp _) hg.le)
  · intro j hj
    cases j with
    | zero => exact le_of_eq (hb₀.trans hY.symm)
    | succ i =>
      by_cases hi : v i ≤ R
      · simpa [seriesY,hi] using hf i hj hi
      simp [seriesY,hi]
  · intro i _
    by_cases hi : v i ≤ R
    · rw [hx i hi,show seriesY (i+1) = seriesZ (v i) from by simp [seriesY,hi]]
      by_cases h : i = 0
      · rw [if_pos h,h,hY,sub_zero,sub_zero]
        exact hc _
      have hs := hv (Nat.sub_le i 1)
      rw [if_neg h,show seriesY i = seriesZ (v (i-1)) from by simp [seriesY,h,hs.trans hi]]
      exact hd _ _ hs
    rw [show seriesX i = 1+b (i+1)/G from if_neg hi,
      show seriesY (i+1) = b (i+1) from by simp [seriesY,hi]]
    exact (sub_le_self _ (hYp i)).trans (slack hg hb (hbp _))

end
end Koala7054.Layer.Persistent
