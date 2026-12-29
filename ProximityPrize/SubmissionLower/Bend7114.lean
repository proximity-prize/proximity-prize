import Mathlib.Data.Nat.Basic
set_option Elab.async false
set_option linter.all false

/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def quoteHeight71 (h : ℕ) := if h ≤ 1081 then min h 1038 else if h ≤ 1512 then min h 1467 else h

theorem quoteMono71 {a b : ℕ} (h : a ≤ b) : quoteHeight71 a ≤ quoteHeight71 b := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteLe71 (h : ℕ) : quoteHeight71 h ≤ h := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteGap71 (h : ℕ) : h ≤ quoteHeight71 h + 45 := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quotePrice71 {h d w : ℕ} (hh : h ≤ 5464)
    (he : 18720360 < (9753+h)*d+121318*w+235362) :
    (9753+h)*d+121318*w+235362 ≤ (9950+quoteHeight71 h)*d + 123200*w := by
  by_cases e : h ≤ 1512
  · have hu := Nat.mul_le_mul_right d (show 9753+h ≤ 11265 by omega)
    have hv := Nat.mul_le_mul_right d (show 9753+h+152 ≤ 9950+quoteHeight71 h by
      have := quoteGap71 h
      omega)
    rw [Nat.add_mul] at hv
    omega
  have hu := Nat.mul_le_mul_right d (show 9753+h ≤ 15217 by omega)
  have hv : 9950+quoteHeight71 h = 9753+h+197 := by
    unfold quoteHeight71
    split_ifs <;> omega
  rw [hv, Nat.add_mul (9753+h)]
  omega
