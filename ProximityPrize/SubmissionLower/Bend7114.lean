import Mathlib.Data.Nat.Basic

set_option Elab.async false
set_option linter.all false

/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def quoteHeight71 (h : ℕ) := if h ≤ 1165 then min h 1128 else if h ≤ 1626 then min h 1589 else h + 12

theorem quoteMono71 {a b : ℕ} (h : a ≤ b) : quoteHeight71 a ≤ quoteHeight71 b := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteLe71 (h : ℕ) : quoteHeight71 h ≤ h + 12 := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteGap71 (h : ℕ) : h ≤ quoteHeight71 h + 37 := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quotePrice71 {h d w : ℕ} (hh : h ≤ 5505)
    (he : 18720360 < (9778+h)*d+121293*w+235362) :
    (9778+h)*d+121293*w+235362 ≤ (9961+quoteHeight71 h)*d + 123200*w := by
  by_cases e : h ≤ 1626
  · have hu := Nat.mul_le_mul_right d (show 9778+h ≤ 11404 by omega)
    have hv := Nat.mul_le_mul_right d (show 9778+h+146 ≤ 9961+quoteHeight71 h by
      have := quoteGap71 h
      omega)
    rw [Nat.add_mul] at hv
    omega
  have hu := Nat.mul_le_mul_right d (show 9778+h ≤ 15283 by omega)
  have hv : 9961+quoteHeight71 h = 9778+h+195 := by
    unfold quoteHeight71
    split_ifs <;> omega
  rw [hv, Nat.add_mul (9778+h)]
  omega
