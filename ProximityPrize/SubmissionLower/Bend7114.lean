import Mathlib.Data.Nat.Basic

set_option Elab.async false
set_option linter.all false

/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def quoteHeight71 (h : ℕ) := if h ≤ 1208 then min h 1128 else if h ≤ 1634 then min h 1589 else max (h - 37) (min (h + 12) 5517)

theorem quoteMono71 {a b : ℕ} (h : a ≤ b) : quoteHeight71 a ≤ quoteHeight71 b := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteLe71 (h : ℕ) : quoteHeight71 h ≤ h + 12 := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quotePrice71 {h d w : ℕ} (hh : h ≤ 5526)
    (he : 18720360 < (9792+h)*d+121279*w+140865) :
    (9792+h)*d+121279*w+140865 ≤ (9961+quoteHeight71 h)*d + 123200*w := by
  by_cases e : h ≤ 1634
  · have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 11426 by omega)
    have hv := Nat.mul_le_mul_right d (show 9792+h+89 ≤ 9961+quoteHeight71 h by
      unfold quoteHeight71
      split_ifs <;> omega)
    rw [Nat.add_mul (9792+h)] at hv
    omega
  have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 15318 by omega)
  have hv := Nat.mul_le_mul_right d (show 9792+h+132 ≤ 9961+quoteHeight71 h by
    unfold quoteHeight71
    split_ifs <;> omega)
  rw [Nat.add_mul (9792+h)] at hv
  omega
