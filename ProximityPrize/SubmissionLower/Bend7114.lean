import Mathlib.Data.Nat.Basic
set_option Elab.async false
set_option linter.all false

/-- In the first two height intervals the large-degree estimate can absorb
a fixed amount of the rounding loss in the jet bound. -/
def quoteHeight71 (h : ℕ) := if h ≤ 1208 then min h 1128 else if h ≤ 1686 then min h 1589 else min (h + 12) 5517

theorem quoteMono71 {a b : ℕ} (h : a ≤ b) : quoteHeight71 a ≤ quoteHeight71 b := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteLe71 (h : ℕ) : quoteHeight71 h ≤ h + 12 := by
  unfold quoteHeight71
  split_ifs <;> omega

theorem quoteGap71 (h : ℕ) (hh : h ≤ 5526) : h ≤ quoteHeight71 h + 97 := by
  unfold quoteHeight71
  split_ifs <;> omega

/-- Residual degree allowance in the balanced family, using all exchanges
simultaneously once the selected set has at least 31 members. -/
def jetTax71 (m : ℕ) : ℕ := if 30 ≤ m then 116000 else 140865

theorem jetTax71_le (m : ℕ) : jetTax71 m ≤ 140865 := by
  unfold jetTax71
  split <;> decide

theorem quotePrice71 {h d w : ℕ} (hh : h ≤ 5526)
    (he : 18720360 < (9792+h)*d+121279*w+jetTax71 (d-w)) :
    (9792+h)*d+121279*w+jetTax71 (d-w) ≤ (9961+quoteHeight71 h)*d + 123200*w := by
  by_cases e : h ≤ 1686
  · have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 11478 by omega)
    have hv := Nat.mul_le_mul_right d (show 9792+h+72 ≤ 9961+quoteHeight71 h by
      have := quoteGap71 h hh
      omega)
    rw [Nat.add_mul] at hv
    unfold jetTax71 at *
    split_ifs at * <;> omega
  have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 15318 by omega)
  have hv := Nat.mul_le_mul_right d (show 9792+h+148 ≤ 9961+quoteHeight71 h by
    unfold quoteHeight71
    split_ifs <;> omega)
  rw [Nat.add_mul] at hv
  have := jetTax71_le (d-w)
  omega
