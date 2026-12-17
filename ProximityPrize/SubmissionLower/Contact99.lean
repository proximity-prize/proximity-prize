import Mathlib.Data.Nat.Basic

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.94 (`A = 179,497`,
`H = 34,221`, `h ≤ 2403`, `g = 48428`, `M = 5160`, `B = (7003, 7025)`, `U = (10690, 15205)`).
-/

set_option autoImplicit false
set_option Elab.async false
/-- Each contact construction carries its own order and degree bounds. -/
class ContactRegime87 where
  tier : ℕ

def K99 (i:ℕ) : ℕ := if i = 1 then 20302 else if i = 2 then 21033 else if i = 3 then 21398 else if i = 4 then 21607 else if i = 5 then 21765 else 14279
def largeMax99 (i:ℕ) : ℕ := if i = 1 then 226019255 else if i = 2 then 237202360 else if i = 3 then 243343965 else if i = 4 then 248255945 else if i = 5 then 258048765 else 181577865
def largeIdx99 (i:ℕ) : ℕ := if i = 1 then 96565030 else if i = 2 then 98719920 else if i = 3 then 98657650 else if i = 4 then 99725410 else if i = 5 then 100629610 else 59558500
def smallMax97 (i:ℕ) : ℕ := if i = 1 then 342 else if i = 2 then 342 else if i = 3 then 342 else if i = 4 then 342 else if i = 5 then 342 else 608
def smallIdx97 (i:ℕ) : ℕ := if i = 1 then 88 else if i = 2 then 88 else if i = 3 then 88 else if i = 4 then 88 else if i = 5 then 88 else 154

def capTotal97 (i:ℕ) := largeMax99 i + K99 i * smallMax97 i
def capIndex97 (i:ℕ) := largeIdx99 i + K99 i * smallIdx97 i
def contactOrder87 [c:ContactRegime87] := K99 c.tier

theorem contactOrder87_cases [c:ContactRegime87] :
    contactOrder87 = 14279 ∨ contactOrder87 = 20302 ∨ contactOrder87 = 21033 ∨ contactOrder87 = 21398 ∨ contactOrder87 = 21607 ∨ contactOrder87 = 21765 := by
  unfold contactOrder87 K99
  split_ifs <;> simp

theorem tier_bounds99 (i:ℕ) :
    capIndex97 i ≤ capTotal97 i ∧ 2*(capIndex97 i/2) = capIndex97 i ∧
    150917771 ≤ capTotal97 i - capIndex97 i/2 ∧ capIndex97 i ≤ 141162598 := by
  unfold capTotal97 capIndex97 largeMax99 largeIdx99 smallMax97 smallIdx97 K99
  split_ifs <;> decide
