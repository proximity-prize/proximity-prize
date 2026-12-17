import Mathlib.Data.Nat.Basic

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option Elab.async false
/-- Each contact construction carries its own order and degree bounds. -/
class ContactRegime87 where
  tier : ℕ

def K99 (i:ℕ) : ℕ := if i = 1 then 20138 else if i = 2 then 20851 else if i = 3 then 21207 else if i = 4 then 21411 else if i = 5 then 21562 else 13768
def largeMax99 (i:ℕ) : ℕ := if i = 1 then 224592145 else if i = 2 then 236542495 else if i = 3 then 243322825 else if i = 4 then 247657495 else if i = 5 then 250601065 else 176132545
def largeIdx99 (i:ℕ) : ℕ := if i = 1 then 97129670 else if i = 2 then 99066530 else if i = 3 then 100338220 else if i = 4 then 100977640 else if i = 5 then 101534260 else 59558500
def smallMax97 (i:ℕ) : ℕ := if i = 1 then 342 else if i = 2 then 342 else if i = 3 then 342 else if i = 4 then 342 else if i = 5 then 342 else 608
def smallIdx97 (i:ℕ) : ℕ := if i = 1 then 88 else if i = 2 then 88 else if i = 3 then 88 else if i = 4 then 88 else if i = 5 then 88 else 154

def capTotal97 (i:ℕ) := largeMax99 i + K99 i * smallMax97 i
def capIndex97 (i:ℕ) := largeIdx99 i + K99 i * smallIdx97 i
def contactOrder87 [c:ContactRegime87] := K99 c.tier

theorem contactOrder87_cases [c:ContactRegime87] :
    contactOrder87 = 13768 ∨ contactOrder87 = 20138 ∨ contactOrder87 = 20851 ∨ contactOrder87 = 21207 ∨ contactOrder87 = 21411 ∨ contactOrder87 = 21562 := by
  unfold contactOrder87 K99
  split_ifs <;> simp

theorem tier_bounds99 (i:ℕ) :
    capIndex97 i ≤ capTotal97 i ∧ 2*(capIndex97 i/2) = capIndex97 i ∧
    150917771 ≤ capTotal97 i - capIndex97 i/2 ∧ capIndex97 i ≤ 141162598 := by
  unfold capTotal97 capIndex97 largeMax99 largeIdx99 smallMax97 smallIdx97 K99
  split_ifs <;> decide
