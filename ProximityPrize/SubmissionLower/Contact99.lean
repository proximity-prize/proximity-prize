import Mathlib.Data.Nat.Basic
set_option autoImplicit false
set_option Elab.async false
/-- Each contact construction carries its own order and degree bounds. -/
class ContactRegime87 where
  tier : ℕ

def K99 (i:ℕ) : ℕ := if i = 1 then 19731 else if i = 2 then 20437 else if i = 3 then 20789 else if i = 4 then 20988 else if i = 5 then 21142 else 13439
def largeMax99 (i:ℕ) : ℕ := if i = 1 then 224287795 else if i = 2 then 236476800 else if i = 3 then 241945975 else if i = 4 then 246255045 else if i = 5 then 250170465 else 176132545
def largeIdx99 (i:ℕ) : ℕ := if i = 1 then 97490680 else if i = 2 then 99782070 else if i = 3 then 99502570 else if i = 4 then 100165500 else if i = 5 then 100689920 else 59558500
def smallMax97 (i:ℕ) : ℕ := if i = 1 then 342 else if i = 2 then 342 else if i = 3 then 342 else if i = 4 then 342 else if i = 5 then 342 else 608
def smallIdx97 (i:ℕ) : ℕ := if i = 1 then 88 else if i = 2 then 88 else if i = 3 then 88 else if i = 4 then 88 else if i = 5 then 88 else 154

def capTotal97 (i:ℕ) := largeMax99 i + K99 i * smallMax97 i
def capIndex97 (i:ℕ) := largeIdx99 i + K99 i * smallIdx97 i
def contactOrder87 [c:ContactRegime87] := K99 c.tier

theorem contactOrder87_cases [c:ContactRegime87] :
    contactOrder87 = 13439 ∨ contactOrder87 = 19731 ∨ contactOrder87 = 20437 ∨ contactOrder87 = 20789 ∨ contactOrder87 = 20988 ∨ contactOrder87 = 21142 := by
  unfold contactOrder87 K99
  split_ifs <;> simp

theorem tier_bounds99 (i:ℕ) :
    capIndex97 i ≤ capTotal97 i ∧ 2*(capIndex97 i/2) = capIndex97 i ∧
    150917771 ≤ capTotal97 i - capIndex97 i/2 ∧ capIndex97 i ≤ 141162598 := by
  unfold capTotal97 capIndex97 largeMax99 largeIdx99 smallMax97 smallIdx97 K99
  split_ifs <;> decide
