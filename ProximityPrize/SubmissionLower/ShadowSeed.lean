import ProximityPrize.SubmissionLower.Sky002
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

namespace Iris71.Certificate
def shadowBase : ℕ := 5698460
def shadowHigh : ℕ := 6760000
def shadowSlope : ℕ := 256
def shadowGate : ℚ := rat 100000000 (shadowHigh+250100)
def shadowTop : ℕ := 8200000
def shadowEdge (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowHigh then rat 100000000 (shadowTop+250100) else shadowGate
def shadowRate (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowBase ∨ s = rat 100000000 shadowHigh then rat 100 shadowSlope else 0
theorem shadowLimit {S s p «X» : ℕ} {w x : ℚ}
    (hS : S = 100000000)
    (hc : (s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤
      100*p + shadowSlope*«X») ∨
      (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p + shadowSlope*«X»))
    (hh : x ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s))) (hx : rat S «X» < w) :
    x ≤ rat S p := by
  subst S
  rcases hc with ⟨rfl,r⟩|⟨rfl,r⟩
  · have h : (100:ℚ)*100000000 + shadowSlope*(shadowHigh+250100:ℕ) ≤
        (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
    norm_num [rat,shadowRate,shadowGate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
    linarith only [hh,hx,h]
  · have h : (100:ℚ)*100000000 + shadowSlope*(shadowTop+250100:ℕ) ≤
        (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
    norm_num [rat,shadowRate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
    linarith only [hh,hx,h]
end Iris71.Certificate
