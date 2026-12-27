import ProximityPrize.SubmissionLower.TwiceSky002
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false

namespace Iris71.Certificate
def shadowBase : ℕ := 5947341
def shadowHigh : ℕ := 6760000
def shadowSlope : ℕ := 256
def shadowGate : ℚ := rat 100000000 (shadowHigh+250100)
def shadowRate (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowBase then rat 100 shadowSlope else 0

theorem shadowLimit {S s p «X» : ℕ} {w x : ℚ}
    (hS : S = 100000000)
    (hc : s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤
      100*p + shadowSlope*«X»)
    (hh : x ≤ 1 - shadowRate (rat S s)*(w-shadowGate)) (hx : rat S «X» < w) :
    x ≤ rat S p := by
  obtain ⟨rfl,r⟩ := hc
  subst S
  rw [shadowRate,if_pos rfl,shadowGate] at hh
  have h : (100:ℚ)*100000000 + shadowSlope*(shadowHigh+250100:ℕ) ≤
      (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
  norm_num [rat,shadowSlope] at hh hx h ⊢
  linarith only [hh,hx,h]
end Iris71.Certificate
end Twice
