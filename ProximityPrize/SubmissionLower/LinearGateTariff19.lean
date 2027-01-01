import Mathlib.Data.Nat.Basic
/- Adapted from low19/linear/gate/refine, with the standard upper speed 630. -/
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Mix.Profile
/-- A fallback chart at speed (a,b) and fee g is affordable at (s,v,f). -/
def na5C(s v f a b g:ℕ):Prop:=g*a^2≤f*s^2∧g*b^2≤f*v^2
def ne7c(s v f r δ:ℕ):Prop:=
 (r=1∧108≤δ∧500*97≤r*s*δ∧500*50≤r*v*δ ∧
  ((500*(s/2+1)≤ s*δ∧500*((v+1)/2+3)≤v*δ)∨na5C s v f 192 97 3840504244)) ∨
 (r=2∧500*141≤r*s*δ∧500*74≤r*v*δ∧na5C s v f 282 151 2993578986) ∨
 (r=3∧500*184≤r*s*δ∧500*94≤r*v*δ∧na5C s v f 366 185 2364933434)
/-- The inner chart uses the curve fee 118093. -/
def na05(s v f r δ:ℕ):Prop:=
 33*v≤20*s∧188≤ s∧s≤630∧(v=76∨v=84∨84≤v) ∧
 0<δ∧δ≤330 ∧
 118093*18002≤f ∧
 75521*76061*(64013+380*δ)+250000*21000000≤250000*f ∧
 ne7c s v f r δ
def yTariff(x y s v f r δ:ℕ):Prop:=
 2*(x-1)≤ s∧2*y≤v+3∧na05 s v f r δ
instance (s v f r δ:ℕ):Decidable (na05 s v f r δ):=by
 unfold na05 ne7c na5C
 infer_instance
instance (x y s v f r δ:ℕ):Decidable (yTariff x y s v f r δ):=by
 unfold yTariff
 infer_instance
theorem yTariff.mono{x y x' y' s v f r δ:ℕ}(h:yTariff x y s v f r δ)
  (hx:x'≤x)(hy:y'≤y):yTariff x' y' s v f r δ:=
 ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hx _)) h.1,
  Nat.le_trans (Nat.mul_le_mul_left _ hy) h.2.1,h.2.2⟩
end Aster71.Contact.Mix.Profile
end
