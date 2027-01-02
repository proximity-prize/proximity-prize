import Mathlib.Data.Nat.Basic
/- Adapted from low19/linear/gate/refine, with the standard upper speed 630. -/
set_option linter.all false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
noncomputable section
namespace aaa.adI.Mix.Profile
/-- A fallback chart at speed (a,b) and fee g is affordable at (s,v,f). -/
def dPg(s v f a b g:ℕ):Prop:=g*a^2≤f*s^2∧g*b^2≤f*v^2
def m5g(s v f r δ:ℕ):Prop:=
 (r=1∧108≤δ∧500*97≤r*s*δ∧500*50≤r*v*δ ∧
  ((500*(s/2+1)≤ s*δ∧500*((v+1)/2+3)≤v*δ)∨dPg s v f 192 97 3840504244)) ∨
 (r=2∧500*141≤r*s*δ∧500*74≤r*v*δ∧dPg s v f 282 151 2993578986) ∨
 (r=3∧500*184≤r*s*δ∧500*94≤r*v*δ∧dPg s v f 366 185 2364933434)
/-- The inner chart uses the curve fee 118093. -/
def dPm(s v f r δ:ℕ):Prop:=
 33*v≤20*s∧188≤ s∧s≤630∧(v=76∨v=84∨84≤v) ∧
 0<δ∧δ≤330 ∧
 118093*18002≤f ∧
 75521*76061*(64013+380*δ)+250000*21000000≤250000*f ∧
 m5g s v f r δ
def dPo(x y s v f r δ:ℕ):Prop:=
 2*(x-1)≤ s∧2*y≤v+3∧dPm s v f r δ
instance (s v f r δ:ℕ):Decidable (dPm s v f r δ):=by
 unfold dPm m5g dPg
 infer_instance
instance (x y s v f r δ:ℕ):Decidable (dPo x y s v f r δ):=by
 unfold dPo
 infer_instance
theorem m5h:dPm 282 151 2993578986 1 172:=by decide+kernel
theorem m5i:dPm 366 185 2364933434 2 100:=by decide+kernel
theorem dPo.mono{x y x' y' s v f r δ:ℕ}(h:dPo x y s v f r δ)
  (hx:x'≤x)(hy:y'≤y):dPo x' y' s v f r δ:=
 ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hx _)) h.1,
  Nat.le_trans (Nat.mul_le_mul_left _ hy) h.2.1,h.2.2⟩
end aaa.adI.Mix.Profile
end
