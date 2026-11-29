import Mathlib.Tactic
import Mathlib.Algebra.CharP.Two
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TerminalCompanion

set_option autoImplicit false

variable {E : Type*} [Field E] [CharP E 2]

/-- The cleared identity requires only the terminal relations defining the
companion coefficient and the two determinant factors. -/
theorem cleared (K D G G₁ Y₁ T₁ f₂ W a yd zd : E)
    (hd : D=f₂*W) (hw : W=G*zd+G₁*yd)
    (hk : K=a*G₁^2*T₁^2+(f₂^2*Y₁)*G*W*T₁) :
    D^2*T₁*Y₁+zd*K=zd*a*G₁^2*T₁^2+G₁*D*T₁*Y₁*yd*f₂ := by
  have cross : D^2+zd*f₂^2*G*W=G₁*D*yd*f₂ := by
    rw [hd]
    calc
      _=f₂^2*W*(W+G*zd) := by ring
      _=_ := by
        have e : W+G*zd=G₁*yd := by
          rw [hw,add_comm (G*zd) (G₁*yd),add_assoc,CharTwo.add_self_eq_zero,add_zero]
        rw [e]
        ring
  linear_combination zd*hk+T₁*Y₁*cross

theorem identity (K k S D V Z G G₁ Y₁ T₁ f₁ f₂ W a yd zd : E)
    (kn : K≠0) (dn : D≠0)
    (hk : k=K^2) (hs : S=k*T₁) (hd : D=f₂*W)
    (hv : V=K/D^2) (hz : Z=G₁/D^3) (hf : f₁=f₂^2*Y₁)
    (hw : W=G*zd+G₁*yd)
    (he : K=a*G₁^2*T₁^2+f₁*G*W*T₁) :
    V*S*Y₁+zd*(D*V)^4 =
      zd*a*Z^2*S^2/V+(G₁/D)*S*Y₁*yd*f₂*V := by
  rw [hf] at he
  have h := cleared K D G G₁ Y₁ T₁ f₂ W a yd zd hd hw he
  rw [hv,hz,hs,hk]
  calc
    _ = (K^3/D^4)*(D^2*T₁*Y₁+zd*K) := by field_simp <;> ring
    _ = (K^3/D^4)*(zd*a*G₁^2*T₁^2+G₁*D*T₁*Y₁*yd*f₂) := by rw [h]
    _ = _ := by field_simp <;> ring



end ProximityPrize.SubmissionBinaryLower.B6407TerminalCompanion
