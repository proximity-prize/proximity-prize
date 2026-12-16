import ProximityPrize.SubmissionLower.AxisStretch89
import ProximityPrize.SubmissionLower.AxisShift89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {b j x y k:ℕ}

theorem boost (V:Submodule FX Jet) [Module.Finite FX V]
    (m:∀ P∈V,Rows P b j x y)
    (ord:∀ P∈V,OrderAt q P k) (t:ℕ) :
    ∃ V':Submodule FX Jet, Module.Finite FX V' ∧
      finrank FX V'=(t+1)*(t+1)*finrank FX V ∧
      (∀ P∈V',Rows P (b+t*(b+1)) j (x+t*(x+1)) y) ∧ (∀ P∈V',OrderAt q P k) := by
  obtain ⟨L,ln,mL,ld⟩:= shift_old (b+1)
  have apart (P:Jet) (vp:P∈V) (dv:L∣P) : P=0 := by
    by_contra pn
    obtain ⟨A,rfl⟩:=dv
    have r:=(m _ vp).tot
    rw [jetDegree_mul ln (right_ne_zero_of_mul pn),ld] at r
    omega
  obtain ⟨V₁,f₁,d₁,m₁,o₁⟩:=stretch V m ord L ln _ _ mL apart t
  simp only [Nat.mul_zero,Nat.add_zero] at m₁
  obtain ⟨R,rn,mR,rd⟩:= shift_seed (x+1)
  have sep (P:Jet) (vp:P∈V₁) (dv:R∣P) : P=0 := by
    by_contra pn
    obtain ⟨A,rfl⟩:=dv
    have r:=(m₁ _ vp).fst
    rw [axis_mul rn (right_ne_zero_of_mul pn),rd] at r
    omega
  obtain ⟨V₂,f₂,d₂,m₂,o₂⟩:=stretch V₁ m₁ o₁ R rn _ _ mR sep t
  simp only [Nat.mul_zero,Nat.add_zero] at m₂
  rw [d₁,←mul_assoc] at d₂
  exact ⟨V₂,f₂,d₂,m₂,o₂⟩

theorem scale_out (a b c d N Q:ℕ)
    (bound:∀ t:ℕ,(t+1)*(t+1)*N ≤ ((t+1)*a+c)*((t+1)*b+d)*Q) :
    N ≤ a*b*Q := by
  by_contra fail
  have strict:a*b*Q+1≤N:=by omega
  let t:=(a*d+b*c+c*d)*Q
  let z:=t+1
  have est:= (Nat.mul_le_mul_left (z*z) strict).trans (bound t)
  have pay:((t+1)*a+c)*((t+1)*b+d)*Q ≤ z*z*(a*b*Q)+z*t := by
    have mul:=Nat.mul_le_mul_right (c*d*Q) (show (1:ℕ)≤z by dsimp [z];omega)
    change (z*a+c)*(z*b+d)*Q ≤ z*z*(a*b*Q)+z*((a*d+b*c+c*d)*Q)
    nlinarith only [mul]
  have yes:=est.trans pay
  have h:z*z≤z*t:=by nlinarith only [yes]
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left (show t<z by dsimp [z];omega) (by dsimp [z];omega))

end Research6966.AxisWitness89
end

