import ProximityPrize.SubmissionLower.AxisQuot89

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

theorem stretch (V:Submodule FX Jet) [Module.Finite FX V]
    (m:∀ P∈V,Rows P b j x y)
    (ord:∀ P∈V,OrderAt q P k)
    (L:Jet) (nz:L≠0) (v w:ℕ) (sz:Rows L v 0 w 0)
    (apart:∀ P∈V,L∣P → P=0) (t:ℕ) :
    ∃ V':Submodule FX Jet, Module.Finite FX V' ∧
      finrank FX V'=(t+1)*finrank FX V ∧
      (∀ P∈V',Rows P (b+t*v) j (x+t*w) y) ∧ (∀ P∈V',OrderAt q P k) := by
  induction t with
  | zero => exact ⟨V,inferInstance,by simp,by simpa using m,ord⟩
  | succ t ih =>
    obtain ⟨T,finite,dim,mt,ot⟩:=ih
    let f:= LinearMap.mulLeft FX L
    have fi : Function.Injective f := fun _ _ h=>mul_left_cancel₀ nz h
    let B:=T.map f
    have me (P:Jet) (p:P∈B): ∃ Q∈T,P=L*Q := by
      obtain ⟨Q,h,rfl⟩:=Submodule.mem_map.mp p
      exact ⟨Q,h,rfl⟩
    have sep: V⊓B=⊥:=by
      apply eq_bot_iff.mpr
      intro P h
      obtain ⟨Q,_,eq⟩:=me _ h.2
      rw [Submodule.mem_bot];exact apart P h.1 ⟨Q,eq⟩
    letI : Module.Finite FX T:=finite
    letI : Module.Finite FX B:=by unfold B;infer_instance
    refine ⟨V ⊔ B,inferInstance,?_,?_,?_⟩
    · have dd:=Submodule.finrank_sup_add_finrank_inf_eq V B
      rw [sep] at dd
      have db : finrank FX B = finrank FX T :=
        (Submodule.equivMapOfInjective f fi T).finrank_eq.symm
      rw [db,dim] at dd
      simp only [finrank_bot,Nat.add_zero] at dd
      rw [dd];ring
    · intro P h
      obtain ⟨A,hA,B,hB,rfl⟩:=Submodule.mem_sup.mp h
      obtain ⟨Q,hQ,rfl⟩:=me _ hB
      exact ((m A hA).mono (by omega) le_rfl (by omega) le_rfl).add
        ((sz.mul (mt Q hQ)).mono (by rw [Nat.succ_mul];omega) (by omega)
          (by rw [Nat.succ_mul];omega) (by omega))
    · intro P h
      obtain ⟨A,hA,B,hB,rfl⟩:=Submodule.mem_sup.mp h
      obtain ⟨Q,hQ,rfl⟩:=me _ hB
      exact order_add (ord A hA) (order_mul (ot Q hQ) L)

end Research6966.AxisWitness89
end

