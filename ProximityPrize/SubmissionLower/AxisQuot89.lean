import ProximityPrize.SubmissionLower.AxisRows89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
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

theorem quotient_map {V:Type} [AddCommGroup V] [Module FX V] (f:V→ₗ[FX] Jet)
    (inj:Function.Injective f) {T:Jet} (tn:T≠0) (dvd:∀ v,T ∣ f v) :
    ∃ g:V→ₗ[FX] Jet,Function.Injective g ∧ ∀ v,f v=T*g v := by
  choose h good using dvd
  let g:V→ₗ[FX] Jet := {
    toFun:=h
    map_add':=by
      intro x y
      apply mul_left_cancel₀ tn
      rw [←good,mul_add,←good,←good,map_add]
    map_smul':=by
      intro a x
      change h (a • x) = a • h x
      apply mul_left_cancel₀ tn
      rw [←good,mul_smul_comm,←good,map_smul] }
  refine ⟨g,?_,good⟩
  intro x y same
  apply inj
  change h x=h y at same
  rw [good,good,same]

theorem finite_rank_or_zero {V:Type} [AddCommGroup V] [Module FX V] (n:ℕ)
    (f:∀ [Module.Finite FX V], finrank FX V ≤ n) : finrank FX V ≤ n := by
  by_cases z:finrank FX V=0
  · rw [z];omega
  letI : Module.Finite FX V:=Module.finite_of_finrank_pos (show 0<finrank FX V by omega)
  exact f

theorem done_zero {V:Submodule FX Jet} (h:∀ P∈V,P=0) :
    finrank FX V = 0 := by
  have z:V=⊥:=by
    apply eq_bot_iff.mpr
    intro P pv;rw [Submodule.mem_bot];exact h P pv
  rw [z]
  simp

end Research6966.AxisWitness89
end

