import ProximityPrize.SubmissionLower.AxisRows89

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

theorem shift_old (m:ℕ) : ∃ L:Jet, L≠0 ∧ Rows L m 0 0 0 ∧ jetDegree L=m := by
  let L : Jet := C ((Polynomial.X:Equation)^m)
  have dn : jetDegree L=m := by unfold L;rw [jetDegree_C,natDegree_X_pow]
  have ax (i:Fin 2) : axis L i ≤ 0 := by
    rw [show L=C ((Polynomial.X:Equation)^m) by rfl,axis_C]
    refine (axisDegree_le_iff ..).mpr ?_
    intro r
    rw [coeff_X_pow]
    split <;>simp
  exact ⟨L,by unfold L;first | rw [natDegree_C] | simp,⟨le_of_eq dn,by unfold L;first | rw [natDegree_C] | simp,ax 0,ax 1⟩,dn⟩

theorem shift_seed (m:ℕ) : ∃ L:Jet, L≠0 ∧ Rows L 0 0 m 0 ∧ axis L 0=m := by
  let f:Seeds:= MvPolynomial.X 0
  let L : Jet := C (C (f^m))

  have dn:jetDegree L=0:=by unfold L;rw [jetDegree_C,natDegree_C]
  have ax (i:Fin 2) : axis L i = m * f.degreeOf i := by
    have ne:C (C f) ≠ (0:Jet):=by simp [f]
    unfold L
    rw [map_pow,map_pow,PadeNativeQuotient.axis_pow ne,axis_C]
    congr 1
    apply le_antisymm
    · refine (axisDegree_le_iff ..).mpr ?_
      intro r
      cases r <;> simp
    · simpa only [coeff_C_zero] using
        (axisDegree_le_iff ..).mp (le_refl (axisDegree (C f) i)) 0
  have cap:axis L 0=m := by rw [ax];simp [f]
  exact ⟨L,by simp [L,f],⟨le_of_eq dn,by unfold L;rw [natDegree_C],
    le_of_eq cap,by rw [ax];simp [f,MvPolynomial.degreeOf_X]⟩,cap⟩
end Research6966.AxisWitness89
end

