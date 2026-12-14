import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.OptionWeight68
import ProximityPrize.SubmissionLower.JetTotal68
import ProximityPrize.SubmissionLower.JetEval68
import ProximityPrize.SubmissionLower.OptionDiff68
set_option Elab.async false
section
namespace Sol1.C57
open Polynomial PolynomialDifferential MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def topVariableEquiv (d : ℕ) : JetVariable (d + 1) ≃ Option (JetVariable d) :=
  (Equiv.optionCongr (finSuccEquiv' (Fin.last (d + 1)))).trans (Equiv.swap none (some none))
@[simp] theorem topVariableEquiv_x (d : ℕ) : topVariableEquiv d none = some none := by
  simp [topVariableEquiv]
@[simp] theorem topVariableEquiv_top (d : ℕ) :
    topVariableEquiv d (some (Fin.last (d + 1))) = none := by
  simp [topVariableEquiv]
@[simp] theorem topVariableEquiv_lower (d : ℕ) (j : Fin (d + 1)) :
    topVariableEquiv d (some j.castSucc) = some (some j) := by
  have hj : j.castSucc < Fin.last (d + 1) := Fin.castSucc_lt_last j
  simp [topVariableEquiv, finSuccEquiv'_below hj, Equiv.swap_apply_def]
variable {E : Type*} [CommRing E]
def topReindex (d : ℕ) : DifferentialPolynomial E (d + 1) ≃ₐ[E]
    MvPolynomial (Option (JetVariable d)) E := renameEquiv E (topVariableEquiv d)
def topPresentation (d : ℕ) : DifferentialPolynomial E (d + 1) ≃ₐ[E]
    Polynomial (DifferentialPolynomial E d) :=
  (topReindex d).trans (optionEquivLeft E (JetVariable d))
def rootJetWeight (d : ℕ) : Option (JetVariable d) → ℕ := fun v ↦ v.elim 1 jetDegreeWeight
theorem topReindex_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (topReindex d Q).weightedTotalDegree (rootJetWeight d) = jetTotalDegree Q := by
  rw [topReindex, renameEquiv_apply, weightedTotalDegree_rename_of_injective
    (topVariableEquiv d).injective, jetTotalDegree]
  congr 1
  funext v
  rcases v with _ | j
  · simp [rootJetWeight, jetDegreeWeight]
  · induction j using Fin.lastCases with
    | last => simp [rootJetWeight, jetDegreeWeight]
    | cast j => simp [rootJetWeight, jetDegreeWeight]
theorem topReindex_degree (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    degreeOf none (topReindex d Q) = jetDegree Q (Fin.last (d + 1)) := by
  have h := degreeOf_rename_of_injective (p := Q) (topVariableEquiv d).injective
    (some (Fin.last (d + 1)))
  simpa only [topReindex, renameEquiv_apply, topVariableEquiv_top, jetDegree] using h
theorem topPresentation_degree (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (topPresentation d Q).natDegree = jetDegree Q (Fin.last (d + 1)) := by
  rw [topPresentation, AlgEquiv.trans_apply, natDegree_optionEquivLeft, topReindex_degree]
theorem topReindex_pderiv (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    pderiv none (topReindex d Q) = topReindex d (separant Q (Fin.last (d + 1))) := by
  have h := pderiv_rename (topVariableEquiv d).injective (some (Fin.last (d + 1))) Q
  simpa only [topReindex, renameEquiv_apply, topVariableEquiv_top, separant] using h
theorem topPresentation_derivative (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (topPresentation d Q).derivative = topPresentation d (separant Q (Fin.last (d + 1))) := by
  change (optionEquivLeft E (JetVariable d) (topReindex d Q)).derivative = _
  rw [← optionEquivLeft_pderiv_none, topReindex_pderiv]
  rfl
theorem coeff_weight_add_le {σ : Type*} (w : σ → ℕ)
    (Q : MvPolynomial (Option σ) E) (i : ℕ) (hi : i ≤ degreeOf none Q) :
    i + ((optionEquivLeft E σ Q).coeff i).weightedTotalDegree w ≤
      Q.weightedTotalDegree (fun v ↦ v.elim 1 w) := by
  classical
  have hiB : i ≤ Q.weightedTotalDegree (fun v ↦ v.elim 1 w) :=
    hi.trans (degreeOf_le_weightedTotalDegree _ none (by simp) Q)
  have hh : ((optionEquivLeft E σ Q).coeff i).weightedTotalDegree w ≤
      Q.weightedTotalDegree (fun v ↦ v.elim 1 w) - i := by
    apply Finset.sup_le_iff.mpr
    intro u hu
    have hs := (mem_support_coeff_optionEquivLeft E).mp hu
    have hw := le_weightedTotalDegree (fun v : Option σ ↦ v.elim 1 w) hs
    rw [Finsupp.weight_optionElim, one_mul] at hw
    omega
  omega
theorem topPresentation_eval (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (P : (Polynomial E)) :
    (topPresentation d Q).eval₂ (differentialSpecializationHom (d := d) P).toRingHom
      (Polynomial.hasseDeriv (d + 1) P) = differentialSpecialization Q P := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [topPresentation, topReindex, differentialSpecialization_C]
  | add Q R hQ hR =>
    simp only [map_add, Polynomial.eval₂_add, differentialSpecialization,
      map_add, hQ, hR]
  | mul_X Q v hQ =>
    have hv : (topPresentation d (MvPolynomial.X v)).eval₂
        (differentialSpecializationHom (d := d) P).toRingHom
        (Polynomial.hasseDeriv (d + 1) P) =
        differentialSpecialization (MvPolynomial.X v) P := by
      rcases v with _ | j
      · simp [topPresentation, topReindex]
      · induction j using Fin.lastCases with
        | last => simp [topPresentation, topReindex]
        | cast j => simp [topPresentation, topReindex]
    simp only [map_mul, Polynomial.eval₂_mul, differentialSpecialization,
      map_mul, hQ, hv]
end
end Sol1.C57
end
