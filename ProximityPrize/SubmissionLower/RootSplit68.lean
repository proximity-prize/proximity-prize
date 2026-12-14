import ProximityPrize.SubmissionLower.Ordinary68
import ProximityPrize.SubmissionLower.WeightProd68
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.RadicalSplit68
import ProximityPrize.SubmissionLower.Reindex68
set_option Elab.async false
section
namespace Sol1.C57
open Polynomial PolynomialDifferential MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {E : Type*} [Field E]
def regularPart (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    DifferentialPolynomial E (d + 1) :=
  (topReindex d).symm (radicalPrimPart none (topReindex d Q))
def lowerPart (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) : DifferentialPolynomial E d :=
  (optionEquivLeft E (JetVariable d) (radicalContent none (topReindex d Q))).coeff 0
theorem content_presentation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    optionEquivLeft E (JetVariable d) (radicalContent none (topReindex d Q)) =
      Polynomial.C (lowerPart d Q) := by
  apply Polynomial.eq_C_of_natDegree_eq_zero
  rw [natDegree_optionEquivLeft, degreeOf_radicalContent]
theorem optionEquivLeft_rename_some {σ : Type*} (T : MvPolynomial σ E) :
    optionEquivLeft E σ (rename some T) = Polynomial.C T := by
  induction T using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp]
theorem content_eq_rename (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    radicalContent none (topReindex d Q) = rename some (lowerPart d Q) := by
  apply (optionEquivLeft E (JetVariable d)).injective
  rw [content_presentation, optionEquivLeft_rename_some]
theorem content_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (radicalContent none (topReindex d Q)).weightedTotalDegree (rootJetWeight d) =
      jetTotalDegree (lowerPart d Q) := by
  rw [content_eq_rename, weightedTotalDegree_rename_of_injective (Option.some_injective (JetVariable d))]
  rfl
theorem regular_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    (radicalPrimPart none (topReindex d Q)).weightedTotalDegree (rootJetWeight d) =
      jetTotalDegree (regularPart d Q) := by
  have h := topReindex_weight d (regularPart d Q)
  simpa only [regularPart, AlgEquiv.apply_symm_apply] using h
theorem split_weight (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    jetTotalDegree (lowerPart d Q) + jetTotalDegree (regularPart d Q) ≤ jetTotalDegree Q := by
  have h := map_radicalContent_add_map_radicalPrimPart_le
    (d := fun T ↦ T.weightedTotalDegree (rootJetWeight d))
    (fun x y hx hy ↦ weightedTotalDegree_mul _ x y hx hy) none (topReindex d Q)
  rwa [content_weight, regular_weight, topReindex_weight] at h
theorem lower_ne_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    lowerPart d Q ≠ 0 := by
  intro hz
  have h := content_presentation d Q
  rw [hz, Polynomial.C_0] at h
  apply radicalContent_ne_zero none (topReindex d Q)
  apply (optionEquivLeft E (JetVariable d)).injective
  simpa only [map_zero] using h
theorem regular_presentation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) :
    topPresentation d (regularPart d Q) = ordinaryRootPolynomial (topReindex d Q) := by
  simp [topPresentation, regularPart, ordinaryRootPolynomial]
def rootEvaluation (d : ℕ) (P : (Polynomial E)) :
    MvPolynomial (Option (JetVariable d)) E →+* (Polynomial E) :=
  (differentialSpecializationHom (d := d + 1) P).toRingHom.comp (topReindex d).symm.toRingHom
theorem rootEvaluation_content (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (P : (Polynomial E)) :
    rootEvaluation d P (radicalContent none (topReindex d Q)) =
      differentialSpecialization (lowerPart d Q) P := by
  have h := topPresentation_eval d
    ((topReindex d).symm (radicalContent none (topReindex d Q))) P
  rw [show topPresentation d ((topReindex d).symm (radicalContent none (topReindex d Q))) =
      Polynomial.C (lowerPart d Q) by
        simp only [topPresentation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
          content_presentation]] at h
  change differentialSpecialization
    ((topReindex d).symm (radicalContent none (topReindex d Q))) P = _
  simpa only [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, differentialSpecialization] using h.symm
theorem root_split (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) (hQ : Q ≠ 0) (P : (Polynomial E))
    (hroot : differentialSpecialization Q P = 0) :
    differentialSpecialization (lowerPart d Q) P = 0 ∨
      differentialSpecialization (regularPart d Q) P = 0 := by
  have hQr : topReindex d Q ≠ 0 :=
    (map_ne_zero_iff (topReindex d) (topReindex d).injective).mpr hQ
  have hz := (map_radicalContent_mul_radicalPrimPart_eq_zero_iff
    (rootEvaluation d P) none hQr).mpr (by simpa [rootEvaluation] using hroot)
  rw [map_mul, rootEvaluation_content, mul_eq_zero] at hz
  exact hz
theorem regular_eq_one_of_degree_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1))
    (hdeg : jetDegree (regularPart d Q) (Fin.last (d + 1)) = 0) :
    regularPart d Q = 1 := by
  have hd : degreeOf none (radicalPrimPart none (topReindex d Q)) = 0 := by
    simpa only [regularPart, AlgEquiv.apply_symm_apply] using
      (topReindex_degree d (regularPart d Q)).trans hdeg
  rw [regularPart, radicalPrimPart_eq_one_of_degreeOf_eq_zero none _ hd, map_one]
end
end Sol1.C57
end
