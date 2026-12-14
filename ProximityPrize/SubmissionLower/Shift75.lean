import ProximityPrize.SubmissionLower.JetEval75
import ProximityPrize.SubmissionLower.Shift68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/ShiftedJet.lean for the lower benchmark.

namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- The shifted-jet substitution at center `a`: `Polynomial.X ↦ a + Polynomial.X` and `Y_j ↦ (DʲP)(a + Polynomial.X)`, where
`Dʲ` is the `j`-th Hasse derivative. -/
def shiftedJetSubstitution (center : R) (P : (Polynomial R)) :
    DifferentialPolynomial R d →ₐ[R] (Polynomial R) :=
  MvPolynomial.aeval fun v : JetVariable d ↦ match v with
    | none => C center + Polynomial.X
    | some j => taylor center (hasseDeriv j.val P)

/-- The shifted-jet substitution sends `Polynomial.X` to `C center + Polynomial.X`. -/
@[simp]
theorem shiftedJetSubstitution_X (center : R) (P : (Polynomial R)) :
    shiftedJetSubstitution (d := d) center P (MvPolynomial.X none) = C center + Polynomial.X := by
  simp [shiftedJetSubstitution]

/-- The shifted-jet substitution sends `Y_j` to the Taylor translate at `center` of
`hasseDeriv j P`. -/
@[simp]
theorem shiftedJetSubstitution_Y (center : R) (P : (Polynomial R)) (j : Fin (d + 1)) :
    shiftedJetSubstitution center P (MvPolynomial.X (some j)) =
      taylor center (hasseDeriv j.val P) := by
  simp [shiftedJetSubstitution]

/-- `Y₀` is sent to the translate `P(a + Polynomial.X)`. -/
theorem shiftedJetSubstitution_Y_zero (center : R) (P : (Polynomial R)) :
    shiftedJetSubstitution (d := d) center P (MvPolynomial.X (some 0)) = taylor center P := by
  simp

/-- `Y_(j+1)` is sent to the translate of the `(j+1)`-th Hasse derivative. -/
theorem shiftedJetSubstitution_Y_succ (center : R) (P : (Polynomial R)) (j : Fin d) :
    shiftedJetSubstitution center P (MvPolynomial.X (some j.succ)) =
      taylor center (hasseDeriv (j.val + 1) P) := by
  simp

/-- Taylor translation by `a` after differential specialization at `P` is the shifted-jet
substitution at `a`. On `Polynomial.X` this is `taylor a Polynomial.X = Polynomial.X + C a`; on `Y_j` it is the definition. -/
theorem taylorAlgHom_comp_differentialSpecializationHom (center : R) (P : (Polynomial R)) :
    (taylorAlgHom center).comp (differentialSpecializationHom (d := d) P) =
      shiftedJetSubstitution center P := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rcases v with _ | j
  · simp [differentialSpecializationHom, add_comm]
  · simp [differentialSpecializationHom]

/-- The shifted-jet substitution of `Q` is the Taylor translate of `Q(Polynomial.X, P, D¹P, ..., DᵈP)`. -/
theorem taylor_differentialSpecialization (Q : DifferentialPolynomial R d) (center : R)
    (P : (Polynomial R)) :
    taylor center (differentialSpecialization Q P) = shiftedJetSubstitution center P Q := by
  rw [← taylorAlgHom_comp_differentialSpecializationHom, AlgHom.comp_apply,
    differentialSpecializationHom_apply]
  rfl

/-- The constant coefficient of the shifted-jet substitution is `Q` evaluated at the center and
the Hasse jet of `P` there. -/
theorem coeff_zero_shiftedJetSubstitution (Q : DifferentialPolynomial R d) (center : R)
    (P : (Polynomial R)) :
    (shiftedJetSubstitution center P Q).coeff 0 =
      jetEvaluation Q center (polynomialJet center P) := by
  rw [← taylor_differentialSpecialization, taylor_coeff_zero, eval_differentialSpecialization]

end

end PolynomialDifferential
