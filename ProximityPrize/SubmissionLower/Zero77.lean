import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.OrderZero68
import ProximityPrize.SubmissionLower.JetEval68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/OrderZeroPresentation.lean
noncomputable section

namespace PolynomialDifferential

open Polynomial MvPolynomial

universe u

variable {F : Type u} [CommSemiring F]
theorem orderZeroAsPolynomial_eval (Q : DifferentialPolynomial F 0) (P : (Polynomial F)) :
    (orderZeroAsPolynomial Q).eval P = differentialSpecialization Q P := by
  let lhs : DifferentialPolynomial F 0 →ₐ[F] (Polynomial F) :=
    ((Polynomial.aeval P).restrictScalars F).comp
      (((Polynomial.mapAlgHom
        (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toAlgHom).restrictScalars F).comp
          ((MvPolynomial.finSuccEquiv F 1).toAlgHom.comp
            (MvPolynomial.renameEquiv F orderZeroVariableEquiv).toAlgHom))
  have hlhs : lhs Q = (orderZeroAsPolynomial Q).eval P := by rfl
  rw [← hlhs]
  change lhs Q = differentialSpecializationHom P Q
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with _ | j
  · dsimp [lhs]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      differentialSpecialization_x]
    change Polynomial.eval P (Polynomial.map
        (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingHom
          (MvPolynomial.finSuccEquiv F 1 (MvPolynomial.X (1 : Fin 2)))) = Polynomial.X
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by decide,
      MvPolynomial.finSuccEquiv_X_succ]
    rw [Polynomial.map_C, Polynomial.eval_C]
    simp [MvPolynomial.X]
  · fin_cases j
    dsimp [lhs]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      differentialSpecialization_jet]
    rw [show orderZeroVariableEquiv (some (0 : Fin 1)) = (0 : Fin 2) by decide]
    change Polynomial.eval P (Polynomial.map
        (MvPolynomial.uniqueAlgEquiv F (Fin 1)).toRingHom
          (MvPolynomial.finSuccEquiv F 1 (MvPolynomial.X (0 : Fin 2)))) =
      Polynomial.hasseDeriv 0 P
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X]
    simp


end PolynomialDifferential
