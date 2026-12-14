import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetWeights68
import ProximityPrize.SubmissionLower.WeightDegree68
import ProximityPrize.SubmissionLower.JetEval68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/JetDegree.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {F : Type*} {d D : ℕ}
def differentialWeightedDegree [CommSemiring F] (D : ℕ) (Q : DifferentialPolynomial F d) :
    ℕ :=
  Q.weightedTotalDegree (differentialWeight D)
theorem natDegree_differentialVariable_le [CommSemiring F] (P : (Polynomial F))
    (hP : P.natDegree ≤ D) (v : JetVariable d) :
    (match v with
      | none => Polynomial.X
      | some j => hasseDeriv j P).natDegree ≤ differentialWeight D v := by
  cases v with
  | none => exact Polynomial.natDegree_X_le
  | some j =>
      exact (Polynomial.natDegree_hasseDeriv_le P j.val).trans
        (Nat.sub_le_sub_right hP j.val)

/-- Differential specialization cannot increase degree past the corresponding weighted total
degree. This includes the zero polynomial and zero-weight jet variables. -/
theorem natDegree_differentialSpecialization_le [CommSemiring F]
    (Q : DifferentialPolynomial F d) (P : (Polynomial F)) (hP : P.natDegree ≤ D) :
    (differentialSpecialization Q P).natDegree ≤ differentialWeightedDegree D Q := by
  rw [differentialSpecialization, differentialSpecializationHom,
    differentialWeightedDegree]
  exact MvPolynomial.natDegree_aeval_le_weightedTotalDegree_of_le
    (differentialWeight (d := d) D)
    (fun v : JetVariable d ↦ match v with
      | none => Polynomial.X
      | some j => hasseDeriv j P)
    Q (natDegree_differentialVariable_le P hP)
end
end PolynomialDifferential
