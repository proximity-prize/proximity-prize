import ProximityPrize.SubmissionLower.JetBase75
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTotal68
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
section CommSemiring

variable {R : Type*} [CommSemiring R] {r : ℕ}

open MvPolynomial

/-- The differential polynomial `Q` with the independent variable set to `center`, as a
polynomial in the initial jet coordinates `Y_0, ..., Y_r`. -/
def initialJetEquation (center : R) (Q : DifferentialPolynomial R r) :
    MvPolynomial (Fin (r + 1)) R :=
  MvPolynomial.aeval (fun i ↦ i.elim (MvPolynomial.C center) MvPolynomial.X) Q
theorem aeval_initialJetEquation (center : R) (Q : DifferentialPolynomial R r)
    (jet : Fin (r + 1) → R) :
    MvPolynomial.aeval jet (initialJetEquation center Q) = jetEvaluation Q center jet := by
  have he : (MvPolynomial.aeval jet).comp
      (MvPolynomial.aeval (fun i : Option (Fin (r + 1)) ↦ i.elim (MvPolynomial.C center) MvPolynomial.X)) =
      MvPolynomial.aeval (fun i ↦ match i with
        | none => center | some j => jet j) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp
  exact DFunLike.congr_fun he Q
noncomputable def initialJetSeparant (center : R) (Q : DifferentialPolynomial R r) :=
  initialJetEquation center (separant Q (Fin.last r))
end CommSemiring
end
end PolynomialDifferential
