import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetMap68
import ProximityPrize.SubmissionLower.JetEval68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/Basic.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {F : Type*} {d : ℕ}
def jetEvaluation [CommSemiring F] (Q : DifferentialPolynomial F d) (a : F)
    (jet : Fin (d + 1) → F) : F :=
  MvPolynomial.eval (fun v ↦ match v with
    | none => a
    | some j => jet j) Q
theorem eval_differentialSpecialization [CommSemiring F] (Q : DifferentialPolynomial F d)
    (P : (Polynomial F)) (a : F) :
    (differentialSpecialization Q P).eval a = jetEvaluation Q a (polynomialJet a P) := by
  rw [differentialSpecialization, differentialSpecializationHom, jetEvaluation]
  change Polynomial.evalRingHom a
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun v ↦ match v with
          | none => Polynomial.X
          | some j => Polynomial.hasseDeriv j P) Q) = _
  rw [MvPolynomial.map_eval₂Hom]
  change MvPolynomial.eval₂Hom _ _ Q = MvPolynomial.eval₂Hom (RingHom.id F) _ Q
  apply MvPolynomial.eval₂Hom_congr
  · ext x
    simp
  · funext v
    cases v with
    | none => simp
    | some j => rfl
  · rfl
end
end PolynomialDifferential
