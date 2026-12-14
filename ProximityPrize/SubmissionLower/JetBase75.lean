import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetEval75
set_option Elab.async false
namespace PolynomialDifferential
variable {F E : Type*} {d : ℕ}
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/BaseChange.lean
theorem map_differentialSpecialization [CommSemiring F] [CommSemiring E] (f : F →+* E)
    (Q : DifferentialPolynomial F d) (P : (Polynomial F)) :
    (differentialSpecialization Q P).map f =
      differentialSpecialization (MvPolynomial.map f Q) (P.map f) := by
  change Polynomial.mapRingHom f (MvPolynomial.eval₂Hom Polynomial.C _ Q) =
    MvPolynomial.eval₂Hom Polynomial.C _ (MvPolynomial.map f Q)
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
  refine MvPolynomial.eval₂Hom_congr (RingHom.ext fun a ↦ by simp) (funext fun v ↦ ?_) rfl
  cases v <;> simp
theorem map_separant [CommSemiring F] [CommSemiring E] (f : F →+* E)
    (Q : DifferentialPolynomial F d) (j : Fin (d + 1)) :
    MvPolynomial.map f (separant Q j) = separant (MvPolynomial.map f Q) j :=
  MvPolynomial.pderiv_map.symm
end PolynomialDifferential
