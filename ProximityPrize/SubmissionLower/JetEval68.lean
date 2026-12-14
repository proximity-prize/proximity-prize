import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTypes68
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

/-- Substitute `X`, a polynomial `P`, and its Hasse derivatives into a differential polynomial. -/
def differentialSpecializationHom [CommSemiring F] (P : (Polynomial F)) :
    DifferentialPolynomial F d →ₐ[F] (Polynomial F) :=
  MvPolynomial.aeval fun v : JetVariable d ↦ match v with
    | none => Polynomial.X
    | some j => Polynomial.hasseDeriv j P

/-- Apply `differentialSpecializationHom` to a differential polynomial. -/
def differentialSpecialization [CommSemiring F] (Q : DifferentialPolynomial F d) (P : (Polynomial F)) :
    (Polynomial F) :=
  differentialSpecializationHom P Q

/-- `differentialSpecializationHom P Q` is `differentialSpecialization Q P`. -/
@[simp]
theorem differentialSpecializationHom_apply [CommSemiring F]
    (Q : DifferentialPolynomial F d) (P : (Polynomial F)) :
    differentialSpecializationHom P Q = differentialSpecialization Q P :=
  rfl

/-- Specialization sends the constant `C a` to `Polynomial.C a`. -/
@[simp]
theorem differentialSpecialization_C [CommSemiring F] (a : F) (P : (Polynomial F)) :
    differentialSpecialization (d := d) (MvPolynomial.C a) P = Polynomial.C a := by
  simp [differentialSpecialization, differentialSpecializationHom]

/-- Specialization sends the distinguished variable `X none` to `Polynomial.X`. -/
@[simp]
theorem differentialSpecialization_x [CommSemiring F] (P : (Polynomial F)) :
    differentialSpecialization (d := d) (MvPolynomial.X none) P = Polynomial.X := by
  simp [differentialSpecialization, differentialSpecializationHom]

/-- Specialization at `P` sends the jet variable `Y_j` to the Hasse derivative
`hasseDeriv j P`. -/
@[simp]
theorem differentialSpecialization_jet [CommSemiring F] (j : Fin (d + 1)) (P : (Polynomial F)) :
    differentialSpecialization (MvPolynomial.X (some j)) P = Polynomial.hasseDeriv j P := by
  simp [differentialSpecialization, differentialSpecializationHom]

end
end PolynomialDifferential
