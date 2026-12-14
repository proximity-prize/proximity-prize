import ProximityPrize.SubmissionLower.Series68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
noncomputable section
namespace PowerSeries
variable {A : Type*} [CommSemiring A]
/-
Copyright (c) 2019 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Kenny Lau, Ralf Stephan
-/
-- Adapted from Mathlib/RingTheory/PowerSeries/Basic.lean with the lower benchmark import.
@[simp]
theorem rescale_X (a : A) : rescale a PowerSeries.X = C a * PowerSeries.X := by
  ext
  simp only [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h <;> simp [h]
end PowerSeries

namespace Polynomial

open Finsupp Polynomial

section Semiring
variable {R : Type*} [Semiring R] (φ ψ : (Polynomial R))

/-- The natural inclusion from polynomials into formal power series. -/
@[coe]
def toPowerSeries : (Polynomial R) → PowerSeries R := fun φ =>
  PowerSeries.mk fun n => φ.coeff n

/-- The natural inclusion from polynomials into formal power series. -/
instance coeToPowerSeries : Coe (Polynomial R) (PowerSeries R) :=
  ⟨toPowerSeries⟩

theorem coe_def : (φ : PowerSeries R) = PowerSeries.mk ⇑φ.coeff :=
  rfl

@[simp]
theorem coeff_coe (n) : PowerSeries.coeff n φ = φ.coeff n :=
  congr(φ.coeff $Finsupp.single_eq_same)

@[simp, norm_cast]
theorem coe_monomial (n : ℕ) (a : R) :
    (monomial n a : PowerSeries R) = PowerSeries.monomial n a := by
  ext
  simp [coeff_coe, PowerSeries.coeff_monomial, Finsupp.single_apply, eq_comm]

@[simp, norm_cast]
theorem coe_zero : ((0 : (Polynomial R)) : PowerSeries R) = 0 :=
  rfl

@[simp, norm_cast]
theorem coe_one : ((1 : (Polynomial R)) : PowerSeries R) = 1 := by
  have := coe_monomial 0 (1 : R)
  rwa [PowerSeries.monomial_zero_eq_C_apply] at this

@[simp, norm_cast]
theorem coe_add : ((φ + ψ : (Polynomial R)) : PowerSeries R) = φ + ψ := by
  ext
  simp

@[simp, norm_cast]
theorem coe_mul : ((φ * ψ : (Polynomial R)) : PowerSeries R) = φ * ψ :=
  PowerSeries.ext fun n => by simp only [coeff_coe, PowerSeries.coeff_mul, coeff_mul]

@[simp, norm_cast]
lemma coe_smul (φ : (Polynomial R)) (r : R) :
    (r • φ : Polynomial R) = r • (φ : PowerSeries R) := rfl

@[simp, norm_cast]
theorem coe_C (a : R) : ((C a : (Polynomial R)) : PowerSeries R) = PowerSeries.C a := by
  have := coe_monomial 0 a
  rwa [PowerSeries.monomial_zero_eq_C_apply] at this

@[simp, norm_cast]
theorem coe_X : ((Polynomial.X : (Polynomial R)) : PowerSeries R) = PowerSeries.X :=
  coe_monomial _ _

@[simp]
lemma polynomial_map_coe {U V : Type*} [CommSemiring U] [CommSemiring V] {φ : U →+* V}
    {f : Polynomial U} : Polynomial.map φ f = PowerSeries.map φ f := by
  ext
  simp

@[simp]
theorem constantCoeff_coe : PowerSeries.constantCoeff φ = φ.coeff 0 :=
  rfl

variable (R)

theorem coe_injective : Function.Injective ((↑) : (Polynomial R) → PowerSeries R) := fun x y h => by
  ext
  simp_rw [← coeff_coe, h]

variable {R φ ψ}

@[simp, norm_cast]
theorem coe_inj : (φ : PowerSeries R) = ψ ↔ φ = ψ :=
  (coe_injective R).eq_iff

@[simp]
theorem coe_eq_zero_iff : (φ : PowerSeries R) = 0 ↔ φ = 0 := by rw [← coe_zero, coe_inj]

@[simp]
theorem coe_eq_one_iff : (φ : PowerSeries R) = 1 ↔ φ = 1 := by rw [← coe_one, coe_inj]

/-- The coercion from polynomials to power series
as a ring homomorphism.
-/
def coeToPowerSeries.ringHom : (Polynomial R) →+* PowerSeries R where
  toFun := (↑)
  map_zero' := coe_zero
  map_one' := coe_one
  map_add' := coe_add
  map_mul' := coe_mul

@[simp]
theorem coeToPowerSeries.ringHom_apply : coeToPowerSeries.ringHom φ = φ :=
  rfl

@[simp, norm_cast]
theorem coe_pow (n : ℕ) : ((φ ^ n : (Polynomial R)) : PowerSeries R) = (φ : PowerSeries R) ^ n :=
  coeToPowerSeries.ringHom.map_pow _ _
end Semiring
end Polynomial
