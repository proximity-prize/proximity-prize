import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.HSub68
import ProximityPrize.SubmissionLower.WeightedOrder68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kai Zhe Zheng, Quang Dao, Justin Thaler
-/
-- Adapted from ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/Local/ConstraintMap.lean
open PolynomialDifferential

noncomputable section

namespace ReedSolomon.HiddenDerivative

open MvPolynomial

variable {R : Type*} [CommRing R]
variable {d D A M W : ℕ}

/-- Reduction modulo `T^m`: keep the monomials whose `T` exponent is below `m`. -/
def truncateLocalT (m : ℕ) : LocalPolynomial R d →ₗ[R] LocalPolynomial R d :=
  weightedTruncation (localTWeight d) m

/-- Keep the monomials of contact order below `m`. -/
def projectLowContact (m : ℕ) : LocalPolynomial R d →ₗ[R] LocalPolynomial R d :=
  weightedTruncation (localContactWeight d) m
def enlargedLocalConstraintMap (m : ℕ) : LocalPolynomial R d →ₗ[R] LocalPolynomial R d :=
  (projectLowContact m).comp (rewriteUToE d).toLinearMap

/-- Translation to the local variables `T, U, Y` followed by reduction modulo `T^m`. -/
def translatedLocalTruncation (m : ℕ) (center received : R) :
    DifferentialPolynomial R d →ₗ[R] LocalPolynomial R d :=
  (truncateLocalT m).comp (translateToU d center received).toLinearMap

/-- The local constraint map at `(center, received)`: the low-contact part of the unscaled local
substitution. -/
def localConstraintAt (m : ℕ) (center received : R) :
    DifferentialPolynomial R d →ₗ[R] LocalPolynomial R d :=
  (projectLowContact m).comp (unscaledLocalSubstitution d center received).toLinearMap

end ReedSolomon.HiddenDerivative
