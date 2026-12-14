import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.HSub68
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

/-- Exponents of contact order below `m`. This type is empty for `m = 0` and infinite for `m > 0`:
the visible jets have contact weight zero, and so does `E` when `d = 0`, so every power of `Y₁`
(for `d > 0`) or of `E` (for `d = 0`) has contact order `0`. -/
abbrev LowContactIndex (d m : ℕ) :=
  {e : LocalVariable d →₀ ℕ // localContactOrder d e < m}

/-- All coefficients of contact order below `m`, as a vector indexed by `LowContactIndex d m`. -/
def lowContactCoefficients (m : ℕ) :
    LocalPolynomial R d →ₗ[R] (LowContactIndex d m → R) :=
  LinearMap.pi fun e : LowContactIndex d m => lcoeff R e.1
def localConstraintCoordinatesAt (m : ℕ) (center received : R) :
    DifferentialPolynomial R d →ₗ[R] (LowContactIndex d m → R) :=
  (lowContactCoefficients m).comp (unscaledLocalSubstitution d center received).toLinearMap


end ReedSolomon.HiddenDerivative
