import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Shift68
set_option Elab.async false
namespace Polynomial
variable {R : Type*} [CommRing R]
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/Polynomial/HasseTaylor/Lifting.lean
/-- Divisibility by `(Polynomial.X - a) ^ m` is divisibility of the Taylor expansion at `a` by `Polynomial.X ^ m`. -/
theorem X_pow_dvd_taylor_iff_X_sub_C_pow_dvd (p : (Polynomial R)) (a : R) (m : ℕ) :
    Polynomial.X ^ m ∣ taylor a p ↔ (Polynomial.X - C a) ^ m ∣ p := by
  rw [X_sub_C_pow_dvd_iff, taylor_apply]
end Polynomial
