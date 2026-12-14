import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Shift68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/Polynomial/HasseTaylor/Lifting.lean
namespace Polynomial

noncomputable section

variable {R : Type*}

section CommRing

variable [CommRing R]

/-! ### A single centered coefficient perturbation -/

/-- The polynomial `γ * (Polynomial.X - a) ^ i`: in coordinates centered at `a`, the single monomial of
degree `i` with coefficient `γ`. -/
def hassePerturbation (a γ : R) (i : ℕ) : (Polynomial R) :=
  C γ * (Polynomial.X - C a) ^ i

/-- Translating a centered perturbation to the origin gives the monomial `γ * Polynomial.X ^ i`. -/
@[simp]
theorem taylor_hassePerturbation (a γ : R) (i : ℕ) :
    taylor a (hassePerturbation a γ i) = C γ * Polynomial.X ^ i := by
  simp [hassePerturbation, taylor_apply]

/-- A centered perturbation has at most one nonzero Hasse coefficient at its center, equal to
`γ` at order `i`. -/
@[simp]
theorem hasseCoeffAt_hassePerturbation (a γ : R) (i j : ℕ) :
    hasseCoeffAt a j (hassePerturbation a γ i) = if j = i then γ else 0 := by
  rw [hasseCoeffAt_apply, ← taylor_coeff, taylor_hassePerturbation, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

/-- Adding a centered perturbation of order `i` adds `γ` to the Hasse coefficient of order `i`
and changes no other Hasse coefficient at the center. -/
theorem hasseCoeffAt_add_hassePerturbation (p : (Polynomial R)) (a γ : R) (i j : ℕ) :
    hasseCoeffAt a j (p + hassePerturbation a γ i) =
      hasseCoeffAt a j p + if j = i then γ else 0 := by
  rw [map_add, hasseCoeffAt_hassePerturbation]

/-- Hasse coefficients below the perturbed order are unchanged. -/
theorem hasseCoeffAt_add_hassePerturbation_of_lt (p : (Polynomial R)) (a γ : R) {i j : ℕ}
    (hji : j < i) :
    hasseCoeffAt a j (p + hassePerturbation a γ i) = hasseCoeffAt a j p := by
  rw [hasseCoeffAt_add_hassePerturbation, ite_eq_right hji.ne, add_zero]

/-- The Hasse coefficient of the perturbed order increases by `γ`. -/
theorem hasseCoeffAt_add_hassePerturbation_self (p : (Polynomial R)) (a γ : R) (i : ℕ) :
    hasseCoeffAt a i (p + hassePerturbation a γ i) = hasseCoeffAt a i p + γ := by
  rw [hasseCoeffAt_add_hassePerturbation, ite_eq_left rfl]

/-- A perturbation of order `i` leaves the length-`m` Hasse jet unchanged when `m ≤ i`. -/
theorem hasseJet_add_hassePerturbation_of_le (p : (Polynomial R)) (a γ : R) {m i : ℕ} (hmi : m ≤ i) :
    hasseJet m a (p + hassePerturbation a γ i) = hasseJet m a p := by
  ext j
  exact hasseCoeffAt_add_hassePerturbation_of_lt p a γ (j.isLt.trans_le hmi)

/-! ### Effect of Hasse differentiation -/

/-- The Hasse derivative of order `s` of `γ * (Polynomial.X - a) ^ i` is
`(i choose s) * γ * (Polynomial.X - a) ^ (i - s)`. For `s > i` both sides are zero, since
`i choose s = 0`. -/
theorem hasseDeriv_hassePerturbation (a γ : R) (i s : ℕ) :
    hasseDeriv s (hassePerturbation a γ i) =
      hassePerturbation a ((i.choose s : R) * γ) (i - s) := by
  apply taylor_injective a
  rw [← hasseDeriv_taylor, taylor_hassePerturbation, taylor_hassePerturbation]
  simp only [C_mul_X_pow_eq_monomial, hasseDeriv_monomial]

/-- `hasseDeriv_hassePerturbation` after adding the perturbation to a polynomial `p`. -/
theorem hasseDeriv_add_hassePerturbation (p : (Polynomial R)) (a γ : R) (i s : ℕ) :
    hasseDeriv s (p + hassePerturbation a γ i) =
      hasseDeriv s p + hassePerturbation a ((i.choose s : R) * γ) (i - s) := by
  rw [LinearMap.map_add, hasseDeriv_hassePerturbation]
/-- If the Taylor expansions of `p` and `q` at `a` agree below order `m + s`, then those of their
Hasse derivatives of order `s` agree below order `m`. Equivalently, `(Polynomial.X - a) ^ (m + s) ∣ p - q`
implies `(Polynomial.X - a) ^ m ∣ Dˢp - Dˢq`. -/
theorem X_pow_dvd_taylor_hasseDeriv_sub_of_X_pow_add_dvd (p q : (Polynomial R)) (a : R) (m s : ℕ)
    (h : Polynomial.X ^ (m + s) ∣ taylor a p - taylor a q) :
    Polynomial.X ^ m ∣ taylor a (hasseDeriv s p) - taylor a (hasseDeriv s q) := by
  rw [← LinearMap.map_sub] at h
  rw [← LinearMap.map_sub, ← LinearMap.map_sub, ← hasseDeriv_taylor, X_pow_dvd_iff]
  intro i hi
  rw [hasseDeriv_coeff, X_pow_dvd_iff.mp h (i + s) (by omega), mul_zero]

end CommRing
end
end Polynomial
