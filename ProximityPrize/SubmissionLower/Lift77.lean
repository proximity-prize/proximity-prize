import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Shift75
import ProximityPrize.SubmissionLower.Pert77
import ProximityPrize.SubmissionLower.Inc77
import ProximityPrize.SubmissionLower.Prefix77
import ProximityPrize.SubmissionLower.Jet77
set_option Elab.async false
namespace PolynomialDifferential
theorem polynomialJet_eq_hasse77 {F : Type*} [CommRing F] {d : ℕ} (a : F) (P : Polynomial F) :
    polynomialJet (d := d) a P = Polynomial.hasseJet (d + 1) a P := rfl
end PolynomialDifferential
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/RegularLift.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {R : Type*} [CommRing R] {r k : ℕ}

/-! ### Shifted jets and their change under a perturbation -/

/-- The values substituted for `Polynomial.X, Y₀, ..., Y_r` by `shiftedJetSubstitution center P`:
`Polynomial.X ↦ center + Polynomial.X` and `Y_j ↦ (DʲP)(center + Polynomial.X)`. -/
def shiftedJetValues (center : R) (P : (Polynomial R)) : JetVariable r → (Polynomial R)
  | none => C center + Polynomial.X
  | some j => taylor center (hasseDeriv j.val P)

/-- `shiftedJetSubstitution` is evaluation at `shiftedJetValues`. -/
theorem shiftedJetSubstitution_eq_eval₂Hom (Q : DifferentialPolynomial R r) (center : R)
    (P : (Polynomial R)) :
    shiftedJetSubstitution center P Q = MvPolynomial.eval₂Hom C (shiftedJetValues center P) Q :=
  rfl

/-- The change of each shifted jet coordinate after adding `γ (Polynomial.X - center) ^ (k + r)`: zero on
`Polynomial.X`, and `(k + r choose j) γ Polynomial.X ^ (k + r - j)` on `Y_j`. -/
def regularLiftIncrement (γ : R) (k r : ℕ) : JetVariable r → (Polynomial R)
  | none => 0
  | some j => C (((k + r).choose j.val : R) * γ) * Polynomial.X ^ (k + r - j.val)

/-- Adding `γ (Polynomial.X - center) ^ (k + r)` to `P` adds `regularLiftIncrement γ k r` to its shifted
jet. -/
theorem shiftedJetValues_add_hassePerturbation (center γ : R) (k : ℕ) (P : (Polynomial R)) :
    shiftedJetValues (r := r) center (P + hassePerturbation center γ (k + r)) =
      shiftedJetValues center P + regularLiftIncrement γ k r := by
  funext v
  rcases v with _ | j
  · simp [shiftedJetValues, regularLiftIncrement]
  · simp only [shiftedJetValues, regularLiftIncrement, Pi.add_apply]
    rw [hasseDeriv_add_hassePerturbation, map_add, taylor_hassePerturbation]

/-- On the top coordinate `Y_r` the increment is `(k + r choose r) γ Polynomial.X ^ k`. -/
theorem regularLiftIncrement_last (γ : R) (k r : ℕ) :
    regularLiftIncrement γ k r (some (Fin.last r)) =
      C (((k + r).choose r : R) * γ) * Polynomial.X ^ k := by
  simp [regularLiftIncrement]

/-- Every coordinate other than `Y_r` changes only in degrees at least `k + 1`. -/
theorem X_pow_succ_dvd_regularLiftIncrement_of_ne_last (γ : R) (k : ℕ) (v : JetVariable r)
    (hv : v ≠ some (Fin.last r)) :
    Polynomial.X ^ (k + 1) ∣ regularLiftIncrement γ k r v := by
  rcases v with _ | j
  · simp [regularLiftIncrement]
  · have hjr : j.val < r := by
      have hne : j ≠ Fin.last r := fun h ↦ hv (h ▸ rfl)
      exact Fin.val_lt_last hne
    exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _

/-! ### The affine residual law -/

/-- Modulo `Polynomial.X ^ (k + 1)`, with `0 < k`, adding `γ (Polynomial.X - center) ^ (k + r)` changes the residual by
`S(Polynomial.X) * (k + r choose r) γ Polynomial.X ^ k`, where `S(Polynomial.X)` is the shifted-jet substitution of the separant
`∂Q/∂Y_r`.

The hypothesis `0 < k` is needed. For `Q = Y₀ ^ 2`, `r = 0`, `k = 0` and `P = 0`, the residual
changes by `γ ^ 2`, which is not linear in `γ`. -/
theorem X_pow_succ_dvd_shiftedJetSubstitution_add_hassePerturbation_sub (hk : 0 < k)
    (Q : DifferentialPolynomial R r) (center γ : R) (P : (Polynomial R)) :
    Polynomial.X ^ (k + 1) ∣
      shiftedJetSubstitution center (P + hassePerturbation center γ (k + r)) Q -
        shiftedJetSubstitution center P Q -
        shiftedJetSubstitution center P (separant Q (Fin.last r)) *
          (C (((k + r).choose r : R) * γ) * Polynomial.X ^ k) := by
  rw [shiftedJetSubstitution_eq_eval₂Hom, shiftedJetSubstitution_eq_eval₂Hom,
    shiftedJetSubstitution_eq_eval₂Hom, shiftedJetValues_add_hassePerturbation,
    ← regularLiftIncrement_last, separant]
  have h := MvPolynomial.pow_succ_dvd_eval₂Hom_add_sub_pderiv C (shiftedJetValues center P)
    (regularLiftIncrement γ k r) Finset.univ Q (some (Fin.last r)) Polynomial.X k hk (Finset.mem_univ _)
    (by rw [regularLiftIncrement_last]; exact dvd_mul_left _ _)
    (fun v _ hv ↦ X_pow_succ_dvd_regularLiftIncrement_of_ne_last γ k v hv)
    (fun v hv ↦ absurd (Finset.mem_univ v) hv)
  exact h

/-- Coefficient form of the affine law: for `0 < k`, the coefficient of `Polynomial.X ^ k` in the residual
of `P + γ (Polynomial.X - center) ^ (k + r)` is that of `P` plus `(k + r choose r) γ S`, where `S` is the
separant evaluated at `center` and the Hasse jet of `P`. The hypothesis `0 < k` is needed as in
`X_pow_succ_dvd_shiftedJetSubstitution_add_hassePerturbation_sub`. -/
theorem coeff_shiftedJetSubstitution_add_hassePerturbation (hk : 0 < k)
    (Q : DifferentialPolynomial R r) (center γ : R) (P : (Polynomial R)) :
    (shiftedJetSubstitution center (P + hassePerturbation center γ (k + r)) Q).coeff k =
      (shiftedJetSubstitution center P Q).coeff k +
        (((k + r).choose r : R) * γ) *
          jetEvaluation (separant Q (Fin.last r)) center (polynomialJet center P) := by
  have h := X_pow_dvd_iff.mp
    (X_pow_succ_dvd_shiftedJetSubstitution_add_hassePerturbation_sub hk Q center γ P) k
    (Nat.lt_succ_self k)
  rw [coeff_sub, coeff_sub, ← mul_assoc, coeff_mul_X_pow', ite_eq_left (le_refl k),
    Nat.sub_self, coeff_mul_C, coeff_zero_shiftedJetSubstitution, sub_sub,
    sub_eq_zero] at h
  rw [h, mul_comm]
theorem X_pow_dvd_shiftedJetSubstitution_sub_of_X_pow_add_dvd
    (Q : DifferentialPolynomial R r) (P P' : (Polynomial R)) (center : R) (m : ℕ)
    (h : Polynomial.X ^ (m + r) ∣ taylor center P - taylor center P') :
    Polynomial.X ^ m ∣ shiftedJetSubstitution center P Q - shiftedJetSubstitution center P' Q := by
  rw [shiftedJetSubstitution_eq_eval₂Hom, shiftedJetSubstitution_eq_eval₂Hom]
  refine MvPolynomial.dvd_eval₂Hom_sub_eval₂Hom C (shiftedJetValues center P)
    (shiftedJetValues center P') (Polynomial.X ^ m) (fun v ↦ ?_) Q
  rcases v with _ | j
  · simp [shiftedJetValues]
  · have hj := j.isLt
    exact X_pow_dvd_taylor_hasseDeriv_sub_of_X_pow_add_dvd P P' center m j.val
      ((pow_dvd_pow Polynomial.X (by omega)).trans h)
theorem coeff_shiftedJetSubstitution_eq_centeredCoefficientPrefix_add
    (Q : DifferentialPolynomial R r) (center : R) (P : (Polynomial R)) {l : ℕ} (hl : r < l) :
    (shiftedJetSubstitution center P Q).coeff (l - r) =
      (shiftedJetSubstitution center
          (centeredCoefficientPrefix center (taylor center P).coeff l) Q).coeff (l - r) +
        (((l.choose r : R) * (taylor center P).coeff l) *
          jetEvaluation (separant Q (Fin.last r)) center (polynomialJet center P)) := by
  have hl' : l - r + r = l := by omega
  have hprefix : Polynomial.X ^ ((l - r + 1) + r) ∣
      taylor center (centeredCoefficientPrefix center (taylor center P).coeff (l + 1)) -
        taylor center P := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, coeff_taylor_centeredCoefficientPrefix, ite_eq_left (by omega), sub_self]
  have hc := X_pow_dvd_iff.mp (X_pow_dvd_shiftedJetSubstitution_sub_of_X_pow_add_dvd Q _ P
    center (l - r + 1) hprefix) (l - r) (Nat.lt_succ_self _)
  rw [coeff_sub, sub_eq_zero] at hc
  have hsucc : centeredCoefficientPrefix center (taylor center P).coeff (l + 1) =
      centeredCoefficientPrefix center (taylor center P).coeff l +
        hassePerturbation center ((taylor center P).coeff l) (l - r + r) := by
    rw [hl', centeredCoefficientPrefix_succ]
    rfl
  have hjet : polynomialJet (d := r) center
      (centeredCoefficientPrefix center (taylor center P).coeff l) = polynomialJet center P := by
    rw [polynomialJet_eq_hasse77, polynomialJet_eq_hasse77, hasseJet_centeredCoefficientPrefix_of_le center _
      (by omega : r + 1 ≤ l)]
    funext i
    rw [hasseJet_eq_taylor_coeff]
  have hlin := coeff_shiftedJetSubstitution_add_hassePerturbation (by omega : 0 < l - r) Q center
    ((taylor center P).coeff l) (centeredCoefficientPrefix center (taylor center P).coeff l)
  rw [← hsucc, hc, hl', hjet] at hlin
  exact hlin

end

end PolynomialDifferential
