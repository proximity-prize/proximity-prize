import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Alg77
import ProximityPrize.SubmissionLower.Taylor74
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/TaylorChart.lean
namespace PolynomialDifferential

noncomputable section

open MvPolynomial
open scoped BigOperators

/-! ### The initial hypersurface -/

section CommSemiring

variable {R : Type*} [CommSemiring R] {r : ℕ}

/-- The partial derivative of the initial equation in the last jet coordinate is the initial
separant. -/
theorem pderiv_last_initialJetEquation (center : R) (Q : DifferentialPolynomial R r) :
    pderiv (Fin.last r) (initialJetEquation center Q) = initialJetSeparant center Q :=
  pderiv_initialJetEquation center Q (Fin.last r)
def rationalTaylorCutDegreeBound (Q : DifferentialPolynomial R r) (τ : ℕ) : ℕ :=
  1 + τ * (jetTotalDegree Q - 1)

end CommSemiring

/-! ### Common-denominator numerators -/

variable {F : Type*} [Field F] {r : ℕ}

/-- The numerator of the rational Taylor coefficient `c_l` over the common denominator `S ^ τ`,
where `S` is the initial separant: `rationalTaylorNumerator center Q l * S ^ (τ - (2(l - r) - 1))`.
It represents `S ^ τ * c_l` when `2(l - r) - 1 ≤ τ`. -/
def commonTaylorNumerator (center : F) (Q : DifferentialPolynomial F r) (τ l : ℕ) :
    MvPolynomial (Fin (r + 1)) F :=
  rationalTaylorNumerator center Q l * initialJetSeparant center Q ^ (τ - (2 * (l - r) - 1))

/-- Over a field containing `F`, the common numerator over an `F`-algebra equals the field
common numerator. -/
theorem commonTaylorNumeratorOver_eq {E : Type*} [Field E] [Algebra F E]
    (center : E) (Q : DifferentialPolynomial E r) (τ l : ℕ) :
    commonTaylorNumeratorOver F center Q τ l = commonTaylorNumerator center Q τ l := by
  rw [commonTaylorNumeratorOver, commonTaylorNumerator, rationalTaylorNumeratorOver_eq]

/-- Mapping an algebra-valued common numerator into a field gives the common numerator of the
mapped equation. -/
theorem map_commonTaylorNumeratorOver_eq {A E : Type*} [CommRing A] [Algebra F A]
    [Field E] [Algebra F E] (φ : A →ₐ[F] E) (center : A)
    (Q : DifferentialPolynomial A r) (τ l : ℕ) :
    map φ.toRingHom (commonTaylorNumeratorOver F center Q τ l) =
      commonTaylorNumerator (φ center) (map φ.toRingHom Q) τ l := by
  rw [map_commonTaylorNumeratorOver, commonTaylorNumeratorOver_eq]

/-- If `2(l - r) - 1 ≤ τ`, the common numerator of `c_l` has total degree at most
`1 + τ (jetTotalDegree Q - 1)`. -/
theorem totalDegree_commonTaylorNumerator_le (center : F) (Q : DifferentialPolynomial F r)
    {τ l : ℕ} (hl : 2 * (l - r) - 1 ≤ τ) :
    (commonTaylorNumerator center Q τ l).totalDegree ≤ rationalTaylorCutDegreeBound Q τ := by
  have hd := totalDegree_rationalTaylorNumerator_le center Q l
  have hp := (totalDegree_pow (initialJetSeparant center Q) (τ - (2 * (l - r) - 1))).trans
    (Nat.mul_le_mul_left _ (totalDegree_initialJetSeparant_le center Q))
  have hm := totalDegree_mul (rationalTaylorNumerator center Q l)
    (initialJetSeparant center Q ^ (τ - (2 * (l - r) - 1)))
  have he : τ * (jetTotalDegree Q - 1) = (τ - (2 * (l - r) - 1)) * (jetTotalDegree Q - 1) +
      (2 * (l - r) - 1) * (jetTotalDegree Q - 1) := by
    rw [← add_mul, Nat.sub_add_cancel hl]
  rw [commonTaylorNumerator, rationalTaylorCutDegreeBound]
  linarith

/-- If `2(l - r) - 1 ≤ τ` and the separant `S` does not vanish at `jet`, the common numerator
evaluates to `S ^ τ * c_l`. The separant hypothesis is needed when `τ = 2(l - r) - 1 > 0`: then
the rational coefficient is `0` at `S = 0` by the convention on division by zero, while the
numerator need not vanish. -/
theorem aeval_commonTaylorNumerator (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) {τ l : ℕ} (hl : 2 * (l - r) - 1 ≤ τ)
    (hS : aeval jet (initialJetSeparant center Q) ≠ 0) :
    aeval jet (commonTaylorNumerator center Q τ l) =
      aeval jet (initialJetSeparant center Q) ^ τ * rationalTaylorCoefficient center Q jet l := by
  rw [commonTaylorNumerator, map_mul, map_pow, rationalTaylorCoefficient]
  have he : aeval jet (initialJetSeparant center Q) ^ τ =
      aeval jet (initialJetSeparant center Q) ^ (τ - (2 * (l - r) - 1)) *
        aeval jet (initialJetSeparant center Q) ^ (2 * (l - r) - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [he]
  field_simp
def rationalTaylorPolynomial (center : F) (Q : DifferentialPolynomial F r) (K : ℕ)
    (jet : Fin (r + 1) → F) : Polynomial F :=
  Polynomial.centeredCoefficientPrefix center (rationalTaylorCoefficient center Q jet) K
end
end PolynomialDifferential
