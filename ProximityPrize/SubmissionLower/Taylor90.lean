import ProximityPrize.SubmissionLower.ChartEval77
import ProximityPrize.SubmissionLower.Deriv77
import ProximityPrize.SubmissionLower.OptDiff77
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
variable {F : Type*} [Field F] {r : ℕ}
theorem eval_rationalTaylorPolynomial (center : F) (Q : DifferentialPolynomial F r) (K : ℕ)
    (jet : Fin (r + 1) → F) (x : F) :
    (rationalTaylorPolynomial center Q K jet).eval x =
      ∑ l : Fin K, rationalTaylorCoefficient center Q jet l.val * (x - center) ^ l.val := by
  have he := congrArg (fun p : Polynomial F ↦ p.eval (x - center))
    (Polynomial.taylor_centeredCoefficientPrefix center (rationalTaylorCoefficient center Q jet) K)
  simpa [rationalTaylorPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Polynomial.taylor_eval] using he
def taylorAgreementEquation (center : F) (Q : DifferentialPolynomial F r) (K τ : ℕ) (x y : F) :
    MvPolynomial (Fin (r + 1)) F :=
  (∑ l : Fin K, C ((x - center) ^ l.val) * commonTaylorNumerator center Q τ l.val) -
    C y * initialJetSeparant center Q ^ τ

/-- For a sufficient exponent, every agreement equation has total degree at most
`1 + τ (jetTotalDegree Q - 1)`. -/
theorem totalDegree_taylorAgreementEquation_le (center : F) (Q : DifferentialPolynomial F r)
    {K τ : ℕ} (hτ : TaylorExponentSufficient r K τ) (x y : F) :
    (taylorAgreementEquation center Q K τ x y).totalDegree ≤ rationalTaylorCutDegreeBound Q τ := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro l _
    exact (totalDegree_mul _ _).trans (by
      simpa only [totalDegree_C, zero_add] using
        totalDegree_commonTaylorNumerator_le center Q (hτ l))
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add, rationalTaylorCutDegreeBound]
    exact ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _
      (totalDegree_initialJetSeparant_le center Q))).trans (Nat.le_add_left _ _)

/-- For a sufficient exponent and `S ≠ 0`, the agreement equation evaluates to `S ^ τ` times the
discrepancy of the reconstructed polynomial at `x` from `y`. -/
theorem aeval_taylorAgreementEquation (center : F) (Q : DifferentialPolynomial F r)
    {K τ : ℕ} (hτ : TaylorExponentSufficient r K τ) (jet : Fin (r + 1) → F)
    (hS : aeval jet (initialJetSeparant center Q) ≠ 0) (x y : F) :
    aeval jet (taylorAgreementEquation center Q K τ x y) =
      aeval jet (initialJetSeparant center Q) ^ τ *
        ((rationalTaylorPolynomial center Q K jet).eval x - y) := by
  rw [taylorAgreementEquation, map_sub, map_sum, eval_rationalTaylorPolynomial, mul_sub,
    Finset.mul_sum]
  simp only [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, map_pow]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [aeval_commonTaylorNumerator center Q jet (hτ l) hS]
    ring
  · ring

/-- For a sufficient exponent and `S ≠ 0`, the agreement equation at `(x, y)` vanishes exactly
when the reconstructed polynomial takes the value `y` at `x`. -/
theorem taylorAgreementEquation_eq_zero_iff (center : F) (Q : DifferentialPolynomial F r)
    {K τ : ℕ} (hτ : TaylorExponentSufficient r K τ) (jet : Fin (r + 1) → F)
    (hS : aeval jet (initialJetSeparant center Q) ≠ 0) (x y : F) :
    aeval jet (taylorAgreementEquation center Q K τ x y) = 0 ↔
      (rationalTaylorPolynomial center Q K jet).eval x = y := by
  rw [aeval_taylorAgreementEquation center Q hτ jet hS x y, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hS), sub_eq_zero]

section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/TaylorChartAlgebra.lean
def taylorAgreementEquationOver (center : A) (Q : DifferentialPolynomial A r) (K : ℕ)
    (x y : A) (τ : ℕ) : MvPolynomial (Fin (r + 1)) A :=
  (∑ l : Fin K, C ((x - center) ^ l.val) *
    commonTaylorNumeratorOver F center Q τ l.val) - C y * initialJetSeparant center Q ^ τ

/-- Coefficient specialization maps an algebra-valued agreement equation to the corresponding
agreement equation. -/
theorem map_taylorAgreementEquationOver (φ : A →ₐ[F] B) (center : A)
    (Q : DifferentialPolynomial A r) (K : ℕ) (x y : A) (τ : ℕ) :
    map φ.toRingHom (taylorAgreementEquationOver (F := F) center Q K x y (τ := τ)) =
      taylorAgreementEquationOver (F := F) (φ center) (map φ.toRingHom Q) K
        (φ x) (φ y) (τ := τ) := by
  simp only [taylorAgreementEquationOver, map_sub, map_sum, map_mul, map_C, map_pow,
    map_commonTaylorNumeratorOver, map_initialJetSeparant]
  rfl

/-- Specializing an algebra-valued agreement equation to a field gives the field-valued cut. -/
theorem map_taylorAgreementEquationOver_eq {E : Type*} [Field E] [Algebra F E]
    (φ : A →ₐ[F] E) (center : A) (Q : DifferentialPolynomial A r) (K : ℕ) (x y : A)
    (τ : ℕ) :
    map φ.toRingHom (taylorAgreementEquationOver (F := F) center Q K x y (τ := τ)) =
      taylorAgreementEquation (φ center) (map φ.toRingHom Q) K τ (φ x) (φ y) := by
  rw [map_taylorAgreementEquationOver (τ := τ)]
  simp only [taylorAgreementEquationOver, taylorAgreementEquation,
    commonTaylorNumeratorOver_eq]

end
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/RationalTaylorBidegree.lean
theorem degreeOf_taylorAgreementEquationOver_firstOrder (center x y : Polynomial F)
    (Q : DifferentialPolynomial (Polynomial F) 1) (r K τ : ℕ)
    (hτ : TaylorExponentSufficient 1 K τ)
    (hderiv : Q.degreeOf (some 1) ≤ r) :
    (taylorAgreementEquationOver (F := F) center Q K x y (τ := τ)).degreeOf 1 ≤
      τ * (r - 1) + (K - 1) := by
  unfold taylorAgreementEquationOver
  apply (degreeOf_sub_le _ _ _).trans
  apply max_le
  · apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro l _
    apply (degreeOf_mul_le _ _ _).trans
    simp only [degreeOf_C, zero_add]
    exact (degreeOf_commonTaylorNumeratorOver_firstOrder
      center Q r K τ hτ hderiv l).trans (by omega)
  · apply (degreeOf_mul_le _ _ _).trans
    simp only [degreeOf_C, zero_add]
    exact (degreeOf_pow_le _ _ _).trans
      ((Nat.mul_le_mul_left τ ((degreeOf_initialJetSeparant_le _ Q).trans
        (Nat.sub_le_sub_right hderiv 1))).trans (by omega))

/-- In a first-order Taylor chart over a field, the agreement equation has degree at most
`τ * (r - 1) + (K - 1)` in the first-derivative variable when `Q` has degree at most `r` there. -/
theorem degreeOf_taylorAgreementEquation_firstOrder_le (center : F)
    (Q : DifferentialPolynomial F 1) (r K τ : ℕ)
    (hτ : TaylorExponentSufficient 1 K τ)
    (hderiv : Q.degreeOf (some 1) ≤ r) (x y : F) :
    (taylorAgreementEquation center Q K x y (τ := τ)).degreeOf 1 ≤
      τ * (r - 1) + (K - 1) := by
  let Qover : DifferentialPolynomial (Polynomial F) 1 := MvPolynomial.map Polynomial.C Q
  have hderiv' : Q.degreeOf (some 1) ≤ r := hderiv
  rw [MvPolynomial.degreeOf_def] at hderiv'
  have hQover : Qover.degreeOf (some 1) ≤ r := by
    rw [MvPolynomial.degreeOf_def]
    change Multiset.count (some 1) (MvPolynomial.map Polynomial.C Q).degrees ≤ r
    exact (Multiset.count_le_of_le (some 1)
      (MvPolynomial.degrees_map_le (p := Q) (f := Polynomial.C))).trans hderiv'
  have hover := degreeOf_taylorAgreementEquationOver_firstOrder
    (Polynomial.C center) (Polynomial.C x) (Polynomial.C y) Qover r K τ hτ hQover
  have hmap :
      (MvPolynomial.map (Polynomial.aeval (0 : F)).toRingHom
        (taylorAgreementEquationOver (F := F) (Polynomial.C center) Qover K
          (Polynomial.C x) (Polynomial.C y) (τ := τ))).degreeOf 1 ≤
        (taylorAgreementEquationOver (F := F) (Polynomial.C center) Qover K
          (Polynomial.C x) (Polynomial.C y) (τ := τ)).degreeOf 1 := by
    simp only [MvPolynomial.degreeOf_def]
    exact Multiset.count_le_of_le 1
      (MvPolynomial.degrees_map_le
        (p := taylorAgreementEquationOver (F := F) (Polynomial.C center) Qover K
          (Polynomial.C x) (Polynomial.C y) (τ := τ))
        (f := (Polynomial.aeval (0 : F)).toRingHom))
  have hQeval :
      MvPolynomial.map (Polynomial.aeval (0 : F)).toRingHom Qover = Q := by
    dsimp only [Qover]
    rw [MvPolynomial.map_map]
    have he : (Polynomial.aeval (0 : F)).toRingHom.comp Polynomial.C = RingHom.id F := by
      ext a
      simp
    rw [he]
    exact MvPolynomial.map_id Q
  have hspec := map_taylorAgreementEquationOver_eq
    (F := F) (φ := Polynomial.aeval (0 : F)) (Polynomial.C center) Qover K
      (Polynomial.C x) (Polynomial.C y) τ
  rw [hQeval] at hspec
  have hspec' :
      MvPolynomial.map (Polynomial.aeval (0 : F)).toRingHom
          (taylorAgreementEquationOver (F := F) (Polynomial.C center) Qover K
            (Polynomial.C x) (Polynomial.C y) (τ := τ)) =
        taylorAgreementEquation center Q K x y (τ := τ) := by
    simpa using hspec
  rw [← hspec']
  exact hmap.trans hover

end
end PolynomialDifferential
