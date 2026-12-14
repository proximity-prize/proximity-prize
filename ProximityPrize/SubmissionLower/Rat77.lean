import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Residual77
import ProximityPrize.SubmissionLower.Jet77
import ProximityPrize.SubmissionLower.ClearedSubstitution77
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/RationalTaylor.lean
namespace PolynomialDifferential

noncomputable section

open MvPolynomial
open scoped BigOperators

/-! ### Common separant exponents -/

/-- A common separant exponent `τ` is sufficient for a length-`K` chart when it dominates the
denominator exponent `2(l - r) - 1` of every coefficient `c_l` with `l < K`. With natural
subtraction the exponent is zero for the initial coordinates `l ≤ r`. -/
def TaylorExponentSufficient (r K τ : ℕ) : Prop :=
  ∀ l : Fin K, 2 * (l.val - r) - 1 ≤ τ

/-- A larger common exponent is still sufficient. -/
theorem TaylorExponentSufficient.mono {r K τ τ' : ℕ}
    (hτ : TaylorExponentSufficient r K τ) (h : τ ≤ τ') :
    TaylorExponentSufficient r K τ' :=
  fun l ↦ (hτ l).trans h

/-- The exponent `2K` is sufficient at every differential order. -/
theorem taylorExponentSufficient_two_mul (r K : ℕ) :
    TaylorExponentSufficient r K (2 * K) := by
  intro l
  omega

/-- The exponent `2K - 3` is sufficient at every differential order. The worst case is `r = 0`
and `l = K - 1`, where the exponent is exactly `2K - 3` for `K ≥ 2`. For `K ≤ 1` the only
possible coordinate is `l = 0`, whose exponent is zero, so natural subtraction needs no length
hypothesis. -/
theorem taylorExponentSufficient_two_mul_sub_three (r K : ℕ) :
    TaylorExponentSufficient r K (2 * K - 3) := by
  intro l
  omega

/-- For a first-order equation and a chart of length `D + 1`, the exponent `2D - 3` is
sufficient, and it is attained at `l = D` when `D ≥ 2`. At `D ≤ 1` no coefficient after the initial
pair is reconstructed and the exponent is zero. -/
theorem taylorExponentSufficient_firstOrder_tight (D : ℕ) :
    TaylorExponentSufficient 1 (D + 1) (2 * D - 3) := by
  intro l
  omega

/-! ### The separant at the initial jet -/

section CommSemiring

variable {F : Type*} [CommSemiring F] {r : ℕ}
theorem totalDegree_initialJetSeparant_le (center : F) (Q : DifferentialPolynomial F r) :
    (initialJetSeparant center Q).totalDegree ≤ jetTotalDegree Q - 1 := by
  have hw : (jetDegreeWeight : JetVariable r → ℕ) = fun i ↦ i.elim 0 (fun _ ↦ 1) := by
    funext i
    cases i <;> rfl
  rw [← weightedTotalDegree_one]
  refine le_trans (weightedTotalDegree_aeval_le_of_le
    (fun i : Option (Fin (r + 1)) ↦ i.elim 0 (fun _ ↦ 1))
    (1 : Fin (r + 1) → ℕ) _ _ ?_) ?_
  · intro i
    cases i with
    | none => simp
    | some j =>
      simp only [Option.elim_some, weightedTotalDegree_one]
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [← hw]
    exact separant_total_le Q (Fin.last r)

/-- Evaluating the initial separant at a jet is `jetEvaluation` of the separant at `center`. -/
theorem aeval_initialJetSeparant (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) :
    aeval jet (initialJetSeparant center Q) =
      jetEvaluation (separant Q (Fin.last r)) center jet := by
  have he : (aeval jet).comp (aeval (fun i : Option (Fin (r + 1)) ↦
      i.elim (C center) MvPolynomial.X)) = aeval (fun i ↦ i.elim center jet) := by
    apply algHom_ext
    intro i
    cases i <;> simp
  have ht := DFunLike.congr_fun he (separant Q (Fin.last r))
  have hfun : (fun i : Option (Fin (r + 1)) ↦ i.elim center jet) =
      (fun i ↦ match i with | none => center | some j => jet j) := by
    funext i
    cases i <;> rfl
  rw [hfun] at ht
  exact ht

/-- A coefficient map sends the initial separant of `Q` at `center` to the initial separant of
the mapped polynomial at the mapped center. -/
theorem map_initialJetSeparant {B : Type*} [CommSemiring B] (f : F →+* B) (center : F)
    (Q : DifferentialPolynomial F r) :
    map f (initialJetSeparant center Q) = initialJetSeparant (f center) (map f Q) := by
  simp only [initialJetSeparant, initialJetEquation, aeval_def, algebraMap_eq, map_eval₂]
  simp only [separant, ← pderiv_map]
  congr 1
  funext i
  cases i <;> simp

end CommSemiring
variable {F : Type*} [Field F] {r : ℕ}

/-- The numerator of the rational Taylor coefficient `c_l`, a polynomial in the initial jet.

For `l ≤ r` it is the coordinate `Y_l`. For `l > r` it is
`-(l choose r)⁻¹` times the cleared substitution of the earlier numerators, with denominator
exponents `2(i - r) - 1` and budget `2(l - r) - 2`, into the coefficient of `ξ ^ (l - r)` of the
universal residual on the chart of length `l`. If `(l choose r) = 0` in `F`, the inverse is zero
and so is the numerator; the rational equations then hold only under the pivot hypothesis of
`rationalTaylorCoefficient_residual`. -/
def rationalTaylorNumerator (center : F) (Q : DifferentialPolynomial F r)
    (l : ℕ) : MvPolynomial (Fin (r + 1)) F :=
  if hl : l < r + 1 then MvPolynomial.X ⟨l, hl⟩ else
    -C ((l.choose r : F)⁻¹) *
      clearedSubstitution C (initialJetSeparant center Q)
        (fun i : Fin l ↦ rationalTaylorNumerator center Q i.val)
        (fun i ↦ 2 * (i.val - r) - 1) (2 * (l - r) - 2)
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l - r))
termination_by l

/-- The residual coefficient used at step `l` fits the denominator budget `2(l - r) - 2`. -/
private theorem residual_coeff_denominator_budget (center : F) (Q : DifferentialPolynomial F r)
    (l : ℕ) :
    ∀ m ∈ ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff
        (l - r)).support,
      Finsupp.weight (fun i : Fin l ↦ 2 * (i.val - r) - 1) m ≤ 2 * (l - r) - 2 :=
  fun m hm ↦ denominator_weight_le_of_mem_universalTaylorResidual_coeff
    (by omega : l ≤ r + (l - r)) center Q m hm

/-- The numerator of `c_l` has total degree at most `(2(l - r) - 1) * (jetTotalDegree Q - 1) + 1`.
For `l ≤ r` the bound is `1`, the degree of a coordinate. There is no hypothesis on `Q`: when
`jetTotalDegree Q = 0` the residual coefficients are constants and the bound is `1`. -/
theorem totalDegree_rationalTaylorNumerator_le (center : F) (Q : DifferentialPolynomial F r)
    (l : ℕ) :
    (rationalTaylorNumerator center Q l).totalDegree ≤
      (2 * (l - r) - 1) * (jetTotalDegree Q - 1) + 1 := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rw [rationalTaylorNumerator]
    split_ifs with hl
    · exact (totalDegree_monomial_le _ _).trans (by simp)
    · have hN : ∀ i : Fin l,
          (rationalTaylorNumerator center Q i.val).totalDegree ≤
            (2 * (i.val - r) - 1) * (jetTotalDegree Q - 1) + 1 :=
        fun i ↦ ih i.val i.isLt
      have hd := totalDegree_clearedSubstitution
        (initialJetSeparant center Q)
        (fun i : Fin l ↦ rationalTaylorNumerator center Q i.val)
        (fun i ↦ 2 * (i.val - r) - 1) (2 * (l - r) - 2)
        (jetTotalDegree Q - 1) (jetTotalDegree Q)
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l - r))
        (totalDegree_initialJetSeparant_le center Q) hN
        (residual_coeff_denominator_budget center Q l)
        (totalDegree_universalTaylorResidual_coeff_le l center Q (l - r))
      have hp := totalDegree_mul
        (-C ((l.choose r : F)⁻¹))
        (clearedSubstitution C (initialJetSeparant center Q)
          (fun i : Fin l ↦ rationalTaylorNumerator center Q i.val)
          (fun i ↦ 2 * (i.val - r) - 1) (2 * (l - r) - 2)
          ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l - r)))
      simp only [totalDegree_neg, totalDegree_C, zero_add] at hp
      have he : 2 * (l - r) - 1 = (2 * (l - r) - 2) + 1 := by omega
      rw [he]
      have hv : jetTotalDegree Q ≤ (jetTotalDegree Q - 1) + 1 := by omega
      nlinarith [hp.trans hd]

/-- The rational Taylor coefficient `c_l` at an initial jet: the numerator evaluated at the jet,
divided by the separant at the jet to the power `2(l - r) - 1`. If the separant vanishes at the
jet, every coefficient with `l > r` is zero because division by zero is zero; the coefficients
are meaningful only where the separant is nonzero. -/
def rationalTaylorCoefficient (center : F) (Q : DifferentialPolynomial F r)
    (jet : Fin (r + 1) → F) (l : ℕ) : F :=
  aeval jet (rationalTaylorNumerator center Q l) /
    aeval jet (initialJetSeparant center Q) ^ (2 * (l - r) - 1)
end
end PolynomialDifferential
