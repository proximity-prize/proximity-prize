import ProximityPrize.SubmissionLower.Opt77
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.SupportWeight77
import ProximityPrize.SubmissionLower.JetTotal68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/TaylorResidual.lean
namespace PolynomialDifferential

noncomputable section

open MvPolynomial
open scoped BigOperators

section CommSemiring

variable {F : Type*} [CommSemiring F]

/-- The `j`-th Hasse derivative of `∑ l < K, c_l ξ ^ l`, as a polynomial in the displacement
`ξ` (variable `none`) and the symbolic coefficients `c_l` (variable `some l`). It is
`∑ l ≥ j, (l choose j) c_l ξ ^ (l - j)`. -/
def universalTaylorJet (K j : ℕ) : MvPolynomial (Option (Fin K)) F :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ j ≤ l.val),
    monomial (Finsupp.single (some l) 1 + Finsupp.single none (l.val - j))
      (Nat.choose l.val j : F)
abbrev taylorWeight (K r : ℕ) : Option (Fin K) → ℕ :=
  fun i ↦ i.elim 0 (fun l ↦ l.val - r)

/-- Every monomial of a jet of order `j ≤ r` has Taylor weight at most its displacement
exponent. The monomial `c_l ξ ^ (l - j)` has weight `l - r ≤ l - j`. -/
theorem universalTaylorJet_mem_supportWeightLE (K j r : ℕ) (hj : j ≤ r) :
    universalTaylorJet (F := F) K j ∈ supportWeightLE
      (Finsupp.weight (taylorWeight K r)) (Finsupp.applyAddHom none) := by
  classical
  apply Subalgebra.sum_mem
  intro l _
  apply monomial_mem_supportWeightLE
  simp only [map_add, Finsupp.weight_single, one_smul, Option.elim_some,
    Option.elim_none, smul_zero, add_zero, Finsupp.applyAddHom_apply,
    Finsupp.single_apply, Option.some_ne_none, ↓reduceIte, zero_add]
  omega

/-- The universal residual of an order-`r` differential polynomial `Q` along a length-`K` Taylor
chart at `center`. The independent variable becomes `center + ξ` and the jet variable `Y_j`
becomes `universalTaylorJet K j`. -/
def universalTaylorResidual {r : ℕ} (K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) : MvPolynomial (Option (Fin K)) F :=
  aeval (fun i ↦ i.elim (C center + MvPolynomial.X none) (fun j ↦ universalTaylorJet K j.val)) Q

/-- Every monomial of the universal residual has Taylor weight at most its displacement
exponent. No degree or characteristic hypothesis on `Q` is needed, because each substituted
generator satisfies the inequality and it is preserved by products and sums. -/
theorem universalTaylorResidual_mem_supportWeightLE {r : ℕ} (K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) :
    universalTaylorResidual K center Q ∈ supportWeightLE
      (Finsupp.weight (taylorWeight K r)) (Finsupp.applyAddHom none) := by
  apply aeval_mem_supportWeightLE
  intro i
  cases i with
  | none =>
    apply Subalgebra.add_mem
    · exact (supportWeightLE _ _).algebraMap_mem center
    · apply monomial_mem_supportWeightLE
      simp [Finsupp.weight_single]
  | some j => exact universalTaylorJet_mem_supportWeightLE K j.val r (by omega)

/-- Every monomial `m` of the coefficient of `ξ ^ h` in the universal residual satisfies
`∑ l, (l - r) * m l ≤ h`. -/
theorem weight_le_of_mem_universalTaylorResidual_coeff {r : ℕ} (K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) (h : ℕ) (m : Fin K →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin K) (universalTaylorResidual K center Q)).coeff h).support) :
    Finsupp.weight (fun l : Fin K ↦ l.val - r) m ≤ h :=
  weight_le_of_mem_coeff_optionEquivLeft _ _
    (universalTaylorResidual_mem_supportWeightLE K center Q) h m hm

/-- Separant-denominator budget. Suppose the chart has length `K ≤ r + h`, so it contains no
coefficient `c_l` with `l - r ≥ h`. If each `c_l` carries denominator exponent `2(l - r) - 1`,
every monomial of the coefficient of `ξ ^ h` has total denominator exponent at most `2h - 2`.

The length hypothesis is needed: at `K = r + h + 1`, the monomial `c_(r+h)` has exponent
`2h - 1`. -/
theorem denominator_weight_le_of_mem_universalTaylorResidual_coeff
    {r K h : ℕ} (hK : K ≤ r + h) (center : F)
    (Q : DifferentialPolynomial F r) (m : Fin K →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin K) (universalTaylorResidual K center Q)).coeff h).support) :
    Finsupp.weight (fun l : Fin K ↦ 2 * (l.val - r) - 1) m ≤ 2 * h - 2 :=
  Finsupp.weight_two_mul_sub_one_le (fun l : Fin K ↦ l.val - r) m
    (weight_le_of_mem_universalTaylorResidual_coeff K center Q h m hm)
    (fun l _ ↦ by omega)

/-- Every universal jet has degree at most one in the coefficient variables. -/
theorem weightedTotalDegree_universalTaylorJet_le (K j : ℕ) :
    (universalTaylorJet (F := F) K j).weightedTotalDegree
      (fun i : Option (Fin K) ↦ i.elim 0 (fun _ ↦ 1)) ≤ 1 := by
  classical
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sum_mem
  intro l _
  apply (monomial_mem_restrictWeightedDegree _ _ _ _).mpr
  left
  simp only [map_add, Finsupp.weight_single, Option.elim_some, Option.elim_none,
    smul_zero, add_zero, one_smul, le_refl]

/-- The degree of the universal residual in the coefficient variables is at most the total jet
degree of `Q`. The degree of `Q` in the independent variable does not contribute, since
`center + ξ` has coefficient degree zero. -/
theorem weightedTotalDegree_universalTaylorResidual_le {r : ℕ} (K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) :
    (universalTaylorResidual K center Q).weightedTotalDegree
        (fun i : Option (Fin K) ↦ i.elim 0 (fun _ ↦ 1)) ≤ jetTotalDegree Q := by
  have hw : (jetDegreeWeight : JetVariable r → ℕ) = fun i ↦ i.elim 0 (fun _ ↦ 1) := by
    funext i
    cases i <;> rfl
  rw [jetTotalDegree, hw]
  apply weightedTotalDegree_aeval_le_of_le
  intro i
  cases i with
  | none =>
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.add_mem
    · exact C_mem_restrictWeightedDegree _ _ _
    · exact X_mem_restrictWeightedDegree _ _ _ (by simp)
  | some j => exact weightedTotalDegree_universalTaylorJet_le K j.val

/-- Each displacement coefficient of the universal residual has total degree at most the total
jet degree of `Q`. -/
theorem totalDegree_universalTaylorResidual_coeff_le {r : ℕ} (K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) (h : ℕ) :
    ((optionEquivLeft F (Fin K) (universalTaylorResidual K center Q)).coeff h).totalDegree ≤
      jetTotalDegree Q := by
  rw [← weightedTotalDegree_one]
  exact (weightedTotalDegree_coeff_optionEquivLeft_le _ _ _).trans
    (weightedTotalDegree_universalTaylorResidual_le K center Q)

/-! ### Coefficient maps -/

section Map

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- The universal jet has natural-number coefficients, so every coefficient map fixes it. -/
@[simp]
theorem map_universalTaylorJet (f : A →+* B) (K j : ℕ) :
    map f (universalTaylorJet (F := A) K j) = universalTaylorJet (F := B) K j := by
  classical
  simp [universalTaylorJet]

/-- A coefficient map sends the universal residual of `Q` at `center` to the universal residual
of the mapped polynomial at the mapped center. -/
theorem map_universalTaylorResidual {r : ℕ} (f : A →+* B) (K : ℕ) (center : A)
    (Q : DifferentialPolynomial A r) :
    map f (universalTaylorResidual K center Q) =
      universalTaylorResidual K (f center) (map f Q) := by
  simp only [universalTaylorResidual, aeval_def, algebraMap_eq, map_eval₂]
  congr 1
  funext i
  cases i <;> simp

/-- A coefficient map sends each displacement coefficient of the universal residual to the
corresponding coefficient of the mapped residual. -/
theorem map_universalTaylorResidual_coeff {r : ℕ} (f : A →+* B) (K : ℕ) (center : A)
    (Q : DifferentialPolynomial A r) (h : ℕ) :
    map f ((optionEquivLeft A (Fin K) (universalTaylorResidual K center Q)).coeff h) =
      (optionEquivLeft B (Fin K)
        (universalTaylorResidual K (f center) (map f Q))).coeff h := by
  rw [← Polynomial.coeff_map, map_optionEquivLeft, map_universalTaylorResidual]

end Map

end CommSemiring
end
end PolynomialDifferential
