import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.RadicalSplit68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/MvPolynomial/RadicalSplit/Separable.lean
namespace MvPolynomial

noncomputable section

variable {R σ : Type*} [CommRing R] [UniqueFactorizationMonoid R]

/-- The positive-`none`-degree factor product, written as a univariate polynomial in `X none`. -/
def ordinaryRootPolynomial (Q : MvPolynomial (Option σ) R) :
    Polynomial (MvPolynomial σ R) :=
  optionEquivLeft R σ (radicalPrimPart none Q)

/-- The univariate degree of the ordinary-root polynomial is its degree in `X none`. -/
theorem natDegree_ordinaryRootPolynomial (Q : MvPolynomial (Option σ) R) :
    (ordinaryRootPolynomial Q).natDegree = degreeOf none (radicalPrimPart none Q) := by
  rw [ordinaryRootPolynomial, natDegree_optionEquivLeft]

end
end MvPolynomial
