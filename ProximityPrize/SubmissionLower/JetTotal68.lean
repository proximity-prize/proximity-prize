import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.SourceCol68
import ProximityPrize.SubmissionLower.WeightDegree68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Kai Zhe Zheng
-/
-- Adapted from ArkLib/Data/Polynomial/Differential/JetDegree.lean
namespace PolynomialDifferential

noncomputable section

open Polynomial

variable {F : Type*} {d D : ℕ}

/-! ### Individual jet degree and separants -/

/-- The individual degree in the formal Hasse variable `Y_j`. -/
def jetDegree [CommSemiring F] (Q : DifferentialPolynomial F d) (j : Fin (d + 1)) : ℕ :=
  Q.degreeOf (some j)

/-- Formal partial derivative of `Q` in the Hasse variable `Y_j`. -/
def separant [CommSemiring F] (Q : DifferentialPolynomial F d) (j : Fin (d + 1)) :
    DifferentialPolynomial F d :=
  MvPolynomial.pderiv (some j) Q

def jetTotalDegree [CommSemiring F] (Q : DifferentialPolynomial F d) : ℕ :=
  Q.weightedTotalDegree jetDegreeWeight

/-- Support-wise characterization of total jet degree. -/
theorem jetTotalDegree_le_iff [CommSemiring F] (Q : DifferentialPolynomial F d) (Δ : ℕ) :
    jetTotalDegree Q ≤ Δ ↔ ∀ u ∈ Q.support, totalJetDegree u ≤ Δ := by
  classical
  unfold jetTotalDegree MvPolynomial.weightedTotalDegree totalJetDegree
  simp [Finset.sup_le_iff]

end
end PolynomialDifferential
