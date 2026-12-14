import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetTotal68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- From ArkLib/Data/Polynomial/Differential/BaseChange.lean
namespace PolynomialDifferential
noncomputable section
variable {F E : Type*} {d : ℕ}
def polynomialJet [Semiring F] (a : F) (P : Polynomial F) : Fin (d + 1) → F :=
  fun i => (Polynomial.hasseDeriv i.val P).eval a
/-- Any coefficient map does not increase total degree in the jet variables. -/
theorem jetTotalDegree_map_le [CommSemiring F] [CommSemiring E] (f : F →+* E)
    (Q : DifferentialPolynomial F d) :
    jetTotalDegree (MvPolynomial.map f Q) ≤ jetTotalDegree Q := by
  classical
  rw [jetTotalDegree, MvPolynomial.weightedTotalDegree]
  apply Finset.sup_le_iff.mpr
  intro u hu
  exact MvPolynomial.le_weightedTotalDegree _ (MvPolynomial.support_map_subset f Q hu)

end
end PolynomialDifferential
