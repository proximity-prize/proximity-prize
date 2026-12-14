import ProximityPrize.SubmissionLower.Jet77
import ProximityPrize.SubmissionLower.PDeriv68
-- Adapted from ArkLib.Data.Polynomial.Differential.DerivativeDescent
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
namespace PolynomialDifferential

noncomputable section

variable {F : Type*} {d : ℕ} [CommSemiring F]
def jetDerivative (Q : DifferentialPolynomial F d) (s : Fin (d + 1)) (a : ℕ) :
    DifferentialPolynomial F d :=
  (MvPolynomial.pderiv (some s))^[a] Q

/-- `jetDerivative` is the iterate of `MvPolynomial.pderiv (some s)`. -/
theorem jetDerivative_eq_iterate (Q : DifferentialPolynomial F d) (s : Fin (d + 1)) (a : ℕ) :
    jetDerivative Q s a = (MvPolynomial.pderiv (some s))^[a] Q :=
  rfl

/-- Zero derivatives leave `Q` unchanged. -/
@[simp]
theorem jetDerivative_zero (Q : DifferentialPolynomial F d) (s : Fin (d + 1)) :
    jetDerivative Q s 0 = Q :=
  rfl

/-- The `(a + 1)`-fold derivative is the separant of the `a`-fold derivative. -/
@[simp]
theorem jetDerivative_succ (Q : DifferentialPolynomial F d) (s : Fin (d + 1)) (a : ℕ) :
    jetDerivative Q s (a + 1) = separant (jetDerivative Q s a) s :=
  Function.iterate_succ_apply' _ _ _

theorem jetDegree_jetDerivative_le (Q : DifferentialPolynomial F d) (s j : Fin (d + 1))
    (a : ℕ) : jetDegree (jetDerivative Q s a) j ≤ jetDegree Q j :=
  MvPolynomial.degreeOf_iterate_pderiv_le (some s) (some j) a Q

/-- `a` derivatives in a jet variable lower total jet degree by at least `a`. -/
theorem jetTotalDegree_jetDerivative_le_sub (Q : DifferentialPolynomial F d)
    (s : Fin (d + 1)) (a : ℕ) :
    jetTotalDegree (jetDerivative Q s a) ≤ jetTotalDegree Q - a := by
  induction a with
  | zero => simp [jetDerivative]
  | succ a ih =>
      rw [jetDerivative_succ]
      have hstep := separant_total_le (jetDerivative Q s a) s
      omega

end
end PolynomialDifferential
