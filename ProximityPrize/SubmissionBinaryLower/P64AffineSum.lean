import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.P64Interp

/-- Closed form of a sum of products of two affine functions of the index. -/
theorem six_mul_sum_range (a b c d : ℤ) (N : ℕ) :
    6 * ∑ j ∈ Finset.range N, (a - b * j) * (c - d * j) =
      6 * a * c * N - 3 * (a * d + b * c) * N * (N - 1) + b * d * (N - 1) * N * (2 * N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

end ProximityPrize.SubmissionBinaryLower.P64Interp
