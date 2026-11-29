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

namespace ProximityPrize.SubmissionBinaryLower

/-- Substitute `Z = z` and then `Y = P(X)` in a polynomial represented as
`F[Z][X][Y]`. -/
noncomputable def triEval {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (z : F) (P : Polynomial F) :
    Polynomial F :=
  Polynomial.eval P
    (Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q)

end ProximityPrize.SubmissionBinaryLower
