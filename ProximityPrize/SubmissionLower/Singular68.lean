import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.RootSplit68
import ProximityPrize.SubmissionLower.Separable68
set_option Elab.async false
section
namespace Sol1.C57
open Polynomial PolynomialDifferential MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
variable {E : Type*} [Field E]
def singularEquation (d : ℕ) (Q : DifferentialPolynomial E (d + 1)) : DifferentialPolynomial E d :=
  let f := ordinaryRootPolynomial (topReindex d Q)
  Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1)
theorem singularEquation_ne_zero (d : ℕ) (Q : DifferentialPolynomial E (d + 1))
    (hchar : ringChar E = 0 ∨ jetDegree Q (Fin.last (d + 1)) < ringChar E) :
    singularEquation d Q ≠ 0 := by
  apply Polynomial.resultant_derivative_ne_zero_ordinaryRootPolynomial
  rwa [topReindex_degree]
end
end Sol1.C57
end
