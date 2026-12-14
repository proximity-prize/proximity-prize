import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
namespace MvPolynomial
variable {R : Type*} [CommSemiring R]
/-
Copyright (c) 2026 Antoine Chambert-Loir, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, María Inés de Frutos-Fernández
-/
-- Adapted from Mathlib/Algebra/MvPolynomial/Coeff.lean with the lower benchmark import.
/-- A monomial in two variables equals `C a * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1`. -/
theorem monomial_fin_two (d : Fin 2 →₀ ℕ) (a : R) :
    monomial d a = C a * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
  rw [monomial_eq, mul_assoc, d.prod_fintype _ fun _ ↦ pow_zero _, Fin.prod_univ_two]
end MvPolynomial
