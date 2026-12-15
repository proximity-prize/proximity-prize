import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
set_option Elab.async false

open scoped BigOperators Polynomial
open Polynomial

namespace EulerJetDegree

variable {R : Type*} [CommRing R]

private def signedChoose (D i k : ℕ) : R :=
  ∑ r ∈ Finset.range (i + 1),
    (-1 : R) ^ r * (D-r).choose (i-r) * k.choose r









































/-- Euler-adjusted Hasse jet, using physical degree cap `D`. -/
noncomputable def euler (D i : ℕ) (f : (Polynomial R)) : (Polynomial R) :=
  ∑ r ∈ Finset.range (i+1),
    C ((-1 : R) ^ r * (D-r).choose (i-r)) * (X^r * hasseDeriv r f)















































end EulerJetDegree
