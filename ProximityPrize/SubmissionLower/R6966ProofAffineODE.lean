import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

set_option Elab.async false

namespace Research6966.AffineODE

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Numerators of the linear and constant terms after clearing the n-th
derivative of a solution of A*y' = B*y + C by A^n. -/
def pair (δ : R → R) (A B C : R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 =>
    let (l, m) := pair δ A B C n
    (A * δ l - n * δ A * l + B * l, A * δ m - n * δ A * m + C * l)

private theorem clear_power (D : S →+ S) (one : D 1 = 0)
    (mul : ∀ a b, D (a*b) = D a*b + a*D b) (a : S) (n : ℕ) :
    a * D (a^n) = n * a^n * D a := by
  induction n with
  | zero => simp [one]
  | succ n ih =>
    rw [pow_succ, mul, Nat.cast_succ]; linear_combination a * ih

/-- Specializing the two seed coefficients commutes with abscissa
differentiation. No nonzero initial value or separant at a code node is needed. -/
theorem cleared_derivatives (δ : R → R) (D : S →+ S) (f : R →+* S)
    (one : D 1 = 0) (mul : ∀ a b, D (a*b) = D a*b + a*D b)
    (coeff : ∀ a, D (f a) = f (δ a)) (A B C : R) (y : S)
    (ode : f A * D y = f B * y + f C) (n : ℕ) :
    f A ^ n * D^[n] y = f (pair δ A B C n).1 * y + f (pair δ A B C n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have diff := congrArg D ih
    simp only [mul, map_add, coeff] at diff
    rw [Function.iterate_succ_apply', pow_succ, pair]
    simp only [map_add, map_sub, map_mul, map_natCast]
    have power := clear_power D one mul (f A) n
    rw [coeff] at power
    linear_combination f A * diff + f (pair δ A B C n).1 * ode
      - (D^[n] y) * power - (n:S) * f (δ A) * ih





























/-- Put every Taylor coefficient over the same denominator. The weights are
the scalar evaluation weights at a physical coordinate. -/
def response (d : ℕ) (weights : ℕ → R) (A : R) (p : ℕ → R) : R :=
  ∑ i ∈ Finset.range (d+1), weights i * A^(d-i) * p i

theorem common_denominator (A : R) (f : R →+* S) (y : S)
    (l m : ℕ → R) (v : ℕ → S) (d : ℕ) (weights : ℕ → R)
    (entry : ∀ i ≤ d, f A^i * v i = f (l i)*y + f (m i)) :
    f A^d * (∑ i ∈ Finset.range (d+1), f (weights i)*v i) =
        f (response d weights A l)*y + f (response d weights A m) := by
  simp only [response,map_sum,map_mul,map_pow,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  conv_lhs => rw [←Nat.sub_add_cancel le,pow_add]
  linear_combination f (weights i)*f A^(d-i)*entry i le



















open Polynomial in
theorem evaluation_from_derivatives {k : Type*} [Field k] (p : k[X]) (x t : k)
    (d : ℕ) (deg : p.natDegree≤d) (fac : ∀ i ≤ d, (i.factorial : k)≠0) :
    p.eval t = ∑ i ∈ Finset.range (d+1), ((t-x)^i / (i.factorial:k)) *
      (derivative^[i] p).eval x := by
  calc
    _ = (taylor x p).eval (t-x) := (taylor_eval_sub x p t).symm
    _ = _ := by
      rw [(taylor x p).eval_eq_sum_range' (n:=d+1) (by rw [natDegree_taylor]; omega) (t-x)]
      apply Finset.sum_congr rfl
      intro i hi
      have le:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have h := congrFun (factorial_smul_hasseDeriv (R:=k) i) p
      change i.factorial • (hasseDeriv i p) = derivative^[i] p at h
      rw [taylor_coeff,←h, show (i.factorial • (hasseDeriv i p)).eval x =
        i.factorial • (hasseDeriv i p).eval x from map_nsmul (evalRingHom x) _ _,nsmul_eq_mul]
      field_simp [fac i le]





end Research6966.AffineODE
