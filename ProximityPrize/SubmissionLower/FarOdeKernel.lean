import ProximityPrize.SubmissionLower.Fast005

/-! Polynomial solutions of the reference homogeneous first-order equation
are proportional below the characteristic. -/

set_option Elab.async false
noncomputable section
namespace Lower6960.ShortOde
open Polynomial Finset

variable {F E : Type} [Field F] [Field E]

private theorem euler_coeff (P : F[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * (n : F) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private theorem euler_degree (P : F[X]) :
    (X * P.derivative).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [euler_coeff, coeff_eq_zero_of_natDegree_lt h, zero_mul]

private theorem same_degree {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) :
    P.natDegree = Q.natDegree := by
  have eq : X * P.derivative * Q = P * (X * Q.derivative) := by
    rw [mul_assoc, wr, mul_left_comm]
  have h := congrArg (fun R : F[X] => R.coeff (P.natDegree + Q.natDegree)) eq
  rw [coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q), euler_coeff, euler_coeff,
    coeff_natDegree, coeff_natDegree] at h
  apply CharP.natCast_injOn_Iio F p pd qd
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hq)
  rw [h, mul_assoc, mul_comm (Q.natDegree : F)]

theorem same_zero {p : ℕ} [CharP F p] {P Q : F[X]}
    (hp : P ≠ 0) (hq : Q ≠ 0) (pd : P.natDegree < p) (qd : Q.natDegree < p)
    (wr : P.derivative * Q = P * Q.derivative) {x : F} (hx : P.eval x = 0) :
    Q.eval x = 0 := by
  have eq := same_degree hp hq pd qd wr
  let R := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  have rd : R.natDegree ≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans eq.ge)
      (natDegree_C_mul_le _ _))
  have zero : R = 0 := by
    by_contra hr
    have w : P.derivative * R = P * R.derivative := by
      simp only [R, derivative_sub, derivative_C_mul]
      linear_combination C P.leadingCoeff * wr
    have de := same_degree hp hr pd (lt_of_le_of_lt rd pd) w
    have vanish : R.coeff P.natDegree = 0 := by
      unfold R
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree, eq, coeff_natDegree,
        mul_comm, sub_self]
    rw [de, coeff_natDegree] at vanish
    exact leadingCoeff_ne_zero.mpr hr vanish
  have h := congrArg (fun S : F[X] => S.eval x) zero
  simp only [R, eval_sub, eval_mul, eval_C, hx, mul_zero, sub_zero, eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (leadingCoeff_ne_zero.mpr hp)

theorem wronskian (j : F[X] →+* E) (inj : Function.Injective j) {a b : E} (ha : a ≠ 0)
    {P Q : F[X]} (p : a * j P.derivative + b * j P = 0)
    (q : a * j Q.derivative + b * j Q = 0) :
    P.derivative * Q = P * Q.derivative := by
  apply inj
  rw [map_mul, map_mul]
  apply mul_left_cancel₀ ha
  linear_combination j Q * p - j P * q

end Lower6960.ShortOde
