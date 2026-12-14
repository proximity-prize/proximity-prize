import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.JetFinite68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/Polynomial/HasseTaylor/Shift.lean
namespace Polynomial

noncomputable section

private theorem map_divX {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : (Polynomial R)) : p.divX.map f = (p.map f).divX := by
  ext n
  simp [coeff_divX]

section Semiring

variable {R : Type*} [Semiring R]

/-! ### Elementary shift quotients -/

/-- Removing the leading `Polynomial.X` from `Polynomial.X * p` recovers `p`. -/
private theorem divX_X_mul (p : (Polynomial R)) : (Polynomial.X * p).divX = p := by
  ext n
  simp [coeff_divX, coeff_X_mul]

/-- `Polynomial.X ^ m` divides the Taylor expansion at `a` iff the first `m` Hasse derivatives vanish. -/
theorem X_pow_dvd_taylor_iff (p : (Polynomial R)) (a : R) (m : ℕ) :
    Polynomial.X ^ m ∣ taylor a p ↔ ∀ i < m, (hasseDeriv i p).eval a = 0 := by
  rw [X_pow_dvd_iff]
  simp only [taylor_coeff]

/-- The quotient of the shifted increment `p(a + Polynomial.X) - p(a)` by `Polynomial.X`.

This is not the moving-point backward error defined later in this file. -/
def shiftIncrementQuotient (a : R) (p : (Polynomial R)) : (Polynomial R) :=
  (taylor a p).divX

/-- Decompose a Taylor shift into its center value and shifted increment quotient. -/
theorem taylor_eq_C_add_X_mul_shiftIncrementQuotient (p : (Polynomial R)) (a : R) :
    taylor a p = C (p.eval a) + Polynomial.X * shiftIncrementQuotient a p := by
  simpa only [shiftIncrementQuotient, taylor_coeff_zero, add_comm] using
    (X_mul_divX_add (taylor a p)).symm

/-- Decomposition with a caller-supplied center value. -/
theorem taylor_eq_C_add_X_mul_shiftIncrementQuotient_of_eval_eq {p : (Polynomial R)} {a y : R}
    (h : p.eval a = y) :
    taylor a p = C y + Polynomial.X * shiftIncrementQuotient a p := by
  simpa only [h] using taylor_eq_C_add_X_mul_shiftIncrementQuotient p a

/-- Coefficient `i` is Hasse derivative `i + 1`; normalization introduces an off-by-one. -/
theorem coeff_shiftIncrementQuotient (p : (Polynomial R)) (a : R) (i : ℕ) :
    (shiftIncrementQuotient a p).coeff i = (hasseDeriv (i + 1) p).eval a := by
  rw [shiftIncrementQuotient, coeff_divX, taylor_coeff]

/-- The increment quotient has degree one below the original polynomial. -/
theorem natDegree_shiftIncrementQuotient (p : (Polynomial R)) (a : R) :
    (shiftIncrementQuotient a p).natDegree = p.natDegree - 1 := by
  rw [shiftIncrementQuotient, natDegree_divX_eq_natDegree_tsub_one, natDegree_taylor]

/-- Vanishing orders one through `m` are equivalent to `Polynomial.X ^ m` dividing the increment quotient. -/
theorem X_pow_dvd_shiftIncrementQuotient_iff (p : (Polynomial R)) (a : R) (m : ℕ) :
    Polynomial.X ^ m ∣ shiftIncrementQuotient a p ↔
      ∀ i < m, (hasseDeriv (i + 1) p).eval a = 0 := by
  rw [X_pow_dvd_iff]
  simp only [coeff_shiftIncrementQuotient]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-! ### Hasse derivatives under shifts -/

/-- Hasse differentiation commutes with shifting the polynomial's input. -/
theorem hasseDeriv_taylor (p : (Polynomial R)) (a : R) (k : ℕ) :
    hasseDeriv k (taylor a p) = taylor a (hasseDeriv k p) := by
  ext n
  rw [hasseDeriv_coeff, taylor_coeff, taylor_coeff]
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := R) n k) p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, eval_smul, Nat.choose_symm_add]
  simp [nsmul_eq_mul]

end CommSemiring

section Ring

variable {R : Type*} [Ring R]

/-! ### Shifted-difference congruences -/

/-- Matching Hasse coefficients through order `m - 1` are equivalent to a shifted congruence
modulo `Polynomial.X ^ m`. -/
theorem X_pow_dvd_taylor_sub_iff (p q : (Polynomial R)) (a : R) (m : ℕ) :
    Polynomial.X ^ m ∣ taylor a p - taylor a q ↔
      ∀ i < m, (hasseDeriv i p).eval a = (hasseDeriv i q).eval a := by
  rw [← LinearMap.map_sub, X_pow_dvd_taylor_iff]
  simp only [LinearMap.map_sub, eval_sub, sub_eq_zero]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Scalar Hasse vanishing and root multiplicity -/

private theorem divX_sub (p q : (Polynomial R)) : (p - q).divX = p.divX - q.divX := by
  ext n
  simp [coeff_divX]

private theorem hasseDeriv_comp_C_mul_X (p : (Polynomial R)) (c : R) (k : ℕ) :
    hasseDeriv k (p.comp (C c * Polynomial.X)) =
      C (c ^ k) * (hasseDeriv k p).comp (C c * Polynomial.X) := by
  ext n
  simp only [hasseDeriv_coeff, coeff_C_mul, comp_C_mul_X_coeff, pow_add]
  ring

private theorem taylor_comp_C_mul_X (p : (Polynomial R)) (a c : R) :
    taylor a (p.comp (C c * Polynomial.X)) = (taylor (c * a) p).comp (C c * Polynomial.X) := by
  simp only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, mul_comp]
  congr 2
  rw [map_mul]
  ring

private theorem divX_comp_C_mul_X (q : (Polynomial R)) (c : R) :
    (q.comp (C c * Polynomial.X)).divX = C c * q.divX.comp (C c * Polynomial.X) := by
  ext n
  simp only [coeff_divX, comp_C_mul_X_coeff, coeff_C_mul, pow_succ]
  ring

/-- Hasse vanishing at `a` is equivalent to divisibility by the corresponding root factor. -/
theorem X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero (p : (Polynomial R)) (a : R) (m : ℕ) :
    (Polynomial.X - C a) ^ m ∣ p ↔ ∀ i < m, (hasseDeriv i p).eval a = 0 := by
  rw [X_sub_C_pow_dvd_iff]
  change Polynomial.X ^ m ∣ taylor a p ↔ ∀ i < m, (hasseDeriv i p).eval a = 0
  exact X_pow_dvd_taylor_iff p a m

/-- Hasse vanishing characterizes root multiplicity for a nonzero polynomial. -/
theorem hasseDeriv_eval_eq_zero_iff_le_rootMultiplicity {p : (Polynomial R)} (hp : p ≠ 0)
    (a : R) (m : ℕ) :
    (∀ i < m, (hasseDeriv i p).eval a = 0) ↔ m ≤ p.rootMultiplicity a :=
  (X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero p a m).symm.trans
    (le_rootMultiplicity_iff hp).symm

/-! ### Generic backward correction in shifted coordinates -/

private theorem Int.alternating_sum_choose_succ {n : ℕ} (hn : n ≠ 0) :
    (∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (n.choose (j + 1) : ℤ)) = 1 := by
  have h := Int.alternating_sum_range_choose_of_ne hn
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Int.natCast_one, pow_zero, one_mul] at h
  rw [show (∑ x ∈ Finset.range n, (-1 : ℤ) ^ (x + 1) * ↑(n.choose (x + 1))) =
      -(∑ x ∈ Finset.range n, (-1 : ℤ) ^ x * ↑(n.choose (x + 1))) by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring] at h
  omega

private theorem alternating_sum_choose_succ {n : ℕ} (hn : n ≠ 0) :
    (∑ j ∈ Finset.range n, (-1 : R) ^ j * (n.choose (j + 1) : R)) = 1 := by
  have h := congrArg (Int.castRingHom R) (Int.alternating_sum_choose_succ hn)
  simpa using h

/-- First `d` moving-Hasse correction terms for a polynomial in shifted coordinates. -/
def backwardHasseSum (d : ℕ) (q : (Polynomial R)) : (Polynomial R) :=
  ∑ j ∈ Finset.range d,
    C ((-1 : R) ^ j) * (Polynomial.X ^ (j + 1) * hasseDeriv (j + 1) q)

/-- Through degree `d`, the correction sum reproduces every nonconstant coefficient. -/
theorem coeff_backwardHasseSum {d n : ℕ} (q : (Polynomial R)) (hn : n ≠ 0) (hnd : n ≤ d) :
    (backwardHasseSum d q).coeff n = q.coeff n := by
  rw [backwardHasseSum, finsetSum_coeff]
  rw [← Finset.sum_subset (Finset.range_mono hnd)]
  · have hterm : ∀ j ∈ Finset.range n,
        (C ((-1 : R) ^ j) * (Polynomial.X ^ (j + 1) * hasseDeriv (j + 1) q)).coeff n =
          ((-1 : R) ^ j * (n.choose (j + 1) : R)) * q.coeff n := by
      intro j hj
      rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left]
      · rw [hasseDeriv_coeff]
        have hsub : n - (j + 1) + (j + 1) = n := by
          have := Finset.mem_range.mp hj
          omega
        rw [hsub]
        simp [mul_assoc]
      · have := Finset.mem_range.mp hj
        omega
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
      alternating_sum_choose_succ hn, one_mul]
  · intro j hjd hjn
    rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_right]
    · simp
    · have hjd' := Finset.mem_range.mp hjd
      have hjn' : ¬j < n := by simpa using hjn
      omega

/-- Coefficients of the correction sum above the degree of `q` vanish. -/
theorem coeff_backwardHasseSum_eq_zero_of_natDegree_lt {d n : ℕ} (q : (Polynomial R))
    (hn : q.natDegree < n) : (backwardHasseSum d q).coeff n = 0 := by
  rw [backwardHasseSum, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h
  · rw [hasseDeriv_coeff]
    have heq : n - (j + 1) + (j + 1) = n := Nat.sub_add_cancel h
    rw [heq, coeff_eq_zero_of_natDegree_lt hn]
    simp
  · simp

/-- The backward correction sum does not increase natural degree. -/
theorem natDegree_backwardHasseSum_le (d : ℕ) (q : (Polynomial R)) :
    (backwardHasseSum d q).natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact coeff_backwardHasseSum_eq_zero_of_natDegree_lt q hn

/-- Numerator remaining after the constant and first `d` moving-Hasse terms are removed. -/
def backwardHasseResidual (d : ℕ) (q : (Polynomial R)) : (Polynomial R) :=
  q - C (q.coeff 0) - backwardHasseSum d q

/-- The generic backward residual does not increase natural degree. -/
theorem natDegree_backwardHasseResidual_le (d : ℕ) (q : (Polynomial R)) :
    (backwardHasseResidual d q).natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have hn0 : n ≠ 0 := by omega
  rw [backwardHasseResidual, coeff_sub, coeff_sub, coeff_C, ite_eq_right hn0,
    coeff_eq_zero_of_natDegree_lt hn,
    coeff_backwardHasseSum_eq_zero_of_natDegree_lt q hn]
  simp

/-- The generic backward numerator is divisible by `Polynomial.X ^ (d + 1)`. -/
theorem X_pow_succ_dvd_backwardHasseResidual (d : ℕ) (q : (Polynomial R)) :
    Polynomial.X ^ (d + 1) ∣ backwardHasseResidual d q := by
  rw [X_pow_dvd_iff]
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    simp [backwardHasseResidual, backwardHasseSum]
  · rw [backwardHasseResidual, coeff_sub, coeff_sub, coeff_C, ite_eq_right hn0, sub_zero,
      coeff_backwardHasseSum q hn0 (by omega), sub_self]

/-- Once `d` reaches the degree of `q`, the finite backward expansion is exact. -/
theorem backwardHasseResidual_eq_zero_of_natDegree_le (d : ℕ) (q : (Polynomial R))
    (hdeg : q.natDegree ≤ d) : backwardHasseResidual d q = 0 := by
  ext n
  by_cases hn : n ≤ d
  · by_cases hn0 : n = 0
    · subst n
      simp [backwardHasseResidual, backwardHasseSum]
    · rw [backwardHasseResidual, coeff_sub, coeff_sub, coeff_C, ite_eq_right hn0, sub_zero,
        coeff_backwardHasseSum q hn0 hn, sub_self, coeff_zero]
  · have hqn : q.natDegree < n := hdeg.trans_lt (Nat.lt_of_not_ge hn)
    have hn0 : n ≠ 0 := by omega
    rw [backwardHasseResidual, coeff_sub, coeff_sub, coeff_C, ite_eq_right hn0,
      coeff_eq_zero_of_natDegree_lt hqn,
      coeff_backwardHasseSum_eq_zero_of_natDegree_lt q hqn, coeff_zero]
    simp

/-- Backward residual after removing its guaranteed factor of `Polynomial.X`. -/
def normalizedBackwardHasseResidual (d : ℕ) (q : (Polynomial R)) : (Polynomial R) :=
  (backwardHasseResidual d q).divX

/-- Removing one `Polynomial.X` leaves a residual divisible by `Polynomial.X ^ d`. -/
theorem X_pow_dvd_normalizedBackwardHasseResidual (d : ℕ) (q : (Polynomial R)) :
    Polynomial.X ^ d ∣ normalizedBackwardHasseResidual d q := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [normalizedBackwardHasseResidual, coeff_divX]
  exact X_pow_dvd_iff.mp (X_pow_succ_dvd_backwardHasseResidual d q) (n + 1) (by omega)

/-- Multiplication by `Polynomial.X` reconstructs the generic backward numerator. -/
theorem X_mul_normalizedBackwardHasseResidual (d : ℕ) (q : (Polynomial R)) :
    Polynomial.X * normalizedBackwardHasseResidual d q = backwardHasseResidual d q := by
  have hzero := X_pow_dvd_iff.mp (X_pow_succ_dvd_backwardHasseResidual d q) 0 (by omega)
  simpa only [normalizedBackwardHasseResidual, hzero, C_0, add_zero] using
    X_mul_divX_add (backwardHasseResidual d q)

/-! ### Moving-point backward reconstruction -/

/-- Paper-facing correction sum. Derivatives are evaluated at moving point `a + Polynomial.X`. -/
def movingHasseSum (a : R) (p : (Polynomial R)) (d : ℕ) : (Polynomial R) :=
  ∑ j ∈ Finset.range d,
    C ((-1 : R) ^ j) * (Polynomial.X ^ (j + 1) * taylor a (hasseDeriv (j + 1) p))

/-- The moving-Hasse correction sum is natural under coefficient-ring homomorphisms. -/
theorem map_movingHasseSum {S : Type*} [CommRing S] (f : R →+* S)
    (a : R) (p : (Polynomial R)) (d : ℕ) :
    (movingHasseSum a p d).map f = movingHasseSum (f a) (p.map f) d := by
  rw [movingHasseSum, movingHasseSum, Polynomial.map_sum f]
  apply Finset.sum_congr rfl
  intro j _
  simp [map_taylor]

/-- Successive changes of origin add their centers in the moving-Hasse correction sum. -/
theorem movingHasseSum_taylor (a b : R) (p : (Polynomial R)) (d : ℕ) :
    movingHasseSum b (taylor a p) d = movingHasseSum (b + a) p d := by
  rw [movingHasseSum, movingHasseSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hasseDeriv_taylor, taylor_taylor]

/-- Scaling the input variable scales every moving Hasse order by the corresponding power. -/
theorem movingHasseSum_comp_C_mul_X (a c : R) (p : (Polynomial R)) (d : ℕ) :
    movingHasseSum a (p.comp (C c * Polynomial.X)) d =
      (movingHasseSum (c * a) p d).comp (C c * Polynomial.X) := by
  rw [movingHasseSum, movingHasseSum, sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comp, mul_comp, C_comp, pow_comp, X_comp, hasseDeriv_comp_C_mul_X,
    taylor_mul, taylor_C, taylor_comp_C_mul_X, mul_pow, C_pow]
  simp only [map_pow]
  ring

/-- An affine change of variable sends observation center `b` to `c * b + a`. -/
theorem movingHasseSum_taylor_comp_C_mul_X (a b c : R) (p : (Polynomial R)) (d : ℕ) :
    movingHasseSum b ((taylor a p).comp (C c * Polynomial.X)) d =
      (movingHasseSum (c * b + a) p d).comp (C c * Polynomial.X) := by
  rw [movingHasseSum_comp_C_mul_X, movingHasseSum_taylor]

/-- Adding one truncation order appends exactly the next alternating moving-Hasse term. -/
theorem movingHasseSum_succ (a : R) (p : (Polynomial R)) (d : ℕ) :
    movingHasseSum a p (d + 1) = movingHasseSum a p d +
      C ((-1 : R) ^ d) * (Polynomial.X ^ (d + 1) * taylor a (hasseDeriv (d + 1) p)) := by
  rw [movingHasseSum, movingHasseSum, Finset.sum_range_succ]

/-- The moving-Hasse correction sum is additive in the input polynomial. -/
theorem movingHasseSum_add (a : R) (p q : (Polynomial R)) (d : ℕ) :
    movingHasseSum a (p + q) d = movingHasseSum a p d + movingHasseSum a q d := by
  simp only [movingHasseSum, LinearMap.map_add, mul_add, Finset.sum_add_distrib]

/-- The moving-Hasse correction sum respects coefficient scalar multiplication. -/
theorem movingHasseSum_smul (c a : R) (p : (Polynomial R)) (d : ℕ) :
    movingHasseSum a (c • p) d = c • movingHasseSum a p d := by
  simp only [movingHasseSum, smul_eq_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show C c * p = c • p by rw [smul_eq_C_mul]]
  rw [LinearMap.map_smul, LinearMap.map_smul]
  simp only [smul_eq_C_mul]
  ring

@[simp]
theorem movingHasseSum_zero (a : R) (d : ℕ) : movingHasseSum a 0 d = 0 := by
  simp [movingHasseSum]

/-- Moving derivatives of `p` are ordinary Hasse derivatives of its Taylor shift. -/
theorem movingHasseSum_eq_backwardHasseSum (a : R) (p : (Polynomial R)) (d : ℕ) :
    movingHasseSum a p d = backwardHasseSum d (taylor a p) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [hasseDeriv_taylor]

/-- The correction sum reproduces each nonconstant Taylor coefficient through order `d`. -/
theorem coeff_movingHasseSum {a : R} {p : (Polynomial R)} {d n : ℕ} (hn : n ≠ 0) (hnd : n ≤ d) :
    (movingHasseSum a p d).coeff n = (hasseDeriv n p).eval a := by
  rw [movingHasseSum_eq_backwardHasseSum,
    coeff_backwardHasseSum (taylor a p) hn hnd, taylor_coeff]

/-- At order one, the moving-Hasse sum is the shifted ordinary derivative times `Polynomial.X`. -/
theorem movingHasseSum_one (a : R) (p : (Polynomial R)) :
    movingHasseSum a p 1 = Polynomial.X * taylor a p.derivative := by
  simp [movingHasseSum]

/-- Numerator left by the finite paper-facing moving-Hasse correction sum. -/
def backwardTaylorResidual (a : R) (p : (Polynomial R)) (d : ℕ) : (Polynomial R) :=
  taylor a p - C (p.eval a) - movingHasseSum a p d

/-- The moving-point backward numerator is natural under coefficient-ring homomorphisms. -/
theorem map_backwardTaylorResidual {S : Type*} [CommRing S] (f : R →+* S)
    (a : R) (p : (Polynomial R)) (d : ℕ) :
    (backwardTaylorResidual a p d).map f =
      backwardTaylorResidual (f a) (p.map f) d := by
  simp [backwardTaylorResidual, map_taylor, eval_map, map_movingHasseSum]

/-- Successive changes of origin add their centers in the moving-point backward numerator. -/
theorem backwardTaylorResidual_taylor (a b : R) (p : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual b (taylor a p) d =
      backwardTaylorResidual (b + a) p d := by
  rw [backwardTaylorResidual, backwardTaylorResidual, taylor_taylor, taylor_eval,
    movingHasseSum_taylor]

/-- The backward numerator commutes with scaling the input variable. -/
theorem backwardTaylorResidual_comp_C_mul_X (a c : R) (p : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual a (p.comp (C c * Polynomial.X)) d =
      (backwardTaylorResidual (c * a) p d).comp (C c * Polynomial.X) := by
  rw [backwardTaylorResidual, backwardTaylorResidual, sub_comp, sub_comp,
    C_comp, taylor_comp_C_mul_X, movingHasseSum_comp_C_mul_X]
  congr 2
  rw [eval_comp]
  simp

/-- The backward numerator commutes with an affine change of variable. -/
theorem backwardTaylorResidual_taylor_comp_C_mul_X (a b c : R) (p : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual b ((taylor a p).comp (C c * Polynomial.X)) d =
      (backwardTaylorResidual (c * b + a) p d).comp (C c * Polynomial.X) := by
  rw [backwardTaylorResidual_comp_C_mul_X, backwardTaylorResidual_taylor]

/-- Increasing the truncation order subtracts the next moving-Hasse term from the residual. -/
theorem backwardTaylorResidual_succ (a : R) (p : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual a p (d + 1) = backwardTaylorResidual a p d -
      C ((-1 : R) ^ d) * (Polynomial.X ^ (d + 1) * taylor a (hasseDeriv (d + 1) p)) := by
  rw [backwardTaylorResidual, backwardTaylorResidual, movingHasseSum_succ]
  ring

/-- The moving-point backward numerator is additive in the input polynomial. -/
theorem backwardTaylorResidual_add (a : R) (p q : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual a (p + q) d =
      backwardTaylorResidual a p d + backwardTaylorResidual a q d := by
  rw [backwardTaylorResidual, backwardTaylorResidual, backwardTaylorResidual,
    LinearMap.map_add, eval_add, map_add, movingHasseSum_add]
  ring

/-- The moving-point backward numerator respects coefficient scalar multiplication. -/
theorem backwardTaylorResidual_smul (c a : R) (p : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual a (c • p) d = c • backwardTaylorResidual a p d := by
  rw [backwardTaylorResidual, backwardTaylorResidual]
  simp only [LinearMap.map_smul, eval_smul, movingHasseSum_smul]
  simp only [smul_eq_C_mul, smul_eq_mul, map_mul]
  ring

@[simp]
theorem backwardTaylorResidual_zero (a : R) (d : ℕ) : backwardTaylorResidual a 0 d = 0 := by
  simp [backwardTaylorResidual]

/-- The moving-point backward numerator as an `R`-linear map in the input polynomial. -/
def backwardTaylorResidualLinearMap (a : R) (d : ℕ) : (Polynomial R) →ₗ[R] (Polynomial R) where
  toFun p := backwardTaylorResidual a p d
  map_add' p q := backwardTaylorResidual_add a p q d
  map_smul' c p := backwardTaylorResidual_smul c a p d

@[simp]
theorem backwardTaylorResidualLinearMap_apply (a : R) (d : ℕ) (p : (Polynomial R)) :
    backwardTaylorResidualLinearMap a d p = backwardTaylorResidual a p d := rfl

/-- The order-one residual recovers the earlier derivative-contact identity exactly. -/
theorem backwardTaylorResidual_one (a : R) (p : (Polynomial R)) :
    backwardTaylorResidual a p 1 =
      taylor a p - C (p.eval a) - Polynomial.X * taylor a p.derivative := by
  rw [backwardTaylorResidual, movingHasseSum_one]

/-- The paper-facing residual is the generic residual applied to the shifted polynomial. -/
theorem backwardTaylorResidual_eq (a : R) (p : (Polynomial R)) (d : ℕ) :
    backwardTaylorResidual a p d = backwardHasseResidual d (taylor a p) := by
  rw [backwardTaylorResidual, backwardHasseResidual, movingHasseSum_eq_backwardHasseSum,
    taylor_coeff_zero]

/-- The paper-facing backward numerator does not increase the degree of `p`. -/
theorem natDegree_backwardTaylorResidual_le (a : R) (p : (Polynomial R)) (d : ℕ) :
    (backwardTaylorResidual a p d).natDegree ≤ p.natDegree := by
  rw [backwardTaylorResidual_eq, ← natDegree_taylor p a]
  exact natDegree_backwardHasseResidual_le d (taylor a p)

/-- The paper-facing numerator has a zero of order at least `d + 1`. -/
theorem X_pow_succ_dvd_backwardTaylorResidual (a : R) (p : (Polynomial R)) (d : ℕ) :
    Polynomial.X ^ (d + 1) ∣ backwardTaylorResidual a p d := by
  rw [backwardTaylorResidual_eq]
  exact X_pow_succ_dvd_backwardHasseResidual d (taylor a p)

/-- Paper-facing congruence from Equation (13), written directly as divisibility by
`Polynomial.X ^ (d + 1)`. -/
theorem X_pow_succ_dvd_taylor_sub_C_sub_movingHasseSum (a : R) (p : (Polynomial R)) (d : ℕ) :
    Polynomial.X ^ (d + 1) ∣ taylor a p - C (p.eval a) - movingHasseSum a p d := by
  exact X_pow_succ_dvd_backwardTaylorResidual a p d

/-- Equation (13) with a caller-supplied center value `y`. -/
theorem X_pow_succ_dvd_taylor_sub_C_sub_movingHasseSum_of_eval_eq
    {a y : R} {p : (Polynomial R)} (d : ℕ) (h : p.eval a = y) :
    Polynomial.X ^ (d + 1) ∣ taylor a p - C y - movingHasseSum a p d := by
  simpa only [h] using X_pow_succ_dvd_taylor_sub_C_sub_movingHasseSum a p d

end CommRing
end
end Polynomial
