import ProximityPrize.SubmissionLower.SymbolicEulerRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Characteristic-Free Block-Lower-Triangular Pascal Rank Lower Bound (`PascalRankLB.lean`)

Proves, over EVERY field `K` of EVERY characteristic (zero characteristic hypothesis on `B`!),
with zero hex receipts, zero `native_decide`, zero `set_option`, and zero `sorry`:

1. **Vandermonde LU Determinant (`pascalMatrix_det`):**
   For every commutative ring `R` and all `v0 r : ℕ`, the `r × r` Pascal submatrix
   `M i j = ((v0 + j).choose i : R)` satisfies `M.det = 1`.
2. **Exact `backShift` Tail-Triangular Structure (`backShift_tail_le`, `backShift_diag_coeff`):**
   Grouping each `(s, k)` Euler block by the high-order tail `tail = (e_2, ..., e_D)` makes the
   origin contact operator block-lower-triangular with exact diagonal blocks equal to
   `pascalMatrix K v0 r` (determinant `1`).
3. **Global Rank Lower Bound (`localContact_finrank_ge_pascalLB`):**
   For ALL `D' m B J : ℕ` and ALL `(x, r) : K × K`,
   `pascalLB D' m B J ≤ Module.finrank K (LinearMap.range ((localContact (D' + 1) m x r).domRestrict (BoxSpace (D' + 1) B J K))) ≤ B0 (D' + 1) m B J`.
4. **Exact Equality at Order `D = 1` (`localContact_finrank_eq_B0_one`):**
   At `D = 1` (`D' = 0`), the high-order tail is empty, so `pascalLB 0 m B J = B0 1 m B J`
   and `rank(E_{(x,r)}(Box(1, B, J), m)) = B0 1 m B J` holds with 100% exact equality over
   every field `K` of every characteristic.
-/

namespace ProximityPrize.SubmissionLower.PascalRankLB

open Polynomial MvPolynomial Matrix
open ProximityPrize.SubmissionLower.SymbolicEulerRank
open scoped BigOperators

/-! ### 1. Characteristic-Free Vandermonde LU Determinant for Contiguous Pascal Matrices -/

/-- The `r × r` contiguous Pascal matrix `M i j = ((v0 + j).choose i : R)`. -/
def pascalMatrix (R : Type*) [CommRing R] (v0 r : ℕ) : Matrix (Fin r) (Fin r) R :=
  fun i j => (((v0 + j.val).choose i.val : ℕ) : R)

private def pascalL (R : Type*) [CommRing R] (v0 r : ℕ) : Matrix (Fin r) (Fin r) R :=
  fun i k => if k.val ≤ i.val then ((v0.choose (i.val - k.val) : ℕ) : R) else 0

private def pascalU (R : Type*) [CommRing R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  fun k j => ((j.val.choose k.val : ℕ) : R)

private theorem pascalL_mul_pascalU (R : Type*) [CommRing R] (v0 r : ℕ) :
    pascalL R v0 r * pascalU R r = pascalMatrix R v0 r := by
  ext i j
  rw [Matrix.mul_apply]
  unfold pascalL pascalU pascalMatrix
  have hcast :
      (∑ k : Fin r, (if k.val ≤ i.val then ((v0.choose (i.val - k.val) : ℕ) : R) else 0) *
        ((j.val.choose k.val : ℕ) : R)) =
      ((∑ k ∈ Finset.range (i.val + 1), v0.choose (i.val - k) * j.val.choose k : ℕ) : R) := by
    rw [Nat.cast_sum]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (if k ≤ i.val then ((v0.choose (i.val - k) : ℕ) : R) else 0) *
        ((j.val.choose k : ℕ) : R)) r]
    have hsub : Finset.range (i.val + 1) ⊆ Finset.range r :=
      Finset.range_mono (Nat.succ_le_of_lt i.isLt)
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro k hk
      have hle : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ite_eq_left hle, Nat.cast_mul]
    · intro k _ hk
      have hgt : ¬ k ≤ i.val := by
        rw [Finset.mem_range] at hk; omega
      rw [ite_eq_right hgt, zero_mul]
  rw [hcast]
  congr 1
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun k => v0.choose k * j.val.choose (i.val - k)) (i.val + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : i.val + 1 - 1 - k = i.val - k := by omega
  have h2 : i.val - (i.val - k) = k := Nat.sub_sub_self hle
  rw [h1, h2]

/-- Over EVERY commutative ring `R` (zero characteristic hypothesis),
`det(choose(v0 + j, i))_{0 ≤ i, j < r} = 1`. -/
theorem pascalMatrix_det (R : Type*) [CommRing R] (v0 r : ℕ) :
    (pascalMatrix R v0 r).det = 1 := by
  rw [← pascalL_mul_pascalU, Matrix.det_mul]
  have hL : (pascalL R v0 r).BlockTriangular OrderDual.toDual := by
    intro i k hlt
    have hnot : ¬ k.val ≤ i.val := by
      change i.val < k.val at hlt; omega
    simp [pascalL, hnot]
  have hU : (pascalU R r).BlockTriangular id := by
    intro k j hlt
    have hgt : j.val < k.val := hlt
    simp [pascalU, Nat.choose_eq_zero_of_lt hgt]
  rw [Matrix.det_of_isLowerTriangular _ hL, Matrix.det_of_isUpperTriangular hU]
  have hLd : ∀ i : Fin r, pascalL R v0 r i i = 1 := by
    intro i; simp [pascalL]
  have hUd : ∀ i : Fin r, pascalU R r i i = 1 := by
    intro i; simp [pascalU]
  simp [hLd, hUd]

theorem pascalMatrix_mulVec_injective (K : Type*) [Field K] (v0 r : ℕ) :
    Function.Injective (pascalMatrix K v0 r).mulVec := by
  have hu : IsUnit (pascalMatrix K v0 r) := by
    rw [Matrix.isUnit_iff_isUnit_det, pascalMatrix_det]
    exact isUnit_one
  intro x y hxy
  have h1 := congrArg (fun v => (pascalMatrix K v0 r)⁻¹.mulVec v) hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by
    rw [pascalMatrix_det]; exact isUnit_one), Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact h1

/-! ### 2. `rawShift` Automorphism on `BoxSpace` -/

noncomputable section

private theorem rawShift_comp_neg (D : ℕ) {K : Type*} [Field K] (x r : K) (P : JetPoly D K) :
    rawShift D (-x) (-r) (rawShift D x r P) = P := by
  have hhom : (rawShift D (-x) (-r)).comp (rawShift D x r) = AlgHom.id K (JetPoly D K) := by
    apply MvPolynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change rawShift D (-x) (-r) (rawShift D x r (MvPolynomial.C Polynomial.X)) =
        MvPolynomial.C Polynomial.X
      simp [rawShift]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [rawShift]
      · intro j
        simp [rawShift]
  exact AlgHom.congr_fun hhom P

theorem localContact_range_eq_originContact (D m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    LinearMap.range ((localContact D m x r).domRestrict (BoxSpace D B J K)) =
      LinearMap.range ((originContact D m K).domRestrict (BoxSpace D B J K)) := by
  ext Q
  simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨rawShift D x r P, rawShift_mem_box x r hP, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨rawShift D (-x) (-r) P, rawShift_mem_box (-x) (-r) hP, ?_⟩
    change originContact D m K (rawShift D x r (rawShift D (-x) (-r) P)) = originContact D m K P
    have hinv : rawShift D x r (rawShift D (-x) (-r) P) = P := by
      simpa using rawShift_comp_neg D (-x) (-r) P
    rw [hinv]

/-! ### 3. High-Order Tail Decomposition & Exact `backShiftMap` Diagonal Entries -/

/-- The high-order tail `(e_2, ..., e_{D'+1})` of an exponent `e : Fin (D' + 2) →₀ ℕ`. -/
def expTail {D' : ℕ} (e : Fin (D' + 2) →₀ ℕ) : Fin D' → ℕ :=
  fun j => e j.succ.succ

/-- Sum of high-order tail coordinates `∑_{j=0}^{D'-1} tail j`. -/
def tailWeight {D' : ℕ} (tail : Fin D' → ℕ) : ℕ :=
  ∑ j : Fin D', tail j

/-- Weighted jet-index sum of high-order tail coordinates `∑_{j=0}^{D'-1} (j + 2) * tail j`. -/
def tailIdx {D' : ℕ} (tail : Fin D' → ℕ) : ℕ :=
  ∑ j : Fin D', (j.val + 2) * tail j

/-- Build an exponent `Fin (D' + 2) →₀ ℕ` from `(e0, e1, tail)`. -/
def mkExpTail {D' : ℕ} (e0 e1 : ℕ) (tail : Fin D' → ℕ) : Fin (D' + 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons e0 (Fin.cons e1 tail))

theorem mkExpTail_zero {D' : ℕ} (e0 e1 : ℕ) (tail : Fin D' → ℕ) :
    mkExpTail e0 e1 tail 0 = e0 := by
  simp [mkExpTail]

theorem mkExpTail_one {D' : ℕ} (e0 e1 : ℕ) (tail : Fin D' → ℕ) :
    mkExpTail e0 e1 tail 1 = e1 := by
  change (Fin.cons e0 (Fin.cons e1 tail) : Fin (D' + 2) → ℕ) (0 : Fin (D' + 1)).succ = e1
  simp

theorem expTail_mkExpTail {D' : ℕ} (e0 e1 : ℕ) (tail : Fin D' → ℕ) :
    expTail (mkExpTail e0 e1 tail) = tail := by
  funext j
  simp [expTail, mkExpTail]

theorem mkExpTail_eta {D' : ℕ} (e : Fin (D' + 2) →₀ ℕ) :
    mkExpTail (e 0) (e 1) (expTail e) = e := by
  ext i
  refine Fin.cases ?_ ?_ i
  · exact mkExpTail_zero ..
  · intro i1
    refine Fin.cases ?_ ?_ i1
    · exact mkExpTail_one ..
    · intro j
      exact congrFun (expTail_mkExpTail (e 0) (e 1) (expTail e)) j

theorem grade_eq_add_tailWeight {D' : ℕ} (e : Fin (D' + 2) →₀ ℕ) :
    grade e = e 0 + e 1 + tailWeight (expTail e) := by
  unfold grade tailWeight expTail
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

theorem jetIdx_eq_add_tailIdx {D' : ℕ} (e : Fin (D' + 2) →₀ ℕ) :
    jetIdx e = e 1 + tailIdx (expTail e) := by
  unfold jetIdx tailIdx expTail
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : (0 : Fin (D' + 1)).succ = (1 : Fin (D' + 2)) := rfl
  simp [h1]

private def expTailFinsupp {D' : ℕ} (tail : Fin D' → ℕ) : Fin (D' + 2) →₀ ℕ :=
  mkExpTail 0 0 tail

private theorem backShiftMap_monomial_factor {D' : ℕ} {K : Type*} [Field K]
    (e : Fin (D' + 2) →₀ ℕ) (u : ℕ) :
    backShiftMap (D' + 1) K (jetMon K e u) =
      MvPolynomial.C (Polynomial.monomial u (1 : K)) *
        (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ (e 0) *
        MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 := by
  have hmon : jetMon K e u =
      MvPolynomial.C (Polynomial.monomial u (1 : K)) *
        (MvPolynomial.X 0) ^ (e 0) *
        MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 := by
    have hexp : Finsupp.single (0 : Fin (D' + 2)) (e 0) + mkExpTail 0 (e 1) (expTail e) = e := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [mkExpTail_zero]
      · intro i1
        refine Fin.cases ?_ ?_ i1
        · change (Finsupp.single (0 : Fin (D' + 2)) (e 0)) (0 : Fin (D' + 1)).succ +
            mkExpTail 0 (e 1) (expTail e) 1 = e 1
          rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero 0), zero_add, mkExpTail_one]
        · intro j
          change (Finsupp.single (0 : Fin (D' + 2)) (e 0)) j.succ.succ +
            mkExpTail 0 (e 1) (expTail e) j.succ.succ = e j.succ.succ
          rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), zero_add]
          exact congrFun (expTail_mkExpTail 0 (e 1) (expTail e)) j
    rw [jetMon, MvPolynomial.X_pow_eq_monomial, mul_assoc, MvPolynomial.monomial_mul_monomial,
      one_mul, hexp, MvPolynomial.C_mul_monomial, mul_one]
  have hfix : backShiftMap (D' + 1) K (MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1) =
      MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 := by
    rw [MvPolynomial.monomial_eq, map_mul, map_one, one_mul, map_finsuppProd]
    rw [map_one, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
    conv_lhs => rw [Fin.prod_univ_succ]
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [mkExpTail_zero, pow_zero, map_one, one_mul, one_mul]
    apply Finset.prod_congr rfl; intro i _
    rw [map_pow]
    simp [backShiftMap]
  have hC : backShiftMap (D' + 1) K (MvPolynomial.C (Polynomial.monomial u (1 : K))) =
      MvPolynomial.C (Polynomial.monomial u (1 : K)) := by
    simp [backShiftMap]
  rw [hmon, map_mul, map_mul, map_pow, hC, hfix]

private theorem tail_le_of_mul_monomial {D' : ℕ} {K : Type*} [Field K]
    (P : JetPoly (D' + 1) K) (d e' : Fin (D' + 2) →₀ ℕ)
    (h : (P * MvPolynomial.monomial d 1).coeff e' ≠ 0) :
    ∀ i : Fin (D' + 2), d i ≤ e' i := by
  rw [mul_comm, MvPolynomial.coeff_monomial_mul'] at h
  by_contra hnot
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hnotle : ¬ d ≤ e' := fun hle => not_lt_of_ge (hle i) hi
  rw [ite_eq_right hnotle] at h
  exact h rfl

/-- Fact A (Lower-Triangularity in High-Order Tail & Euler Block Preservation):
every monomial `(e', u')` in the support of `backShiftMap (D'+1) K (jetMon K e u)`
preserves `grade` and Euler grade `u - jetIdx`, and satisfies `e_{j+2} ≤ e'_{j+2}` for all `j`. -/
theorem backShift_tail_le {D' : ℕ} {K : Type*} [Field K]
    (e : Fin (D' + 2) →₀ ℕ) (u : ℕ) (e' : Fin (D' + 2) →₀ ℕ) (u' : ℕ)
    (hne : jetCoeff (backShiftMap (D' + 1) K (jetMon K e u)) e' u' ≠ 0) :
    grade e' = grade e ∧
    (u' : ℤ) - (jetIdx e' : ℤ) = (u : ℤ) - (jetIdx e : ℤ) ∧
    ∀ j : Fin D', e j.succ.succ ≤ e' j.succ.succ := by
  have hcoeff_ne : (backShiftMap (D' + 1) K (jetMon K e u)).coeff e' ≠ 0 := by
    intro h0; exact hne (by unfold jetCoeff; rw [h0, Polynomial.coeff_zero])
  have hle_all : ∀ i : Fin (D' + 2), mkExpTail 0 (e 1) (expTail e) i ≤ e' i := by
    rw [backShiftMap_monomial_factor] at hcoeff_ne
    exact tail_le_of_mul_monomial _ _ _ hcoeff_ne
  have htail : ∀ j : Fin D', e j.succ.succ ≤ e' j.succ.succ := by
    intro j
    have h1 := hle_all j.succ.succ
    have h2 : mkExpTail 0 (e 1) (expTail e) j.succ.succ = e j.succ.succ :=
      congrFun (expTail_mkExpTail 0 (e 1) (expTail e)) j
    rwa [h2] at h1
  -- Recover grade and Euler grade via induction on `e 0`.
  have hmain : ∀ (n : ℕ) (e_rem : Fin (D' + 2) →₀ ℕ) (u0 : ℕ) (c : K),
      ∀ d v,
        jetCoeff
          (MvPolynomial.C (Polynomial.monomial u0 c) *
            (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ n *
            MvPolynomial.monomial e_rem 1) d v ≠ 0 →
        grade d = n + grade e_rem ∧
        (v : ℤ) - (jetIdx d : ℤ) = (u0 : ℤ) - (jetIdx e_rem : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro e_rem u0 c d v h
      simp only [pow_zero, mul_one, MvPolynomial.C_mul_monomial] at h
      unfold jetCoeff at h
      rw [MvPolynomial.coeff_monomial] at h
      split_ifs at h with hd
      · subst hd
        rw [Polynomial.coeff_monomial] at h
        have hv : v = u0 := by
          by_contra hne'
          rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne')] at h
          exact h rfl
        subst hv; simp
      · rw [Polynomial.coeff_zero] at h; exact (h rfl).elim
    | succ n ih =>
      intro e_rem u0 c d v h
      have hX0 : backShiftMap (D' + 1) K (MvPolynomial.X 0) =
          MvPolynomial.X 0 +
            ∑ j : Fin (D' + 1),
              MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ := by
        simp [backShiftMap]
      have hsplit :
          MvPolynomial.C (Polynomial.monomial u0 c) *
            (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ (n + 1) *
            MvPolynomial.monomial e_rem 1 =
          MvPolynomial.C (Polynomial.monomial u0 c) *
            (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ n *
            MvPolynomial.monomial (e_rem + Finsupp.single 0 1) 1 +
          ∑ j : Fin (D' + 1),
            MvPolynomial.C (Polynomial.monomial (u0 + (j.val + 1)) (c * (-1 : K) ^ j.val)) *
              (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ n *
              MvPolynomial.monomial (e_rem + Finsupp.single j.succ 1) 1 := by
        set P0 := (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ n
        set C0 := MvPolynomial.C (Polynomial.monomial u0 c)
        set M0 := MvPolynomial.monomial e_rem (1 : Polynomial K)
        have hstep1 : C0 * (P0 * (MvPolynomial.X 0 +
            ∑ j : Fin (D' + 1), MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ)) * M0 =
            C0 * (P0 * MvPolynomial.X 0) * M0 +
            ∑ j : Fin (D' + 1), C0 * (P0 * (MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ)) * M0 := by
          rw [mul_add, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        have hpow1 : (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ (n + 1) =
            P0 * (MvPolynomial.X 0 +
              ∑ j : Fin (D' + 1), MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ) := by
          rw [pow_succ]
          exact congrArg (P0 * ·) hX0
        change C0 * (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ (n + 1) * M0 = _
        rw [hpow1, hstep1]
        refine congrArg₂ (· + ·) ?_ ?_
        · change C0 * (P0 * MvPolynomial.X 0) * M0 =
            C0 * P0 * MvPolynomial.monomial (e_rem + Finsupp.single 0 1) 1
          rw [← mul_assoc C0 P0 (MvPolynomial.X 0), mul_assoc (C0 * P0), MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul,
            add_comm (Finsupp.single (0 : Fin (D' + 2)) 1) e_rem]
        · apply Finset.sum_congr rfl; intro j _
          set Cj := MvPolynomial.C (backShiftCoeff (R := K) j.val)
          set Xj : JetPoly (D' + 1) K := MvPolynomial.X j.succ
          have hC : C0 * Cj =
              MvPolynomial.C (Polynomial.monomial (u0 + (j.val + 1)) (c * (-1 : K) ^ j.val)) := by
            dsimp only [C0, Cj]
            rw [← map_mul]; congr 1
            unfold backShiftCoeff
            rw [show (-1 : Polynomial K) ^ j.val = Polynomial.C ((-1 : K) ^ j.val) by simp [map_pow],
              Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial]
          have hX : Xj * M0 =
              MvPolynomial.monomial (e_rem + Finsupp.single j.succ 1) 1 := by
            dsimp only [Xj, M0]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
              add_comm (Finsupp.single j.succ 1) e_rem]
          have hrearr : C0 * (P0 * (Cj * Xj)) * M0 = (C0 * Cj) * P0 * (Xj * M0) := by
            rw [← mul_assoc P0 Cj Xj, mul_comm P0 Cj, mul_assoc Cj P0 Xj,
              ← mul_assoc C0 Cj (P0 * Xj), ← mul_assoc (C0 * Cj) P0 Xj, mul_assoc ((C0 * Cj) * P0) Xj M0]
          change C0 * (P0 * (Cj * Xj)) * M0 = _
          rw [hrearr, hC, hX]
      rw [hsplit, jetCoeff_add] at h
      by_cases h0 : jetCoeff
          (MvPolynomial.C (Polynomial.monomial u0 c) *
            (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ n *
            MvPolynomial.monomial (e_rem + Finsupp.single 0 1) 1) d v ≠ 0
      · obtain ⟨hg, heu⟩ := ih (e_rem + Finsupp.single 0 1) u0 c d v h0
        rw [grade_add, grade_single] at hg
        rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at heu
        exact ⟨by omega, heu⟩
      · push Not at h0
        rw [h0, zero_add] at h
        have hex : ∃ j : Fin (D' + 1),
            jetCoeff
              (MvPolynomial.C (Polynomial.monomial (u0 + (j.val + 1)) (c * (-1 : K) ^ j.val)) *
                (backShiftMap (D' + 1) K (MvPolynomial.X 0)) ^ n *
                MvPolynomial.monomial (e_rem + Finsupp.single j.succ 1) 1) d v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply h
          unfold jetCoeff
          rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
          exact Finset.sum_eq_zero fun j _ => hall j
        obtain ⟨j, hj⟩ := hex
        obtain ⟨hg, heu⟩ := ih (e_rem + Finsupp.single j.succ 1) (u0 + (j.val + 1))
          (c * (-1 : K) ^ j.val) d v hj
        rw [grade_add, grade_single] at hg
        rw [jetIdx_add, jetIdx_single, Fin.val_succ, mul_one] at heu
        refine ⟨by omega, ?_⟩
        push_cast at heu
        linarith
  rw [backShiftMap_monomial_factor] at hne
  obtain ⟨hg, heu⟩ := hmain (e 0) (mkExpTail 0 (e 1) (expTail e)) u 1 e' u' hne
  have hg_eq : e 0 + grade (mkExpTail 0 (e 1) (expTail e)) = grade e := by
    rw [grade_eq_add_tailWeight e, grade_eq_add_tailWeight, mkExpTail_zero, mkExpTail_one,
      expTail_mkExpTail]
    omega
  have hj_eq : jetIdx (mkExpTail 0 (e 1) (expTail e)) = jetIdx e := by
    rw [jetIdx_eq_add_tailIdx e, jetIdx_eq_add_tailIdx, mkExpTail_one, expTail_mkExpTail]
  rw [hg_eq] at hg
  rw [hj_eq] at heu
  exact ⟨hg, heu, htail⟩

/-- Fact B (Exact Diagonal Pascal Entry): when `expTail e' = expTail e`, `grade e' = grade e`,
and `(u' : ℤ) - jetIdx e' = u - jetIdx e`, the coefficient of `T^{u'} Y^{e'}` in
`backShiftMap (D'+1) K (jetMon K e u)` is EXACTLY `((e 0).choose (e' 0) : K)`. -/
theorem backShift_diag_coeff {D' : ℕ} {K : Type*} [Field K]
    (e e' : Fin (D' + 2) →₀ ℕ) (u u' : ℕ)
    (htail : expTail e' = expTail e)
    (hgrade : grade e' = grade e)
    (heuler : (u' : ℤ) - (jetIdx e' : ℤ) = (u : ℤ) - (jetIdx e : ℤ)) :
    jetCoeff (backShiftMap (D' + 1) K (jetMon K e u)) e' u' = ((e 0).choose (e' 0) : K) := by
  let A : JetPoly (D' + 1) K := MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1
  let B : JetPoly (D' + 1) K :=
    ∑ j : Fin D', MvPolynomial.C (backShiftCoeff (R := K) (j.val + 1)) * MvPolynomial.X j.succ.succ
  have hX0 : backShiftMap (D' + 1) K (MvPolynomial.X 0) = A + B := by
    have h1 : backShiftMap (D' + 1) K (MvPolynomial.X 0) =
        MvPolynomial.X 0 + ∑ j : Fin (D' + 1),
          MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ := by
      simp [backShiftMap]
    rw [h1, Fin.sum_univ_succ]
    have h0 : backShiftCoeff (R := K) (0 : Fin (D' + 1)).val = Polynomial.X := by
      simp [backShiftCoeff]
    have hsucc : (0 : Fin (D' + 1)).succ = (1 : Fin (D' + 2)) := rfl
    rw [h0, hsucc, ← add_assoc]
    rfl
  have hpow : (A + B) ^ (e 0) =
      A ^ (e 0) + ∑ r ∈ Finset.Ico 1 (e 0 + 1),
        (A ^ (e 0 - r) * B ^ r) * ((e 0).choose r : JetPoly (D' + 1) K) := by
    rw [add_comm A B, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [add_comm _ (A ^ (e 0))]
    refine congrArg (A ^ (e 0) + ·) ?_
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl; intro r _
    have hr : 1 + r = r + 1 := by omega
    rw [hr, mul_comm (B ^ (r + 1)) (A ^ (e 0 - (r + 1)))]
  have hB_kills : ∀ (r : ℕ), 1 ≤ r → ∀ (P : JetPoly (D' + 1) K),
      (P * B ^ r * MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1).coeff e' = 0 := by
    intro r hr P
    have hr1 : B ^ r = B ^ (r - 1) * B := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    rw [hr1, show P * (B ^ (r - 1) * B) * MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 =
      ∑ j : Fin D',
        (P * B ^ (r - 1) * MvPolynomial.C (backShiftCoeff (R := K) (j.val + 1))) *
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e) + Finsupp.single j.succ.succ 1) 1 by
      simp only [B, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      have hX : MvPolynomial.X j.succ.succ *
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) (1 : Polynomial K) =
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e) + Finsupp.single j.succ.succ 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          add_comm (Finsupp.single j.succ.succ 1) (mkExpTail 0 (e 1) (expTail e))]
      have hrearr :
          P * (B ^ (r - 1) * (MvPolynomial.C (backShiftCoeff (R := K) (j.val + 1)) * MvPolynomial.X j.succ.succ)) *
              MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 =
          (P * B ^ (r - 1) * MvPolynomial.C (backShiftCoeff (R := K) (j.val + 1))) *
              (MvPolynomial.X j.succ.succ * MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1) := by
        ac_rfl
      rw [hrearr, hX]]
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero; intro j _
    by_contra hne
    have hle := tail_le_of_mul_monomial _ _ _ hne j.succ.succ
    have hj_eq : ((mkExpTail 0 (e 1) (expTail e) + Finsupp.single j.succ.succ 1 :
        Fin (D' + 2) →₀ ℕ)) j.succ.succ = e j.succ.succ + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      have h1 : mkExpTail 0 (e 1) (expTail e) j.succ.succ = e j.succ.succ :=
        congrFun (expTail_mkExpTail 0 (e 1) (expTail e)) j
      rw [h1]
    have he'_eq : e' j.succ.succ = e j.succ.succ := congrFun htail j
    omega
  rw [backShiftMap_monomial_factor, hX0, hpow, mul_add, add_mul]
  have hkill_sum :
      (MvPolynomial.C (Polynomial.monomial u (1 : K)) *
          (∑ r ∈ Finset.Ico 1 (e 0 + 1),
            A ^ (e 0 - r) * B ^ r * ((e 0).choose r : JetPoly (D' + 1) K)) *
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1).coeff e' = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero; intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrew :
        MvPolynomial.C (Polynomial.monomial u (1 : K)) *
            (A ^ (e 0 - r) * B ^ r * ((e 0).choose r : JetPoly (D' + 1) K)) *
            MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 =
          (MvPolynomial.C (Polynomial.monomial u (1 : K)) * A ^ (e 0 - r) *
            ((e 0).choose r : JetPoly (D' + 1) K)) * B ^ r *
            MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 := by ac_rfl
    rw [hrew]
    exact hB_kills r hr1 _
  have hadd_c :
      jetCoeff
        (MvPolynomial.C (Polynomial.monomial u (1 : K)) * A ^ (e 0) *
            MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 +
          MvPolynomial.C (Polynomial.monomial u (1 : K)) *
            (∑ r ∈ Finset.Ico 1 (e 0 + 1),
              A ^ (e 0 - r) * B ^ r * ((e 0).choose r : JetPoly (D' + 1) K)) *
            MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1) e' u' =
      jetCoeff
        (MvPolynomial.C (Polynomial.monomial u (1 : K)) * A ^ (e 0) *
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1) e' u' := by
    rw [jetCoeff_add]
    have h0 : jetCoeff
        (MvPolynomial.C (Polynomial.monomial u (1 : K)) *
          (∑ r ∈ Finset.Ico 1 (e 0 + 1),
            A ^ (e 0 - r) * B ^ r * ((e 0).choose r : JetPoly (D' + 1) K)) *
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1) e' u' = 0 := by
      unfold jetCoeff; rw [hkill_sum, Polynomial.coeff_zero]
    rw [h0, add_zero]
  rw [hadd_c]
  -- Expand `A ^ (e 0) = (X 0 + C X * X 1) ^ (e 0)`.
  have hA : MvPolynomial.C (Polynomial.monomial u (1 : K)) * A ^ (e 0) *
      MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1 =
      ∑ q ∈ Finset.range (e 0 + 1),
        MvPolynomial.monomial (mkExpTail q (e 1 + (e 0 - q)) (expTail e))
          (Polynomial.monomial (u + (e 0 - q)) (((e 0).choose q : ℕ) : K)) := by
    dsimp only [A]
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro q hq
    have hqle : q ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hnat : (((e 0).choose q : ℕ) : JetPoly (D' + 1) K) =
        MvPolynomial.C (Polynomial.C (((e 0).choose q : ℕ) : K)) := by
      simp
    have hX0q : (MvPolynomial.X 0 : JetPoly (D' + 1) K) ^ q =
        MvPolynomial.monomial (Finsupp.single 0 q) 1 := MvPolynomial.X_pow_eq_monomial
    have hX1q : (MvPolynomial.C Polynomial.X * MvPolynomial.X 1 : JetPoly (D' + 1) K) ^ (e 0 - q) =
        MvPolynomial.C (Polynomial.X ^ (e 0 - q)) *
          MvPolynomial.monomial (Finsupp.single 1 (e 0 - q)) 1 := by
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial]
    have hcoeff_poly : Polynomial.monomial u (1 : K) * Polynomial.X ^ (e 0 - q) *
        Polynomial.C (((e 0).choose q : ℕ) : K) =
        Polynomial.monomial (u + (e 0 - q)) (((e 0).choose q : ℕ) : K) := by
      rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, one_mul,
        mul_comm _ (Polynomial.C _), Polynomial.C_mul_monomial, mul_one]
    have hexp : Finsupp.single 0 q + Finsupp.single 1 (e 0 - q) +
        mkExpTail 0 (e 1) (expTail e) = mkExpTail q (e 1 + (e 0 - q)) (expTail e) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [mkExpTail_zero]
      · intro i1
        refine Fin.cases ?_ ?_ i1
        · change (Finsupp.single (0 : Fin (D' + 2)) q) (0 : Fin (D' + 1)).succ +
            (Finsupp.single (1 : Fin (D' + 2)) (e 0 - q)) 1 +
            mkExpTail 0 (e 1) (expTail e) 1 = mkExpTail q (e 1 + (e 0 - q)) (expTail e) 1
          rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero 0),
            Finsupp.single_eq_same, mkExpTail_one, mkExpTail_one]; omega
        · intro j
          change (Finsupp.single (0 : Fin (D' + 2)) q) j.succ.succ +
            (Finsupp.single (1 : Fin (D' + 2)) (e 0 - q)) j.succ.succ +
            mkExpTail 0 (e 1) (expTail e) j.succ.succ =
            mkExpTail q (e 1 + (e 0 - q)) (expTail e) j.succ.succ
          rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _),
            Finsupp.single_eq_of_ne (by
              intro h
              have hv := congrArg Fin.val h
              simp at hv),
            zero_add, zero_add]
          change expTail (mkExpTail 0 (e 1) (expTail e)) j =
            expTail (mkExpTail q (e 1 + (e 0 - q)) (expTail e)) j
          rw [expTail_mkExpTail, expTail_mkExpTail]
    calc
      MvPolynomial.C (Polynomial.monomial u (1 : K)) *
          (MvPolynomial.X 0 ^ q * (MvPolynomial.C Polynomial.X * MvPolynomial.X 1) ^ (e 0 - q) *
            ((e 0).choose q : JetPoly (D' + 1) K)) *
          MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1
        = MvPolynomial.C (Polynomial.monomial u (1 : K) * Polynomial.X ^ (e 0 - q) *
            Polynomial.C (((e 0).choose q : ℕ) : K)) *
          (MvPolynomial.monomial (Finsupp.single 0 q) 1 *
            MvPolynomial.monomial (Finsupp.single 1 (e 0 - q)) 1 *
            MvPolynomial.monomial (mkExpTail 0 (e 1) (expTail e)) 1) := by
          rw [hX0q, hX1q, hnat, map_mul, map_mul]; ring
      _ = _ := by
          rw [hcoeff_poly, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            one_mul, one_mul, hexp, MvPolynomial.C_mul_monomial, mul_one]
  rw [hA]
  unfold jetCoeff
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  have hsum01 : e' 0 + e' 1 = e 0 + e 1 := by
    have h1 := grade_eq_add_tailWeight e
    have h2 := grade_eq_add_tailWeight e'
    rw [htail] at h2
    omega
  have hu'_eq : (u' : ℤ) = (u : ℤ) + ((e' 1 : ℤ) - (e 1 : ℤ)) := by
    have h1 := jetIdx_eq_add_tailIdx e
    have h2 := jetIdx_eq_add_tailIdx e'
    rw [htail] at h2
    omega
  by_cases hle : e' 0 ≤ e 0
  · rw [Finset.sum_eq_single (e' 0)]
    · have hexp_eq : mkExpTail (e' 0) (e 1 + (e 0 - e' 0)) (expTail e) = e' := by
        have he1' : e 1 + (e 0 - e' 0) = e' 1 := by omega
        rw [he1', ← htail, mkExpTail_eta]
      have hu_eq : u + (e 0 - e' 0) = u' := by omega
      rw [MvPolynomial.coeff_monomial, ite_eq_left hexp_eq, Polynomial.coeff_monomial,
        hu_eq, Finsupp.single_eq_same]
    · intro q _ hqne
      rw [MvPolynomial.coeff_monomial, ite_eq_right (by
        intro heq
        have h0 := congrArg (fun f : Fin (D' + 2) →₀ ℕ => f 0) heq
        rw [mkExpTail_zero] at h0
        exact hqne h0), Polynomial.coeff_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · have hch0 : (e 0).choose (e' 0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro q hq
    have hqle : q ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [MvPolynomial.coeff_monomial, ite_eq_right (by
      intro heq
      have h0 := congrArg (fun f : Fin (D' + 2) →₀ ℕ => f 0) heq
      rw [mkExpTail_zero] at h0
      omega), Polynomial.coeff_zero]

/-! ### 4. Intrinsic Block-Slice Pascal Rank Lower Bound (`pascalLB`) & `D = 1` Exactness -/

/-- All high-order tails appearing in `blockDomExp (D' + 1) J s k`. -/
def sliceTailSet (D' J s k : ℕ) : Finset (Fin D' → ℕ) :=
  (blockDomExp (D' + 1) J s k).image expTail

/-- Domain slice of `blockDomExp (D' + 1) J s k` with fixed high-order tail `tail`. -/
def sliceDom (D' J s k : ℕ) (tail : Fin D' → ℕ) : Finset (Fin (D' + 2) →₀ ℕ) :=
  (blockDomExp (D' + 1) J s k).filter (fun e => expTail e = tail)

/-- Target slice of `blockTargExp (D' + 1) m J s k` with fixed high-order tail `tail`. -/
def sliceTarg (D' m J s k : ℕ) (tail : Fin D' → ℕ) : Finset (Fin (D' + 2) →₀ ℕ) :=
  (blockTargExp (D' + 1) m J s k).filter (fun e' => expTail e' = tail)

/-- Rank lower bound on a single `(s, k, tail)` Pascal slice. -/
def pascalSliceRank (D' m J s k : ℕ) (tail : Fin D' → ℕ) : ℕ :=
  min (sliceDom D' J s k tail).card (sliceTarg D' m J s k tail).card

/-- Total Block-Lower-Triangular Pascal Rank Lower Bound for order `D = D' + 1`. -/
def pascalLB (D' m B J : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (B + 1),
    ∑ k ∈ Finset.range (m + J - s),
      ∑ tail ∈ sliceTailSet D' J s k,
        pascalSliceRank D' m J s k tail

/-- At `D = 1` (`D' = 0`), the high-order tail is unique, so `pascalLB 0 m B J = B0 1 m B J`
identically for ALL `m, B, J : ℕ`. -/
theorem pascalLB_zero_eq_B0_one (m B J : ℕ) :
    pascalLB 0 m B J = B0 1 m B J := by
  unfold pascalLB B0 blockB0
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro k _
  by_cases hne : (blockDomExp 1 J s k).Nonempty
  · have htail_eq : sliceTailSet 0 J s k = {Fin.elim0} := by
      ext t
      simp only [sliceTailSet, Finset.mem_image, Finset.mem_singleton]
      constructor
      · intro _; funext j; exact j.elim0
      · rintro rfl
        obtain ⟨e, he⟩ := hne
        exact ⟨e, he, by funext j; exact j.elim0⟩
    rw [htail_eq, Finset.sum_singleton, pascalSliceRank]
    have hdom : sliceDom 0 J s k Fin.elim0 = blockDomExp 1 J s k := by
      ext e; simp [sliceDom, Subsingleton.elim (expTail e) Fin.elim0]
    have htarg : sliceTarg 0 m J s k Fin.elim0 = blockTargExp 1 m J s k := by
      ext e; simp [sliceTarg, Subsingleton.elim (expTail e) Fin.elim0]
    rw [hdom, htarg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [sliceTailSet, hne]

private theorem sliceDom_card_and_mem {D' J s k : ℕ} {tail : Fin D' → ℕ}
    (hpos : 0 < (sliceDom D' J s k tail).card) :
    ∃ a b : ℕ,
      let t := s - tailWeight tail
      tailWeight tail ≤ s ∧ a ≤ b ∧ b ≤ t ∧
      (sliceDom D' J s k tail).card = b - a + 1 ∧
      ∀ e1 : ℕ, a ≤ e1 → e1 ≤ b → mkExpTail (t - e1) e1 tail ∈ sliceDom D' J s k tail := by
  classical
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
  have he0_mem := (Finset.mem_filter.mp he0)
  have he0_dom := mem_blockDomExp.mp he0_mem.1
  have htw_le : tailWeight tail ≤ s := by
    have hg := grade_eq_add_tailWeight e0
    rw [he0_mem.2, he0_dom.1] at hg
    omega
  set t := s - tailWeight tail with htdef
  set v := tailIdx tail with hvdef
  let a := J - (k + v)
  let b := min t (J - v)
  have hv_le : v ≤ J := by
    have hj := jetIdx_eq_add_tailIdx e0
    rw [he0_mem.2] at hj
    omega
  have hab : a ≤ b := by
    have hg := grade_eq_add_tailWeight e0
    have hj := jetIdx_eq_add_tailIdx e0
    rw [he0_mem.2] at hg hj
    omega
  have hbt : b ≤ t := min_le_left _ _
  have hmem_iff (e1 : ℕ) (he1 : e1 ≤ t) :
      mkExpTail (t - e1) e1 tail ∈ sliceDom D' J s k tail ↔ a ≤ e1 ∧ e1 ≤ b := by
    simp only [sliceDom, Finset.mem_filter, mem_blockDomExp, expTail_mkExpTail, and_true]
    rw [grade_eq_add_tailWeight, jetIdx_eq_add_tailIdx, mkExpTail_zero, mkExpTail_one,
      expTail_mkExpTail]
    omega
  have hcard : (sliceDom D' J s k tail).card = b - a + 1 := by
    have hbij : sliceDom D' J s k tail =
        (Finset.Icc a b).image (fun e1 => mkExpTail (t - e1) e1 tail) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro he
        have he_f := Finset.mem_filter.mp he
        have he_d := mem_blockDomExp.mp he_f.1
        have hg := grade_eq_add_tailWeight e
        have hj := jetIdx_eq_add_tailIdx e
        rw [he_f.2] at hg hj
        refine ⟨e 1, ⟨by omega, by omega⟩, ?_⟩
        have he0' : t - e 1 = e 0 := by omega
        rw [he0', ← he_f.2, mkExpTail_eta]
      · rintro ⟨e1, ⟨ha1, hb1⟩, rfl⟩
        exact (hmem_iff e1 (hb1.trans hbt)).mpr ⟨ha1, hb1⟩
    rw [hbij, Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro x _ y _ hxy
      have := congrArg (fun f : Fin (D' + 2) →₀ ℕ => f 1) hxy
      rwa [mkExpTail_one, mkExpTail_one] at this
  exact ⟨a, b, htw_le, hab, hbt, hcard, fun e1 ha1 hb1 => (hmem_iff e1 (hb1.trans hbt)).mpr ⟨ha1, hb1⟩⟩

private theorem sliceTarg_mem_top {D' m J s k : ℕ} {tail : Fin D' → ℕ}
    (hpos : 0 < (sliceTarg D' m J s k tail).card) :
    let t := s - tailWeight tail
    tailWeight tail ≤ s ∧
    (sliceTarg D' m J s k tail).card ≤ t + 1 ∧
    ∀ i : ℕ, i < (sliceTarg D' m J s k tail).card →
      mkExpTail i (t - i) tail ∈ sliceTarg D' m J s k tail := by
  classical
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
  have he0_mem := Finset.mem_filter.mp he0
  have he0_t := mem_blockTargExp.mp he0_mem.1
  have htw_le : tailWeight tail ≤ s := by
    have hg := grade_eq_add_tailWeight e0
    rw [he0_mem.2, he0_t.1] at hg
    omega
  set t := s - tailWeight tail with htdef
  -- Every element of `sliceTarg` is uniquely determined by its `e' 0 ∈ [0, t]`.
  let S0 : Finset ℕ := (sliceTarg D' m J s k tail).image (fun e' => e' 0)
  have hS0_card : S0.card = (sliceTarg D' m J s k tail).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxf := Finset.mem_filter.mp hx
    have hyf := Finset.mem_filter.mp hy
    have hgx := grade_eq_add_tailWeight x
    have hgy := grade_eq_add_tailWeight y
    rw [(mem_blockTargExp.mp hxf.1).1, hxf.2] at hgx
    rw [(mem_blockTargExp.mp hyf.1).1, hyf.2] at hgy
    dsimp only at hxy
    have h1 : x 1 = y 1 := by omega
    rw [← mkExpTail_eta x, ← mkExpTail_eta y, hxy, h1, hxf.2, hyf.2]
  have hS0_sub : S0 ⊆ Finset.range (t + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨e', he', rfl⟩
    have hf := Finset.mem_filter.mp he'
    have hg := grade_eq_add_tailWeight e'
    rw [(mem_blockTargExp.mp hf.1).1, hf.2] at hg
    exact Finset.mem_range.mpr (by omega)
  have hcard_le : (sliceTarg D' m J s k tail).card ≤ t + 1 := by
    rw [← hS0_card]
    exact (Finset.card_le_card hS0_sub).trans (by simp)
  -- `S0` is downward-closed: decreasing `e' 0` increases `e' 1`, increasing `jetIdx`
  -- while DECREASING `(jetIdx + k - J) + (D' + 2) * e' 0`!
  have hdown : ∀ q1 q2 : ℕ, q1 ≤ q2 → q2 ∈ S0 → q1 ∈ S0 := by
    intro q1 q2 hle hq2
    rcases Finset.mem_image.mp hq2 with ⟨e2, he2, rfl⟩
    have h2f := Finset.mem_filter.mp he2
    have h2t := mem_blockTargExp.mp h2f.1
    have hg2 := grade_eq_add_tailWeight e2
    have hj2 := jetIdx_eq_add_tailIdx e2
    rw [h2t.1, h2f.2] at hg2
    rw [h2f.2] at hj2
    refine Finset.mem_image.mpr ⟨mkExpTail q1 (t - q1) tail, ?_, mkExpTail_zero ..⟩
    simp only [sliceTarg, Finset.mem_filter, mem_blockTargExp, expTail_mkExpTail, and_true]
    rw [grade_eq_add_tailWeight, jetIdx_eq_add_tailIdx, mkExpTail_zero, mkExpTail_one,
      expTail_mkExpTail]
    have hstep : (t - q1) + (D' + 1 + 1) * q1 ≤ e2 1 + (D' + 1 + 1) * e2 0 := by
      have hdiff : t - q1 = e2 1 + (e2 0 - q1) := by omega
      rw [hdiff]
      have hmul : (D' + 1 + 1) * e2 0 = (D' + 1 + 1) * q1 + (D' + 1 + 1) * (e2 0 - q1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      have hge1 : e2 0 - q1 ≤ (D' + 1 + 1) * (e2 0 - q1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ⟨by omega, by omega, by omega⟩
  have hmem_range : ∀ i < (sliceTarg D' m J s k tail).card, i ∈ S0 := by
    intro i hi
    by_contra hnot
    have hsub : S0 ⊆ Finset.range i := by
      intro q hq
      apply Finset.mem_range.mpr
      by_contra hge
      exact hnot (hdown i q (by omega) hq)
    have hc := Finset.card_le_card hsub
    rw [hS0_card, Finset.card_range] at hc
    omega
  refine ⟨htw_le, hcard_le, fun i hi => ?_⟩
  rcases Finset.mem_image.mp (hmem_range i hi) with ⟨e', he', he0'⟩
  have hf := Finset.mem_filter.mp he'
  have hg := grade_eq_add_tailWeight e'
  rw [(mem_blockTargExp.mp hf.1).1, hf.2, he0'] at hg
  have he1' : t - i = e' 1 := by omega
  have heq : mkExpTail i (t - i) tail = e' := by
    rw [he1', ← he0', ← hf.2, mkExpTail_eta]
  rwa [heq]

/-- **Global Characteristic-Free Pascal Rank Lower Bound (`originContact_finrank_ge_pascalLB`):**
Over EVERY field `K` of EVERY characteristic, for ALL `D' m B J : ℕ`,
`pascalLB D' m B J ≤ finrank K (range ((originContact (D' + 1) m K).domRestrict (BoxSpace (D' + 1) B J K)))`. -/
theorem originContact_finrank_ge_pascalLB (D' m B J : ℕ) (K : Type*) [Field K] :
    pascalLB D' m B J ≤
      Module.finrank K
        (LinearMap.range ((originContact (D' + 1) m K).domRestrict (BoxSpace (D' + 1) B J K))) := by
  classical
  -- Index set of all active `(s, k, tail)` slices and `Fin (pascalSliceRank ...)` within each.
  let Slices : Finset (ℕ × ℕ × (Fin D' → ℕ)) :=
    (Finset.range (B + 1)).biUnion fun s =>
      (Finset.range (m + J - s)).biUnion fun k =>
        (sliceTailSet D' J s k).image fun tail => (s, k, tail)
  let rOf (sl : ℕ × ℕ × (Fin D' → ℕ)) : ℕ :=
    pascalSliceRank D' m J sl.1 sl.2.1 sl.2.2
  have hSlices_sum : ∑ sl ∈ Slices, rOf sl = pascalLB D' m B J := by
    unfold pascalLB
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_image]
        intro t1 _ t2 _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
      · intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
    · intro s1 _ s2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩
      rcases Finset.mem_image.mp hx1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩
      rcases Finset.mem_image.mp hx2' with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  -- For each slice with `rOf sl > 0`, pick the first `r` domain exponents and top `r` target exponents.
  let Active := Slices.filter (fun sl => 0 < rOf sl)
  have hActive_sum : ∑ sl ∈ Active, rOf sl = pascalLB D' m B J := by
    rw [← hSlices_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro sl hsl hnot
    simp only [Active, Finset.mem_filter, hsl, true_and] at hnot
    omega
  -- Construct canonical domain/target elements per active slice.
  have hdata : ∀ sl : Active,
      ∃ (a : ℕ),
        let s := sl.1.1; let k := sl.1.2.1; let tail := sl.1.2.2
        let t := s - tailWeight tail; let r := rOf sl.1
        tailWeight tail ≤ s ∧ a + (r - 1) ≤ t ∧ r ≤ t + 1 ∧
        (∀ j : Fin r, mkExpTail (t - (a + (r - 1 - j.val))) (a + (r - 1 - j.val)) tail ∈
          sliceDom D' J s k tail) ∧
        (∀ i : Fin r, mkExpTail i.val (t - i.val) tail ∈ sliceTarg D' m J s k tail) := by
    intro sl
    have hpos : 0 < rOf sl.1 := (Finset.mem_filter.mp sl.2).2
    have hdom_pos : 0 < (sliceDom D' J sl.1.1 sl.1.2.1 sl.1.2.2).card :=
      lt_of_lt_of_le hpos (min_le_left _ _)
    have htarg_pos : 0 < (sliceTarg D' m J sl.1.1 sl.1.2.1 sl.1.2.2).card :=
      lt_of_lt_of_le hpos (min_le_right _ _)
    obtain ⟨a, b, htw, hab, hbt, hcardD, hmemD⟩ := sliceDom_card_and_mem hdom_pos
    obtain ⟨_, hcardT, hmemT⟩ := sliceTarg_mem_top htarg_pos
    have hrD : rOf sl.1 ≤ b - a + 1 := hcardD ▸ min_le_left _ _
    have hrT : rOf sl.1 ≤ (sliceTarg D' m J sl.1.1 sl.1.2.1 sl.1.2.2).card := min_le_right _ _
    refine ⟨a, htw, by omega, hrT.trans hcardT, ?_, ?_⟩
    · intro j
      exact hmemD (a + (rOf sl.1 - 1 - j.val)) (by omega) (by omega)
    · intro i
      exact hmemT i.val (lt_of_lt_of_le i.isLt hrT)
  choose aOf haOf using hdata
  -- Global index type `Idx = Σ sl : Active, Fin (rOf sl.1)`.
  let Idx := Σ sl : Active, Fin (rOf sl.1)
  let domExp (x : Idx) : Fin (D' + 2) →₀ ℕ :=
    let s := x.1.1.1; let tail := x.1.1.2.2; let t := s - tailWeight tail
    let r := rOf x.1.1; let a := aOf x.1
    mkExpTail (t - (a + (r - 1 - x.2.val))) (a + (r - 1 - x.2.val)) tail
  let domU (x : Idx) : ℕ := jetIdx (domExp x) + x.1.1.2.1 - J
  let targExp (sl : Active) (i : Fin (rOf sl.1)) : Fin (D' + 2) →₀ ℕ :=
    let s := sl.1.1; let tail := sl.1.2.2; let t := s - tailWeight tail
    mkExpTail i.val (t - i.val) tail
  let targU (sl : Active) (i : Fin (rOf sl.1)) : ℕ :=
    jetIdx (targExp sl i) + sl.1.2.1 - J
  have hdom_mem_box (x : Idx) :
      jetMon K (domExp x) (domU x) ∈ BoxSpace (D' + 1) B J K := by
    have hsl : x.1.1 ∈ Slices := (Finset.mem_filter.mp x.1.2).1
    rcases Finset.mem_biUnion.mp hsl with ⟨s, hs, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨k, _, h2⟩
    rcases Finset.mem_image.mp h2 with ⟨tail, _, heq⟩
    have hsB : x.1.1.1 ≤ B := by
      have := congrArg Prod.fst heq; dsimp only at this; rw [← this]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hdom := (Finset.mem_filter.mp ((haOf x.1).2.2.2.1 x.2)).1
    obtain ⟨hgs, _, hJle⟩ := mem_blockDomExp.mp hdom
    intro d hd
    have hde : d = domExp x := by
      by_contra hne
      have h0 : (jetMon K (domExp x) (domU x)).coeff d = 0 := by
        unfold jetMon; rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
      exact (MvPolynomial.mem_support_iff.mp hd) h0
    subst hde
    exact ⟨hgs.le.trans hsB, hJle⟩
  let R := LinearMap.range ((originContact (D' + 1) m K).domRestrict (BoxSpace (D' + 1) B J K))
  let vec (x : Idx) : R :=
    ⟨originContact (D' + 1) m K (jetMon K (domExp x) (domU x)),
      ⟨⟨jetMon K (domExp x) (domU x), hdom_mem_box x⟩, rfl⟩⟩
  have hlin : LinearIndependent K vec := by
    apply (Fintype.linearIndependent_iff (R := K) (v := vec)).mpr
    intro c hc
    by_contra hne
    push Not at hne
    -- Collect active slices that carry at least one nonzero coefficient.
    let Supp : Finset Active :=
      Finset.univ.filter (fun sl : Active => ∃ j : Fin (rOf sl.1), c ⟨sl, j⟩ ≠ 0)
    have hSupp_ne : Supp.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩⟩
    obtain ⟨sl0, hsl0_mem, hsl0_min⟩ :=
      Finset.exists_min_image Supp (fun sl : Active => tailWeight sl.1.2.2) hSupp_ne
    -- Read off the `rOf sl0.1` target coordinates of `sl0`.
    let r0 := rOf sl0.1
    let t0 := sl0.1.1 - tailWeight sl0.1.2.2
    let v0 := t0 - (aOf sl0 + (r0 - 1))
    have hmul_zero : (pascalMatrix K v0 r0).mulVec (fun j => c ⟨sl0, j⟩) = 0 := by
      funext i
      rw [Matrix.mulVec, dotProduct]
      have hval0 : (∑ x : Idx, c x • (vec x).1) = 0 := by
        have := congrArg Subtype.val hc
        simpa [Submodule.coe_sum] using this
      have hcoord0 : jetCoeff (∑ x : Idx, c x • (vec x).1) (targExp sl0 i) (targU sl0 i) = 0 := by
        rw [hval0, jetCoeff_zero]
      have hsum_coeff :
          jetCoeff (∑ x : Idx, c x • (vec x).1) (targExp sl0 i) (targU sl0 i) =
            ∑ x : Idx, c x * jetCoeff (vec x).1 (targExp sl0 i) (targU sl0 i) := by
        unfold jetCoeff
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro x _
        exact jetCoeff_smul (c x) (vec x).1 (targExp sl0 i) (targU sl0 i)
      rw [hsum_coeff] at hcoord0
      -- Every `x` with `x.1 ≠ sl0` contributes `0`!
      have hother (x : Idx) (hxne : x.1 ≠ sl0) :
          c x * jetCoeff (vec x).1 (targExp sl0 i) (targU sl0 i) = 0 := by
        by_cases hcx : c x = 0
        · rw [hcx, zero_mul]
        · suffices hzero : jetCoeff (vec x).1 (targExp sl0 i) (targU sl0 i) = 0 by
            rw [hzero, mul_zero]
          by_contra hnz
          have hmemT := (Finset.mem_filter.mp ((haOf sl0).2.2.2.2 i)).1
          obtain ⟨hT_s, hT_J, hT_m⟩ := mem_blockTargExp.mp hmemT
          have hmemD := (Finset.mem_filter.mp ((haOf x.1).2.2.2.1 x.2)).1
          obtain ⟨hD_s, hD_J, _⟩ := mem_blockDomExp.mp hmemD
          change grade (targExp sl0 i) = sl0.1.1 at hT_s
          change J - sl0.1.2.1 ≤ jetIdx (targExp sl0 i) at hT_J
          change jetIdx (targExp sl0 i) + (D' + 1 + 1) * (targExp sl0 i) 0 + sl0.1.2.1 < m + J at hT_m
          change grade (domExp x) = x.1.1.1 at hD_s
          change J - x.1.1.2.1 ≤ jetIdx (domExp x) at hD_J
          have htrunc := jetCoeff_truncContact (D := D' + 1) (m := m)
            (backShiftMap (D' + 1) K (jetMon K (domExp x) (domU x))) (targExp sl0 i) (targU sl0 i)
          change jetCoeff (vec x).1 (targExp sl0 i) (targU sl0 i) = _ at htrunc
          have hT_lt : targU sl0 i + (D' + 1 + 1) * (targExp sl0 i) 0 < m := by
            dsimp only [targU]; omega
          rw [ite_eq_left hT_lt] at htrunc
          rw [htrunc] at hnz
          obtain ⟨hgrade_eq, heuler_eq, htail_le⟩ := backShift_tail_le _ _ _ _ hnz
          have hs_eq : x.1.1.1 = sl0.1.1 := by omega
          have hk_eq : x.1.1.2.1 = sl0.1.2.1 := by
            have huD : (domU x : ℤ) - (jetIdx (domExp x) : ℤ) = (x.1.1.2.1 : ℤ) - (J : ℤ) := by
              dsimp only [domU]; omega
            have huT : (targU sl0 i : ℤ) - (jetIdx (targExp sl0 i) : ℤ) =
                (sl0.1.2.1 : ℤ) - (J : ℤ) := by
              dsimp only [targU]; omega
            omega
          have htw_le : tailWeight sl0.1.2.2 ≤ tailWeight x.1.1.2.2 :=
            hsl0_min x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hcx⟩)
          have htail_le' : ∀ j : Fin D', x.1.1.2.2 j ≤ sl0.1.2.2 j := by
            intro j
            have h1 := htail_le j
            have hd1 : domExp x j.succ.succ = x.1.1.2.2 j :=
              congrFun (expTail_mkExpTail _ _ _) j
            have ht1 : targExp sl0 i j.succ.succ = sl0.1.2.2 j :=
              congrFun (expTail_mkExpTail _ _ _) j
            rwa [hd1, ht1] at h1
          have htail_eq : x.1.1.2.2 = sl0.1.2.2 := by
            funext j
            by_contra hneq
            have hlt : x.1.1.2.2 j < sl0.1.2.2 j := lt_of_le_of_ne (htail_le' j) hneq
            have hsum_lt : tailWeight x.1.1.2.2 < tailWeight sl0.1.2.2 :=
              Finset.sum_lt_sum (fun j' _ => htail_le' j') ⟨j, Finset.mem_univ j, hlt⟩
            omega
          exact hxne (Subtype.ext (Prod.ext hs_eq (Prod.ext hk_eq htail_eq)))
      rw [Fintype.sum_sigma, Finset.sum_eq_single sl0] at hcoord0
      · change (∑ j : Fin r0, pascalMatrix K v0 r0 i j * c ⟨sl0, j⟩) = 0
        rw [← hcoord0]
        apply Finset.sum_congr rfl; intro j _
        rw [mul_comm]
        congr 1
        have hmemT := (Finset.mem_filter.mp ((haOf sl0).2.2.2.2 i)).1
        obtain ⟨hT_s, hT_J, hT_m⟩ := mem_blockTargExp.mp hmemT
        have hmemD := (Finset.mem_filter.mp ((haOf sl0).2.2.2.1 j)).1
        obtain ⟨hD_s, hD_J, _⟩ := mem_blockDomExp.mp hmemD
        change grade (targExp sl0 i) = sl0.1.1 at hT_s
        change J - sl0.1.2.1 ≤ jetIdx (targExp sl0 i) at hT_J
        change jetIdx (targExp sl0 i) + (D' + 1 + 1) * (targExp sl0 i) 0 + sl0.1.2.1 < m + J at hT_m
        change grade (domExp ⟨sl0, j⟩) = sl0.1.1 at hD_s
        change J - sl0.1.2.1 ≤ jetIdx (domExp ⟨sl0, j⟩) at hD_J
        have htrunc := jetCoeff_truncContact (D := D' + 1) (m := m)
          (backShiftMap (D' + 1) K (jetMon K (domExp ⟨sl0, j⟩) (domU ⟨sl0, j⟩)))
          (targExp sl0 i) (targU sl0 i)
        change jetCoeff (vec ⟨sl0, j⟩).1 (targExp sl0 i) (targU sl0 i) = _ at htrunc
        have hT_lt : targU sl0 i + (D' + 1 + 1) * (targExp sl0 i) 0 < m := by
          dsimp only [targU]; omega
        rw [ite_eq_left hT_lt] at htrunc
        rw [htrunc, backShift_diag_coeff]
        · unfold pascalMatrix
          rw [mkExpTail_zero, mkExpTail_zero]
          have harg : t0 - (aOf sl0 + (r0 - 1 - j.val)) = v0 + j.val := by
            have ha := (haOf sl0).2.1
            have hj := j.isLt
            dsimp only [v0, t0, r0] at ha ⊢
            omega
          rw [harg]
        · rw [expTail_mkExpTail, expTail_mkExpTail]
        · rw [hT_s, hD_s]
        · dsimp only [domU, targU]; omega
      · intro sl _ hslne
        exact Finset.sum_eq_zero fun j _ => hother ⟨sl, j⟩ hslne
      · intro hnot; exact absurd (Finset.mem_univ sl0) hnot
    have hzero_vec : (fun j : Fin r0 => c ⟨sl0, j⟩) = 0 :=
      pascalMatrix_mulVec_injective K v0 r0 (hmul_zero.trans (Matrix.mulVec_zero _).symm)
    obtain ⟨j0, hj0⟩ := (Finset.mem_filter.mp hsl0_mem).2
    exact hj0 (congrFun hzero_vec j0)
  have hfinR : Module.Finite K R := by
    let BigTarg : Submodule K (JetPoly (D' + 1) K) :=
      ⨆ s ∈ Finset.range (B + 1),
        ⨆ k ∈ Finset.range (m + J - s),
          BlockTargSub (D' + 1) m J s k K
    have hfg_finset : ∀ (S : Finset ℕ) (F : ℕ → Submodule K (JetPoly (D' + 1) K)),
        (∀ i ∈ S, (F i).FG) → (⨆ i ∈ S, F i).FG := by
      intro S F hF
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, iSup_false, iSup_bot]
        exact Submodule.fg_bot
      | insert a S ha ih =>
        have hsup : (⨆ i ∈ insert a S, F i) = F a ⊔ (⨆ i ∈ S, F i) := by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
        rw [hsup]
        exact Submodule.FG.sup (hF a (Finset.mem_insert_self a S))
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hBig_fg : BigTarg.FG := by
      refine hfg_finset (Finset.range (B + 1)) _ fun s _ => ?_
      refine hfg_finset (Finset.range (m + J - s)) _ fun k _ => ?_
      exact Submodule.fg_span ((blockTargExp (D' + 1) m J s k).finite_toSet.image _)
    have hBig_fin : Module.Finite K BigTarg := Module.Finite.iff_fg.mpr hBig_fg
    have hR_le : R ≤ BigTarg := by
      rintro _ ⟨⟨P, hP⟩, rfl⟩
      change originContact (D' + 1) m K P ∈ BigTarg
      have hdecomp : P = ∑ e ∈ P.support, ∑ u ∈ (P.coeff e).support,
          (jetCoeff P e u) • jetMon K e u := by
        conv_lhs => rw [P.as_sum]
        apply Finset.sum_congr rfl; intro e _
        conv_lhs => rw [(P.coeff e).as_sum_support]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro u _
        unfold jetMon jetCoeff
        ext d
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hde
        · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
        · simp
      rw [hdecomp, map_sum]
      apply Submodule.sum_mem; intro e he
      rw [map_sum]
      apply Submodule.sum_mem; intro u _
      rw [map_smul]
      apply Submodule.smul_mem
      obtain ⟨hB, hJ⟩ := hP e he
      let s := grade e
      let k := u + J - jetIdx e
      by_cases hk : k < m + J - s
      · refine Submodule.mem_iSup_of_mem s ?_
        refine Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hB)) ?_
        refine Submodule.mem_iSup_of_mem k ?_
        refine Submodule.mem_iSup_of_mem (Finset.mem_range.mpr hk) ?_
        let Q := originContact (D' + 1) m K (jetMon K e u)
        have hQ : Q = ∑ e' ∈ Q.support, ∑ u' ∈ (Q.coeff e').support,
            (jetCoeff Q e' u') • jetMon K e' u' := by
          conv_lhs => rw [Q.as_sum]
          apply Finset.sum_congr rfl; intro e' _
          conv_lhs => rw [(Q.coeff e').as_sum_support]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro u' _
          unfold jetMon jetCoeff
          ext d
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hde
          · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
          · simp
        change Q ∈ BlockTargSub (D' + 1) m J s k K
        rw [hQ]
        apply Submodule.sum_mem; intro e' _
        apply Submodule.sum_mem; intro u' hu'
        apply Submodule.smul_mem
        have hnz : jetCoeff Q e' u' ≠ 0 := Polynomial.mem_support_iff.mp hu'
        have htr := jetCoeff_truncContact (D := D' + 1) (m := m)
          (backShiftMap (D' + 1) K (jetMon K e u)) e' u'
        change jetCoeff Q e' u' = _ at htr
        have hlt : u' + (D' + 1 + 1) * e' 0 < m := by
          by_contra hge; rw [ite_eq_right hge] at htr; exact hnz htr
        rw [ite_eq_left hlt] at htr
        rw [htr] at hnz
        obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
        have hu'_eq : u' = jetIdx e' + k - J := by omega
        have he'_mem : e' ∈ blockTargExp (D' + 1) m J s k := by
          rw [mem_blockTargExp]
          exact ⟨hg', by omega, by omega⟩
        rw [hu'_eq]
        exact Submodule.subset_span ⟨e', he'_mem, rfl⟩
      · have hzero : originContact (D' + 1) m K (jetMon K e u) = 0 := by
          ext e' u'
          change jetCoeff (originContact (D' + 1) m K (jetMon K e u)) e' u' = 0
          rw [originContact_apply, jetCoeff_truncContact]
          split_ifs with hlt
          · by_contra hnz
            obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
            have h1 := grade_eq_add_jdiff e'
            have h2 := jdiff_le_jetIdx e'
            have h3 : e' 0 ≤ (D' + 1 + 1) * e' 0 := Nat.le_mul_of_pos_left _ (by omega)
            omega
          · rfl
        rw [hzero]; exact Submodule.zero_mem _
    have : IsNoetherian K BigTarg := isNoetherian_of_isNoetherianRing_of_finite K BigTarg
    exact Module.Finite.of_injective (Submodule.inclusion hR_le) (Submodule.inclusion_injective hR_le)
  have hcard_le := hlin.fintype_card_le_finrank
  have hcard_eq : Fintype.card Idx = pascalLB D' m B J := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← hActive_sum]
    exact Finset.sum_coe_sort Active (fun sl => rOf sl)
  rwa [hcard_eq] at hcard_le

/-- **Global Shifted Pascal Rank Lower Bound (`localContact_finrank_ge_pascalLB`):**
Valid at ANY evaluation point `(x, r) : K × K`, ANY order `D = D' + 1`, ANY `m, B, J`,
and ANY field `K` of ANY characteristic. -/
theorem localContact_finrank_ge_pascalLB (D' m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    pascalLB D' m B J ≤
      Module.finrank K
        (LinearMap.range ((localContact (D' + 1) m x r).domRestrict (BoxSpace (D' + 1) B J K))) := by
  rw [localContact_range_eq_originContact]
  exact originContact_finrank_ge_pascalLB D' m B J K

/-- **100% Exact Order-1 Contact Rank Theorem (`localContact_finrank_eq_B0_one`):**
For ALL `m, B, J : ℕ`, ALL `(x, r) : K × K`, and EVERY field `K` of EVERY characteristic,
the local contact rank on `Box(1, B, J)` equals `B0 1 m B J` EXACTLY. -/
theorem localContact_finrank_eq_B0_one (m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K
      (LinearMap.range ((localContact 1 m x r).domRestrict (BoxSpace 1 B J K))) =
      B0 1 m B J := by
  apply le_antisymm
  · exact localContact_finrank_le_B0 1 m B J x r (BoxSpace 1 B J K) le_rfl
  · rw [← pascalLB_zero_eq_B0_one]
    exact localContact_finrank_ge_pascalLB 0 m B J x r

end

end ProximityPrize.SubmissionLower.PascalRankLB
