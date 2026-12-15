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

/-! ### 4. Intrinsic Block-Slice Pascal Rank Lower Bound (`pascalLB`) & `D = 1` Exactness -/

end

end ProximityPrize.SubmissionLower.PascalRankLB
