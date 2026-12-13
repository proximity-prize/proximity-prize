import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# General Order-`D` Symbolic Euler-Block Rank Bound (`SymbolicEulerRank.lean`)

Zero-receipt, characteristic-free algebraic foundation for order-`D` hidden-derivative
interpolation:

1. **General Order-`D` Taylor Remainder Identity (`taylor_remainder_dvd_general`):**
   Over any commutative ring `R`, for any `D : ℕ` and `f : Polynomial R` with `f.eval x = r`,
   `(X - C x)^(D + 1)` divides `f - C r + ∑ j : Fin D, (-1)^(j+1) * (X - C x)^(j+1) * H_{j+1}(f)`.
2. **Invertible Contact Shift (`backShiftEquiv D R`):**
   Algebra equivalence on `JetPoly D R = MvPolynomial (Fin (D + 1)) (Polynomial R)` preserving
   total jet grade `s = grade e` and Euler grade `g = u - jetIdx e`.
3. **Exact `targetOrder` Identity (`targetOrder_identity`):**
   `targetOrder e + (D + 1) * jdiff e = D * grade e + jetIdx e`.
4. **Zero-Receipt Symbolic Block Rank Bound (`localContact_finrank_le_B0`):**
   For any `K`-subspace `M` of `BoxSpace D B J K` and any `(x, r) : K × K`,
   `Module.finrank K (LinearMap.range ((localContact D m x r).domRestrict M)) ≤ B0 D m B J`,
   where `B0 D m B J = ∑ s ∈ range (B+1), ∑ k ∈ range (m + J - s), min (domCard D J s k) (targCard D m J s k)`.
5. **Exact Pure-Kernel Closed-Form Evaluators (`B0Fast2`, `B0Fast3`, `B0Fast4`):**
   Proved equal to `B0` via exact `Finset.card` bijections, enabling fast kernel-only certification
   for `D = 2, 3, 4` with zero hex receipts, zero `native_decide`, and zero `set_option`.
-/

namespace ProximityPrize.SubmissionLower.SymbolicEulerRank

open Polynomial MvPolynomial Finset
open scoped BigOperators Polynomial

/-! ### 1. General Order-`D` Jet Monomial Weights and `targetOrder` Identity -/

/-- Order-`D` jet polynomial ring `R[T][Y_0, ..., Y_D]`. -/
abbrev JetPoly (D : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (Fin (D + 1)) (Polynomial R)

/-- Total `Y`-degree `∑_{j=0}^D e_j`. -/
def grade {D : ℕ} (e : Fin (D + 1) →₀ ℕ) : ℕ :=
  ∑ j : Fin (D + 1), e j

/-- Weighted jet index `∑_{j=0}^D j * e_j`. -/
def jetIdx {D : ℕ} (e : Fin (D + 1) →₀ ℕ) : ℕ :=
  ∑ j : Fin (D + 1), j.val * e j

/-- Derivative-variable degree `∑_{j=1}^D e_j`. -/
def jdiff {D : ℕ} (e : Fin (D + 1) →₀ ℕ) : ℕ :=
  ∑ j : Fin D, e j.succ

/-- Exact `E6970`-generalized target order `D * e_0 + ∑_{j=1}^D (j - 1) * e_j`. -/
def targetOrder {D : ℕ} (e : Fin (D + 1) →₀ ℕ) : ℕ :=
  D * e 0 + ∑ j : Fin D, j.val * e j.succ

theorem grade_eq_add_jdiff {D : ℕ} (e : Fin (D + 1) →₀ ℕ) :
    grade e = e 0 + jdiff e := by
  unfold grade jdiff
  exact Fin.sum_univ_succ (fun j : Fin (D + 1) => e j)

theorem jetIdx_eq_sum_succ {D : ℕ} (e : Fin (D + 1) →₀ ℕ) :
    jetIdx e = ∑ j : Fin D, (j.val + 1) * e j.succ := by
  unfold jetIdx
  rw [Fin.sum_univ_succ]
  simp

theorem targetOrder_identity {D : ℕ} (e : Fin (D + 1) →₀ ℕ) :
    targetOrder e + (D + 1) * jdiff e = D * grade e + jetIdx e := by
  rw [targetOrder, grade_eq_add_jdiff, jetIdx_eq_sum_succ, jdiff,
    Nat.mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem grade_zero {D : ℕ} : grade (0 : Fin (D + 1) →₀ ℕ) = 0 := by
  simp [grade]

theorem jetIdx_zero {D : ℕ} : jetIdx (0 : Fin (D + 1) →₀ ℕ) = 0 := by
  simp [jetIdx]

theorem grade_add {D : ℕ} (e₁ e₂ : Fin (D + 1) →₀ ℕ) :
    grade (e₁ + e₂) = grade e₁ + grade e₂ := by
  simp [grade, Finset.sum_add_distrib]

theorem jetIdx_add {D : ℕ} (e₁ e₂ : Fin (D + 1) →₀ ℕ) :
    jetIdx (e₁ + e₂) = jetIdx e₁ + jetIdx e₂ := by
  simp only [jetIdx, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem grade_single {D : ℕ} (i : Fin (D + 1)) (n : ℕ) :
    grade (Finsupp.single i n) = n := by
  simp [grade, Finsupp.single_apply]

theorem jetIdx_single {D : ℕ} (i : Fin (D + 1)) (n : ℕ) :
    jetIdx (Finsupp.single i n) = i.val * n := by
  simp [jetIdx, Finsupp.single_apply]

theorem jdiff_le_jetIdx {D : ℕ} (e : Fin (D + 1) →₀ ℕ) :
    jdiff e ≤ jetIdx e := by
  rw [jdiff, jetIdx_eq_sum_succ]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.le_mul_of_pos_left (e j.succ) (Nat.succ_pos j.val)

theorem jetIdx_le_mul_grade {D : ℕ} (e : Fin (D + 1) →₀ ℕ) :
    jetIdx e ≤ D * grade e := by
  rw [jetIdx, grade, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_right (e j) (Nat.le_of_lt_succ j.isLt)

/-! ### 2. General Order-`D` Taylor Remainder Divisibility Theorem -/

private theorem hasseDeriv_comp_taylor {R : Type*} [CommRing R] (x : R) (k : ℕ)
    (f : Polynomial R) :
    Polynomial.taylorAlgHom x (Polynomial.hasseDeriv k f) =
      Polynomial.hasseDeriv k (Polynomial.taylorAlgHom x f) := by
  ext n
  change (Polynomial.taylor x (Polynomial.hasseDeriv k f)).coeff n =
    (Polynomial.hasseDeriv k (Polynomial.taylor x f)).coeff n
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_coeff, Polynomial.taylor_coeff]
  have hcomp : Polynomial.hasseDeriv n (Polynomial.hasseDeriv k f) =
      (((n + k).choose k : ℕ) : R) • Polynomial.hasseDeriv (n + k) f := by
    ext m
    simp only [Polynomial.hasseDeriv_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    have hch : (m + n).choose n * (m + n + k).choose k =
        (n + k).choose k * (m + (n + k)).choose (n + k) := by
      have hmul := Nat.choose_mul (n := m + n + k) (k := n + k) (s := k) (by omega)
      have hsub1 : m + n + k - k = m + n := by omega
      have hsub2 : n + k - k = n := by omega
      rw [hsub1, hsub2] at hmul
      have hadd : m + (n + k) = m + n + k := by omega
      rw [hadd]
      linarith
    have hchR : (((m + n).choose n : R) * ((m + n + k).choose k : R)) =
        (((n + k).choose k : R) * ((m + (n + k)).choose (n + k) : R)) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
    have hadd : m + (n + k) = m + n + k := by omega
    rw [hadd] at hchR ⊢
    linear_combination hchR * f.coeff (m + n + k)
  rw [hcomp, Polynomial.eval_smul, smul_eq_mul]

private theorem alternating_choose_sum_prefix {R : Type*} [CommRing R]
    {D d : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D) :
    (1 : R) + ∑ j : Fin D, (-1 : R) ^ (j.val + 1) * ((d.choose (j.val + 1) : ℕ) : R) = 0 := by
  have hZ : ∑ m ∈ Finset.range (d + 1), (-1 : ℤ) ^ m * (d.choose m : ℤ) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have hZ_D : ∑ m ∈ Finset.range (D + 1), (-1 : ℤ) ^ m * (d.choose m : ℤ) = 0 := by
    have hsub : Finset.range (d + 1) ⊆ Finset.range (D + 1) :=
      Finset.range_mono (Nat.succ_le_succ hdD)
    rw [← Finset.sum_subset hsub]
    · exact hZ
    · intro m _ hm
      have hgt : d < m := by
        simp only [Finset.mem_range] at hm
        omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  have hR : ∑ m ∈ Finset.range (D + 1), (-1 : R) ^ m * ((d.choose m : ℕ) : R) = 0 := by
    have hcast := congrArg (Int.cast (R := R)) hZ_D
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast
  rw [Finset.sum_range_succ'] at hR
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at hR
  rw [add_comm] at hR
  rw [← hR]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun m => (-1 : R) ^ (m + 1) * ((d.choose (m + 1) : ℕ) : R)) D]

/-- **General Order-`D` Taylor Remainder Theorem:**
Over ANY commutative ring `R`, for ANY `D : ℕ` and ANY `f : Polynomial R` with `f.eval x = r`,
`(X - C x)^(D + 1)` divides `f - C r + ∑ j : Fin D, (-1)^(j+1) * (X - C x)^(j+1) * H_{j+1}(f)`. -/
theorem taylor_remainder_dvd_general {R : Type*} [CommRing R] (D : ℕ)
    (f : Polynomial R) (x r : R) (hval : f.eval x = r) :
    (Polynomial.X - Polynomial.C x) ^ (D + 1) ∣
      f - Polynomial.C r +
        ∑ j : Fin D,
          ((-1 : Polynomial R) ^ (j.val + 1)) *
            (Polynomial.X - Polynomial.C x) ^ (j.val + 1) *
            Polynomial.hasseDeriv (j.val + 1) f := by
  let g : Polynomial R :=
    f - Polynomial.C r +
      ∑ j : Fin D,
        ((-1 : Polynomial R) ^ (j.val + 1)) *
          (Polynomial.X - Polynomial.C x) ^ (j.val + 1) *
          Polynomial.hasseDeriv (j.val + 1) f
  change (Polynomial.X - Polynomial.C x) ^ (D + 1) ∣ g
  let t : Polynomial R := Polynomial.taylorAlgHom x f
  have hshift : Polynomial.taylorAlgHom x g =
      t - Polynomial.C r +
        ∑ j : Fin D,
          ((-1 : Polynomial R) ^ (j.val + 1)) *
            Polynomial.X ^ (j.val + 1) *
            Polynomial.hasseDeriv (j.val + 1) t := by
    simp only [g, t, map_add, map_sub, map_sum, map_mul, map_pow, map_neg, map_one,
      hasseDeriv_comp_taylor]
    have hC : Polynomial.taylorAlgHom x (Polynomial.C r) = Polynomial.C r := Polynomial.taylor_C x r
    have hCx : Polynomial.taylorAlgHom x (Polynomial.C x) = Polynomial.C x := Polynomial.taylor_C x x
    have hX : Polynomial.taylorAlgHom x Polynomial.X = Polynomial.X + Polynomial.C x :=
      Polynomial.taylor_X x
    rw [hC, hCx, hX, add_sub_cancel_right]
  have hXD : Polynomial.X ^ (D + 1) ∣ Polynomial.taylorAlgHom x g := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [hshift, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have ht0 : t.coeff 0 = r := by
      change (Polynomial.taylor x f).coeff 0 = r
      rw [Polynomial.taylor_coeff_zero, hval]
    by_cases hd0 : d = 0
    · subst hd0
      rw [ht0, Polynomial.coeff_C_zero, sub_self, zero_add]
      apply Finset.sum_eq_zero
      intro j _
      rw [mul_assoc, show (-1 : Polynomial R) ^ (j.val + 1) = Polynomial.C ((-1 : R) ^ (j.val + 1)) by
        simp [map_pow], Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hdD : d ≤ D := Nat.lt_succ_iff.mp hd
      rw [Polynomial.coeff_C, ite_eq_right hd0, sub_zero]
      have hterm (j : Fin D) :
          (((-1 : Polynomial R) ^ (j.val + 1)) * Polynomial.X ^ (j.val + 1) *
            Polynomial.hasseDeriv (j.val + 1) t).coeff d =
          ((-1 : R) ^ (j.val + 1) * ((d.choose (j.val + 1) : ℕ) : R)) * t.coeff d := by
        rw [mul_assoc, show (-1 : Polynomial R) ^ (j.val + 1) = Polynomial.C ((-1 : R) ^ (j.val + 1)) by
          simp [map_pow], Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        by_cases hle : j.val + 1 ≤ d
        · rw [ite_eq_left hle, Polynomial.hasseDeriv_coeff]
          have hsub : d - (j.val + 1) + (j.val + 1) = d := Nat.sub_add_cancel hle
          rw [hsub]
          ring
        · rw [ite_eq_right hle, mul_zero]
          have hgt : d < j.val + 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]
          simp
      simp_rw [hterm, ← Finset.sum_mul]
      calc
        t.coeff d + (∑ j : Fin D, (-1 : R) ^ (j.val + 1) * ((d.choose (j.val + 1) : ℕ) : R)) * t.coeff d
            = ((1 : R) + ∑ j : Fin D, (-1 : R) ^ (j.val + 1) * ((d.choose (j.val + 1) : ℕ) : R)) *
                t.coeff d := by ring
        _ = 0 * t.coeff d := by rw [alternating_choose_sum_prefix hd1 hdD]
        _ = 0 := zero_mul _
  obtain ⟨q, hq⟩ := hXD
  refine ⟨Polynomial.taylorAlgHom (-x) q, ?_⟩
  have hback := congrArg (Polynomial.taylorAlgHom (-x)) hq
  have hcancel : Polynomial.taylorAlgHom (-x) (Polynomial.taylorAlgHom x g) = g := by
    change Polynomial.taylor (-x) (Polynomial.taylor x g) = g
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
  rw [hcancel, map_mul, map_pow] at hback
  have hXneg : Polynomial.taylorAlgHom (-x) Polynomial.X = Polynomial.X - Polynomial.C x := by
    change Polynomial.taylor (-x) Polynomial.X = _
    rw [Polynomial.taylor_X, map_neg, sub_eq_add_neg]
  rw [hXneg] at hback
  exact hback

/-! ### 3. General Order-`D` Invertible Contact Shift (`backShiftEquiv`) -/

/-- Sign-weighted monomial `(-1)^j * T^(j+1)` appearing in the order-`D` contact shift. -/
noncomputable def backShiftCoeff {R : Type*} [CommRing R] (j : ℕ) : Polynomial R :=
  (-1 : Polynomial R) ^ j * Polynomial.X ^ (j + 1)

/-- Forward order-`D` contact shift on `JetPoly D R`:
`Y_0 ↦ Y_0 + ∑_{j=0}^{D-1} (-1)^j T^{j+1} Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
noncomputable def backShiftMap (D : ℕ) (R : Type*) [CommRing R] :
    JetPoly D R →ₐ[Polynomial R] JetPoly D R :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases
      (MvPolynomial.X 0 +
        ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := R) j.val) * MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ)
      i

/-- Inverse order-`D` contact shift on `JetPoly D R`:
`Y_0 ↦ Y_0 - ∑_{j=0}^{D-1} (-1)^j T^{j+1} Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
noncomputable def backShiftInv (D : ℕ) (R : Type*) [CommRing R] :
    JetPoly D R →ₐ[Polynomial R] JetPoly D R :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases
      (MvPolynomial.X 0 -
        ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := R) j.val) * MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ)
      i

/-- Invertible order-`D` contact shift algebra equivalence `backShiftEquiv D R`. -/
noncomputable def backShiftEquiv (D : ℕ) (R : Type*) [CommRing R] :
    JetPoly D R ≃ₐ[Polynomial R] JetPoly D R :=
  AlgEquiv.ofAlgHom (backShiftMap D R) (backShiftInv D R)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [backShiftMap, backShiftInv, MvPolynomial.algebraMap_eq]
      · intro j
        simp [backShiftMap, backShiftInv])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [backShiftMap, backShiftInv, MvPolynomial.algebraMap_eq]
      · intro j
        simp [backShiftMap, backShiftInv])

/-- Raw affine shift `X ↦ X + x`, `Y_0 ↦ r + Y_0`, `Y_{j+1} ↦ Y_{j+1}` on `JetPoly D R`. -/
noncomputable def rawShift (D : ℕ) {R : Type*} [CommRing R] (x r : R) :
    JetPoly D R →ₐ[R] JetPoly D R :=
  let base : Polynomial R →ₐ[R] Polynomial R :=
    Polynomial.eval₂AlgHom (Algebra.ofId R (Polynomial R))
      (Polynomial.X + Polynomial.C x) (fun _ => Commute.all _ _)
  let ev : JetPoly D R →ₐ[Polynomial R] JetPoly D R :=
    MvPolynomial.aeval fun i : Fin (D + 1) =>
      Fin.cases
        (MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0)
        (fun j : Fin D => MvPolynomial.X j.succ)
        i
  (ev.restrictScalars R).comp (MvPolynomial.mapAlgHom (R := R) base)

/-- Full order-`D` physical Taylor shift `atPhysical D x r = backShiftMap ∘ rawShift`. -/
noncomputable def atPhysical (D : ℕ) {R : Type*} [CommRing R] (x r : R) :
    JetPoly D R →ₐ[R] JetPoly D R :=
  ((backShiftMap D R).restrictScalars R).comp (rawShift D x r)

/-! ### 4. Contact Truncation, Euler Block Decomposition, and `B0` Rank Bound -/

/-- Exact coefficient of `T^u * Y^e` in `P : JetPoly D R`. -/
def jetCoeff {D : ℕ} {R : Type*} [CommSemiring R] (P : JetPoly D R)
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) : R :=
  (P.coeff e).coeff u

theorem jetCoeff_zero {D : ℕ} {R : Type*} [CommSemiring R] (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    jetCoeff (0 : JetPoly D R) e u = 0 := by
  simp [jetCoeff]

theorem jetCoeff_add {D : ℕ} {R : Type*} [CommSemiring R] (P Q : JetPoly D R)
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    jetCoeff (P + Q) e u = jetCoeff P e u + jetCoeff Q e u := by
  simp [jetCoeff]

private theorem smul_eq_CC_mul {D : ℕ} {R : Type*} [CommRing R] (c : R) (P : JetPoly D R) :
    c • P = MvPolynomial.C (Polynomial.C c) * P := by
  rw [← MvPolynomial.smul_eq_C_mul]
  ext e
  simp [Polynomial.smul_eq_C_mul]

theorem jetCoeff_smul {D : ℕ} {R : Type*} [CommRing R] (c : R) (P : JetPoly D R)
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    jetCoeff (c • P) e u = c * jetCoeff P e u := by
  rw [jetCoeff, smul_eq_CC_mul, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, jetCoeff]

/-- Truncate a univariate polynomial `p : Polynomial K` to degrees `u` with `u + (D + 1) * a0 < m`. -/
private noncomputable def truncPoly (D m a0 : ℕ) {K : Type*} [Field K] (p : Polynomial K) :
    Polynomial K :=
  ∑ u ∈ p.support.filter (fun u => u + (D + 1) * a0 < m), Polynomial.monomial u (p.coeff u)

private theorem coeff_truncPoly (D m a0 : ℕ) {K : Type*} [Field K] (p : Polynomial K) (u : ℕ) :
    (truncPoly D m a0 p).coeff u = if u + (D + 1) * a0 < m then p.coeff u else 0 := by
  classical
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hmem : u ∈ p.support.filter (fun v => v + (D + 1) * a0 < m)
  · rw [Finset.sum_eq_single u]
    · simp [(Finset.mem_filter.mp hmem).2]
    · intro b _ hbu; simp [hbu]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · split_ifs with hlt
      · have hnot : u ∉ p.support := fun h => hmem (Finset.mem_filter.mpr ⟨h, hlt⟩)
        exact (Polynomial.notMem_support_iff.mp hnot).symm
      · rfl
    · intro b hb
      have hbu : b ≠ u := fun h => hmem (h ▸ hb)
      simp [hbu]

private theorem truncPoly_zero (D m a0 : ℕ) {K : Type*} [Field K] :
    truncPoly D m a0 (0 : Polynomial K) = 0 := by
  ext u; simp [coeff_truncPoly]

private theorem truncPoly_add (D m a0 : ℕ) {K : Type*} [Field K] (p q : Polynomial K) :
    truncPoly D m a0 (p + q) = truncPoly D m a0 p + truncPoly D m a0 q := by
  ext u
  simp only [Polynomial.coeff_add, coeff_truncPoly]
  split_ifs <;> simp

private theorem truncPoly_C_mul (D m a0 : ℕ) {K : Type*} [Field K] (c : K) (p : Polynomial K) :
    truncPoly D m a0 (Polynomial.C c * p) = Polynomial.C c * truncPoly D m a0 p := by
  ext u
  simp only [Polynomial.coeff_C_mul, coeff_truncPoly]
  split_ifs <;> simp

/-- Coefficient-wise contact truncation keeping terms `(e, u)` with `u + (D + 1) * e 0 < m`. -/
noncomputable def truncContact (D m : ℕ) (K : Type*) [Field K] :
    JetPoly D K →ₗ[K] JetPoly D K where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e (truncPoly D m (e 0) (P.coeff e))
  map_add' P Q := by
    classical
    apply MvPolynomial.ext
    intro e
    have hcoeff (A : JetPoly D K) :
        (∑ x ∈ A.support, MvPolynomial.monomial x (truncPoly D m (x 0) (A.coeff x))).coeff e =
          truncPoly D m (e 0) (A.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ A.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro h; exact absurd he h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, truncPoly_zero]
        · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
    rw [hcoeff (P + Q)]
    have hadd_r :
        (∑ x ∈ P.support, MvPolynomial.monomial x (truncPoly D m (x 0) (P.coeff x)) +
          ∑ x ∈ Q.support, MvPolynomial.monomial x (truncPoly D m (x 0) (Q.coeff x))).coeff e =
        (∑ x ∈ P.support, MvPolynomial.monomial x (truncPoly D m (x 0) (P.coeff x))).coeff e +
          (∑ x ∈ Q.support, MvPolynomial.monomial x (truncPoly D m (x 0) (Q.coeff x))).coeff e := by
      simp
    have hadd_pq : (P + Q).coeff e = P.coeff e + Q.coeff e := by simp
    rw [hadd_r, hcoeff P, hcoeff Q, hadd_pq, truncPoly_add]
  map_smul' c P := by
    classical
    apply MvPolynomial.ext
    intro e
    have hcoeff (A : JetPoly D K) :
        (∑ x ∈ A.support, MvPolynomial.monomial x (truncPoly D m (x 0) (A.coeff x))).coeff e =
          truncPoly D m (e 0) (A.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : e ∈ A.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hbe; simp [hbe]
        · intro h; exact absurd he h
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp he, truncPoly_zero]
        · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
    simp only [RingHom.id_apply]
    rw [smul_eq_CC_mul c (∑ x ∈ P.support, _), MvPolynomial.coeff_C_mul,
      hcoeff (c • P), hcoeff P, smul_eq_CC_mul c P, MvPolynomial.coeff_C_mul, truncPoly_C_mul]

theorem jetCoeff_truncContact {D m : ℕ} {K : Type*} [Field K] (P : JetPoly D K)
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    jetCoeff (truncContact D m K P) e u =
      if u + (D + 1) * e 0 < m then jetCoeff P e u else 0 := by
  classical
  have hcoeff :
      (truncContact D m K P).coeff e = truncPoly D m (e 0) (P.coeff e) := by
    change (∑ x ∈ P.support, MvPolynomial.monomial x (truncPoly D m (x 0) (P.coeff x))).coeff e = _
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hbe; simp [hbe]
      · intro h; exact absurd he h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp he, truncPoly_zero]
      · intro b hb; have hbe : b ≠ e := fun h => he (h ▸ hb); simp [hbe]
  rw [jetCoeff, hcoeff, coeff_truncPoly, jetCoeff]

/-- Order-`D` local contact truncation map at `(x, r)` of order `m`. -/
noncomputable def localContact (D m : ℕ) {K : Type*} [Field K] (x r : K) :
    JetPoly D K →ₗ[K] JetPoly D K :=
  (truncContact D m K).comp (atPhysical D x r).toLinearMap

/-- Origin contact truncation map `truncContact ∘ backShiftMap`. -/
noncomputable def originContact (D m : ℕ) (K : Type*) [Field K] :
    JetPoly D K →ₗ[K] JetPoly D K :=
  (truncContact D m K).comp ((backShiftMap D K).restrictScalars K).toLinearMap

theorem originContact_apply (D m : ℕ) {K : Type*} [Field K] (P : JetPoly D K) :
    originContact D m K P = truncContact D m K (backShiftMap D K P) := rfl

theorem localContact_apply (D m : ℕ) {K : Type*} [Field K] (x r : K) (P : JetPoly D K) :
    localContact D m x r P = originContact D m K (rawShift D x r P) := rfl

/-- Box subspace of `JetPoly D K`: jet exponents satisfy `grade e ≤ B ∧ jetIdx e ≤ J`. -/
def BoxSpace (D B J : ℕ) (K : Type*) [Field K] : Submodule K (JetPoly D K) where
  carrier := {P | ∀ e ∈ P.support, grade e ≤ B ∧ jetIdx e ≤ J}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hP e h
    · exact hQ e h
  smul_mem' := by
    intro c P hP e he
    have hsub : (c • P).support ⊆ P.support := by
      intro x hx
      by_contra hnot
      have h0 : P.coeff x = 0 := MvPolynomial.notMem_support_iff.mp hnot
      have h1 : (c • P).coeff x = Polynomial.C c * P.coeff x := by
        rw [smul_eq_CC_mul, MvPolynomial.coeff_C_mul]
      exact MvPolynomial.mem_support_iff.mp hx (by rw [h1, h0, mul_zero])
    exact hP e (hsub he)

private theorem finset_sum_finsupp_apply {α ι : Type*} (s : Finset ι)
    (g : ι → (α →₀ ℕ)) (a : α) :
    (∑ j ∈ s, g j) a = ∑ j ∈ s, g j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.coe_add, Pi.add_apply, ih]

private theorem sum_single_succ_apply {D : ℕ} (f : Fin D → ℕ) (i : Fin (D + 1)) :
    (∑ j : Fin D, Finsupp.single j.succ (f j)) i =
      Fin.cases 0 f i := by
  rw [finset_sum_finsupp_apply]
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h

private theorem rawShift_monomial_mem_box {D B J : ℕ} {K : Type*} [Field K] (x r : K)
    (e : Fin (D + 1) →₀ ℕ) (p : Polynomial K) (hB : grade e ≤ B) (hJ : jetIdx e ≤ J) :
    rawShift D x r (MvPolynomial.monomial e p) ∈ BoxSpace D B J K := by
  classical
  have hprod : MvPolynomial.monomial e p =
      MvPolynomial.C p * (MvPolynomial.X 0 ^ e 0 * ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  rw [hprod, map_mul, map_mul, map_pow, map_prod]
  let p' : Polynomial K :=
    Polynomial.eval₂AlgHom (Algebra.ofId K (Polynomial K))
      (Polynomial.X + Polynomial.C x) (fun _ => Commute.all _ _) p
  have hC : rawShift D x r (MvPolynomial.C p) = MvPolynomial.C p' := by
    simp [rawShift, p']
  have hX0 : rawShift D x r (MvPolynomial.X 0) = MvPolynomial.C (Polynomial.C r) + MvPolynomial.X 0 := by
    simp [rawShift]
  have hXs (j : Fin D) : rawShift D x r (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp [rawShift]
  rw [hC, hX0]
  simp_rw [map_pow, hXs]
  rw [add_pow, Finset.sum_mul, Finset.mul_sum]
  apply Submodule.sum_mem
  intro t ht
  have ht_le : t ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  let e' : Fin (D + 1) →₀ ℕ :=
    Finsupp.single 0 (e 0 - t) + ∑ j : Fin D, Finsupp.single j.succ (e j.succ)
  have he'0 : e' 0 = e 0 - t := by
    simp [e']
  have he's (j : Fin D) : e' j.succ = e j.succ := by
    dsimp only [e']
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j),
      zero_add, sum_single_succ_apply, Fin.cases_succ]
  have hmon :
      MvPolynomial.C p' *
        ((MvPolynomial.C (Polynomial.C r) ^ t * MvPolynomial.X 0 ^ (e 0 - t) *
            ((e 0).choose t : JetPoly D K)) *
          ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ) =
      MvPolynomial.monomial e'
        (p' * Polynomial.C r ^ t * (((e 0).choose t : ℕ) : Polynomial K)) := by
    have hprod_eq :
        MvPolynomial.X 0 ^ (e 0 - t) * ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ =
          MvPolynomial.monomial e' (1 : Polynomial K) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_succ, he'0]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [he's j]
    rw [← MvPolynomial.C_pow, ← map_natCast (MvPolynomial.C : Polynomial K →+* JetPoly D K)]
    calc
      MvPolynomial.C p' *
          ((MvPolynomial.C (Polynomial.C r ^ t) * MvPolynomial.X 0 ^ (e 0 - t) *
              MvPolynomial.C (((e 0).choose t : ℕ) : Polynomial K)) *
            ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ)
          = MvPolynomial.C (p' * Polynomial.C r ^ t * (((e 0).choose t : ℕ) : Polynomial K)) *
              (MvPolynomial.X 0 ^ (e 0 - t) * ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ) := by
              simp only [map_mul]; ring
      _ = MvPolynomial.C (p' * Polynomial.C r ^ t * (((e 0).choose t : ℕ) : Polynomial K)) *
            MvPolynomial.monomial e' 1 := by rw [hprod_eq]
      _ = MvPolynomial.monomial e' (p' * Polynomial.C r ^ t * (((e 0).choose t : ℕ) : Polynomial K)) := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon]
  intro d hd
  have hde : d = e' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst hde
  constructor
  · rw [grade_eq_add_jdiff, he'0]
    have hj : jdiff e' = jdiff e := by
      unfold jdiff; apply Finset.sum_congr rfl; intro j _; exact he's j
    rw [hj]
    rw [grade_eq_add_jdiff] at hB
    omega
  · rw [jetIdx_eq_sum_succ]
    have hj : (∑ j : Fin D, (j.val + 1) * e' j.succ) = jetIdx e := by
      rw [jetIdx_eq_sum_succ]
      apply Finset.sum_congr rfl; intro j _; rw [he's j]
    rw [hj]
    exact hJ

theorem rawShift_mem_box {D B J : ℕ} {K : Type*} [Field K] (x r : K) {P : JetPoly D K}
    (hP : P ∈ BoxSpace D B J K) : rawShift D x r P ∈ BoxSpace D B J K := by
  classical
  rw [P.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  have h := hP e he
  exact rawShift_monomial_mem_box x r e (P.coeff e) h.1 h.2

/-- Exact support of `backShiftMap` on a single monomial `T^u * Y^e`:
every output monomial `T^{u'} * Y^{e'}` preserves total `grade` and Euler grade `u - jetIdx`,
and satisfies `jetIdx e ≤ jetIdx e'`. -/
private theorem backShiftMap_monomial_support {D : ℕ} {K : Type*} [Field K]
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) (c : K) :
    ∀ e' u', jetCoeff (backShiftMap D K (MvPolynomial.monomial e (Polynomial.monomial u c))) e' u' ≠ 0 →
      grade e' = grade e ∧
      (u' : ℤ) - (jetIdx e' : ℤ) = (u : ℤ) - (jetIdx e : ℤ) ∧
      jetIdx e ≤ jetIdx e' := by
  classical
  have hprod : MvPolynomial.monomial e (Polynomial.monomial u c) =
      MvPolynomial.C (Polynomial.monomial u c) *
        (MvPolynomial.X 0 ^ e 0 * ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  suffices hgen : ∀ (n : ℕ) (e_tail : Fin (D + 1) →₀ ℕ) (u₀ : ℕ) (a : K),
      e_tail 0 = 0 →
      ∀ e' u',
        jetCoeff
          (MvPolynomial.C (Polynomial.monomial u₀ a) *
            ((MvPolynomial.X 0 +
              ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ) ^ n *
              MvPolynomial.monomial e_tail 1)) e' u' ≠ 0 →
        grade e' = n + grade e_tail ∧
        (u' : ℤ) - (jetIdx e' : ℤ) = (u₀ : ℤ) - (jetIdx e_tail : ℤ) ∧
        jetIdx e_tail ≤ jetIdx e' by
    let e_tail : Fin (D + 1) →₀ ℕ := ∑ j : Fin D, Finsupp.single j.succ (e j.succ)
    have ht0 : e_tail 0 = 0 := by simp [e_tail, sum_single_succ_apply]
    have hts (j : Fin D) : e_tail j.succ = e j.succ := by simp [e_tail, sum_single_succ_apply]
    have hgt : e 0 + grade e_tail = grade e := by
      rw [grade_eq_add_jdiff e, grade_eq_add_jdiff e_tail, ht0, zero_add]
      congr 1; unfold jdiff; apply Finset.sum_congr rfl; intro j _; exact hts j
    have hjt : jetIdx e_tail = jetIdx e := by
      rw [jetIdx_eq_sum_succ, jetIdx_eq_sum_succ]
      apply Finset.sum_congr rfl; intro j _; rw [hts j]
    have hmap :
        backShiftMap D K (MvPolynomial.monomial e (Polynomial.monomial u c)) =
        MvPolynomial.C (Polynomial.monomial u c) *
          ((MvPolynomial.X 0 +
            ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ) ^ e 0 *
            MvPolynomial.monomial e_tail 1) := by
      rw [hprod, map_mul, map_mul, map_pow, map_prod]
      have hC : backShiftMap D K (MvPolynomial.C (Polynomial.monomial u c)) =
          MvPolynomial.C (Polynomial.monomial u c) := by
        simp [backShiftMap]
      have hX0 : backShiftMap D K (MvPolynomial.X 0) =
          MvPolynomial.X 0 +
            ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ := by
        simp [backShiftMap]
      have hXs (j : Fin D) : backShiftMap D K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
        simp [backShiftMap]
      have htail : (∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ) =
          MvPolynomial.monomial e_tail (1 : Polynomial K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
          Fin.prod_univ_succ, ht0, pow_zero, one_mul]
        apply Finset.prod_congr rfl; intro j _; rw [hts j]
      rw [hC, hX0]
      simp_rw [map_pow, hXs]
      rw [htail]
    intro e' u' hne
    rw [hmap] at hne
    obtain ⟨h1, h2, h3⟩ := hgen (e 0) e_tail u c ht0 e' u' hne
    exact ⟨h1.trans hgt, by rw [h2, hjt], by rw [← hjt]; exact h3⟩
  intro n
  induction n with
  | zero =>
    intro e_tail u₀ a _ e' u' hne
    rw [pow_zero, one_mul, MvPolynomial.C_mul_monomial, mul_one] at hne
    have heq : e' = e_tail := by
      by_contra h
      apply hne
      simp [jetCoeff, MvPolynomial.coeff_monomial, Ne.symm h]
    subst heq
    have huq : u' = u₀ := by
      by_contra h
      apply hne
      simp [jetCoeff, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial, Ne.symm h]
    subst huq
    exact ⟨by simp, rfl, le_rfl⟩
  | succ n ih =>
    intro e_tail u₀ a ht0 e' u' hne
    set S : JetPoly D K :=
      MvPolynomial.X 0 +
        ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ with hSdef
    let A : JetPoly D K := MvPolynomial.C (Polynomial.monomial u₀ a)
    let M : JetPoly D K := S ^ n * MvPolynomial.monomial e_tail 1
    have hpowS : S ^ (n + 1) =
        (MvPolynomial.X 0 +
          ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ) *
          S ^ n := by
      rw [pow_succ', ← hSdef]
    have hterm_eq (j : Fin D) :
        A * (MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ * M) =
        MvPolynomial.C (Polynomial.monomial (u₀ + (j.val + 1)) (a * (-1 : K) ^ j.val)) *
          (S ^ n * MvPolynomial.monomial (e_tail + Finsupp.single j.succ 1) 1) := by
      have hcoeff :
          Polynomial.monomial u₀ a * backShiftCoeff (R := K) j.val =
            Polynomial.monomial (u₀ + (j.val + 1)) (a * (-1 : K) ^ j.val) := by
        unfold backShiftCoeff
        rw [show (-1 : Polynomial K) ^ j.val = Polynomial.C ((-1 : K) ^ j.val) by simp [map_pow],
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial]
      have hmon :
          MvPolynomial.X j.succ * MvPolynomial.monomial e_tail (1 : Polynomial K) =
            MvPolynomial.monomial (e_tail + Finsupp.single j.succ 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          add_comm (Finsupp.single j.succ 1) e_tail]
      have hreassoc : ∀ (x y z w t : JetPoly D K),
          x * (y * z * (w * t)) = (x * y) * (w * (z * t)) := fun x y z w t => by
        rw [← mul_assoc x (y * z), ← mul_assoc x y z, mul_assoc (x * y) z (w * t),
          ← mul_assoc z w t, mul_comm z w, mul_assoc w z t]
      calc
        A * (MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ * M)
            = (A * MvPolynomial.C (backShiftCoeff (R := K) j.val)) *
                (S ^ n * (MvPolynomial.X j.succ * MvPolynomial.monomial e_tail 1)) :=
              hreassoc A (MvPolynomial.C (backShiftCoeff (R := K) j.val))
                (MvPolynomial.X j.succ) (S ^ n) (MvPolynomial.monomial e_tail 1)
        _ = MvPolynomial.C (Polynomial.monomial u₀ a * backShiftCoeff (R := K) j.val) *
              (S ^ n * (MvPolynomial.X j.succ * MvPolynomial.monomial e_tail 1)) := by
              rw [← map_mul]
        _ = _ := by rw [hcoeff, hmon]
    have hexpand :
        A * (S ^ (n + 1) * MvPolynomial.monomial e_tail 1) =
        MvPolynomial.X 0 * (A * M) +
        ∑ j : Fin D,
          MvPolynomial.C (Polynomial.monomial (u₀ + (j.val + 1)) (a * (-1 : K) ^ j.val)) *
            (S ^ n * MvPolynomial.monomial (e_tail + Finsupp.single j.succ 1) 1) := by
      have hstep1 :
          A * (S ^ (n + 1) * MvPolynomial.monomial e_tail 1) =
          A * ((MvPolynomial.X 0 +
            ∑ j : Fin D, MvPolynomial.C (backShiftCoeff (R := K) j.val) * MvPolynomial.X j.succ) * M) := by
        rw [hpowS, mul_assoc]
      rw [hstep1, add_mul, mul_add, mul_left_comm A (MvPolynomial.X 0) M,
        Finset.sum_mul, Finset.mul_sum]
      exact congrArg (MvPolynomial.X 0 * (A * M) + ·) (Finset.sum_congr rfl fun j _ => hterm_eq j)
    change jetCoeff (A * (S ^ (n + 1) * MvPolynomial.monomial e_tail 1)) e' u' ≠ 0 at hne
    rw [hexpand, jetCoeff_add] at hne
    by_cases hleft : jetCoeff (MvPolynomial.X 0 * (A * M)) e' u' ≠ 0
    · have he0_pos : 1 ≤ e' 0 := by
        by_contra h0
        have he0z : e' 0 = 0 := by omega
        apply hleft
        unfold jetCoeff
        rw [MvPolynomial.coeff_X_mul']
        simp [he0z]
      let e'' : Fin (D + 1) →₀ ℕ := e' - Finsupp.single 0 1
      have he'_eq : Finsupp.single 0 1 + e'' = e' := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [e'']; omega
        · simp [e'', Finsupp.single_eq_of_ne hi]
      have hne'' : jetCoeff (A * M) e'' u' ≠ 0 := by
        intro hz
        apply hleft
        unfold jetCoeff at hz ⊢
        rw [← he'_eq, MvPolynomial.coeff_X_mul, hz]
      obtain ⟨h1, h2, h3⟩ := ih e_tail u₀ a ht0 e'' u' hne''
      rw [← he'_eq, grade_add, grade_single, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, zero_add]
      exact ⟨by omega, h2, h3⟩
    · push Not at hleft
      rw [hleft, zero_add] at hne
      have hex : ∃ j : Fin D,
          jetCoeff
            (MvPolynomial.C (Polynomial.monomial (u₀ + (j.val + 1)) (a * (-1 : K) ^ j.val)) *
              (S ^ n * MvPolynomial.monomial (e_tail + Finsupp.single j.succ 1) 1)) e' u' ≠ 0 := by
        by_contra! hall
        apply hne
        unfold jetCoeff
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun j _ => hall j
      obtain ⟨j, hj⟩ := hex
      have ht0' : (e_tail + Finsupp.single j.succ 1 : Fin (D + 1) →₀ ℕ) 0 = 0 := by
        simp [ht0]
      obtain ⟨h1, h2, h3⟩ := ih (e_tail + Finsupp.single j.succ 1) (u₀ + (j.val + 1))
        (a * (-1 : K) ^ j.val) ht0' e' u' hj
      rw [grade_add, grade_single] at h1
      rw [jetIdx_add, jetIdx_single, mul_one] at h2 h3
      refine ⟨by omega, ?_, by omega⟩
      have hjv : (j.succ : Fin (D + 1)).val = j.val + 1 := rfl
      rw [hjv] at h2
      push_cast at h2
      omega

/-! ### 5. Exact Finite Block Index Sets and Zero-Receipt `B0` Definition -/

/-- Finite set of all `Fin (D + 1) →₀ ℕ` exponents with `grade e ≤ B` and `jetIdx e ≤ J`. -/
noncomputable def boxExpFinset : (D B J : ℕ) → Finset (Fin (D + 1) →₀ ℕ)
  | 0, B, _ => (Finset.range (B + 1)).image (fun a => Finsupp.single 0 a)
  | D + 1, B, J =>
    (Finset.range (min B (J / (D + 1)) + 1)).biUnion fun c =>
      (boxExpFinset D (B - c) (J - (D + 1) * c)).image fun e =>
        Finsupp.equivFunOnFinite.symm
          (Fin.snoc (fun i : Fin (D + 1) => e i) c)

theorem mem_boxExpFinset_iff : ∀ (D B J : ℕ) (e : Fin (D + 1) →₀ ℕ),
    e ∈ boxExpFinset D B J ↔ grade e ≤ B ∧ jetIdx e ≤ J
  | 0, B, J, e => by
    simp only [boxExpFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp [grade_single, jetIdx_single]; omega
    · rintro ⟨hB, _⟩
      refine ⟨e 0, ?_, ?_⟩
      · simp [grade] at hB; omega
      · ext i; fin_cases i; simp
  | D + 1, B, J, e => by
    simp only [boxExpFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    let c := e (Fin.last (D + 1))
    let e0 : Fin (D + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin (D + 1) => e i.castSucc)
    have hgrade_split : grade e = grade e0 + c := by
      unfold grade
      rw [Fin.sum_univ_castSucc]
      simp [e0, c]
    have hidx_split : jetIdx e = jetIdx e0 + (D + 1) * c := by
      unfold jetIdx
      rw [Fin.sum_univ_castSucc]
      simp [e0, c]
    constructor
    · rintro ⟨c', hc', e', he', rfl⟩
      have hrec := (mem_boxExpFinset_iff D (B - c') (J - (D + 1) * c') e').mp he'
      have hcB : c' ≤ B := by omega
      have hcJ : (D + 1) * c' ≤ J := by
        have hle : c' ≤ J / (D + 1) := by omega
        exact (Nat.mul_le_mul_left (D + 1) hle).trans (Nat.mul_div_le J (D + 1))
      have hgs : grade (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (D + 1) => e' i) c')) =
          grade e' + c' := by
        unfold grade; rw [Fin.sum_univ_castSucc]; simp
      have his : jetIdx (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (D + 1) => e' i) c')) =
          jetIdx e' + (D + 1) * c' := by
        unfold jetIdx; rw [Fin.sum_univ_castSucc]; simp
      rw [hgs, his]
      omega
    · rintro ⟨hB, hJ⟩
      have hcB : c ≤ B := by omega
      have hcJ : (D + 1) * c ≤ J := by omega
      have hcdiv : c ≤ J / (D + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos D)]
        simpa [Nat.mul_comm] using hcJ
      refine ⟨c, by omega, e0, ?_, ?_⟩
      · exact (mem_boxExpFinset_iff D (B - c) (J - (D + 1) * c) e0).mpr ⟨by omega, by omega⟩
      · ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [c]
        · intro j; simp [e0]

/-- Domain exponents in the `(s, k)` Euler block (where `g = k - J`):
`grade e = s ∧ J - k ≤ jetIdx e ∧ jetIdx e ≤ J`. -/
noncomputable def blockDomExp (D J s k : ℕ) : Finset (Fin (D + 1) →₀ ℕ) :=
  (boxExpFinset D s J).filter fun e => grade e = s ∧ J - k ≤ jetIdx e

/-- Target exponents in the `(s, k)` Euler block (where `g = k - J`):
`grade e' = s ∧ J - k ≤ jetIdx e' ∧ jetIdx e' + (D + 1) * e' 0 + k < m + J`. -/
noncomputable def blockTargExp (D m J s k : ℕ) : Finset (Fin (D + 1) →₀ ℕ) :=
  (boxExpFinset D s (m + J)).filter fun e' =>
    grade e' = s ∧ J - k ≤ jetIdx e' ∧ jetIdx e' + (D + 1) * e' 0 + k < m + J

/-- Zero-receipt symbolic `(s, k)` block rank bound `min(dom, targ)`. -/
noncomputable def blockB0 (D m J s k : ℕ) : ℕ :=
  min (blockDomExp D J s k).card (blockTargExp D m J s k).card

/-- Zero-receipt symbolic per-node rank bound `B0(D, m, B, J)`. -/
noncomputable def B0 (D m B J : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s), blockB0 D m J s k

theorem mem_blockDomExp {D J s k : ℕ} {e : Fin (D + 1) →₀ ℕ} :
    e ∈ blockDomExp D J s k ↔ grade e = s ∧ J - k ≤ jetIdx e ∧ jetIdx e ≤ J := by
  simp only [blockDomExp, Finset.mem_filter, mem_boxExpFinset_iff]
  constructor
  · rintro ⟨⟨_, hJ⟩, hs, hlo⟩; exact ⟨hs, hlo, hJ⟩
  · rintro ⟨hs, hlo, hJ⟩; exact ⟨⟨hs.le, hJ⟩, hs, hlo⟩

theorem mem_blockTargExp {D m J s k : ℕ} {e' : Fin (D + 1) →₀ ℕ} :
    e' ∈ blockTargExp D m J s k ↔
      grade e' = s ∧ J - k ≤ jetIdx e' ∧ jetIdx e' + (D + 1) * e' 0 + k < m + J := by
  simp only [blockTargExp, Finset.mem_filter, mem_boxExpFinset_iff]
  constructor
  · rintro ⟨_, hs, hlo, hlt⟩; exact ⟨hs, hlo, hlt⟩
  · rintro ⟨hs, hlo, hlt⟩; exact ⟨⟨hs.le, by omega⟩, hs, hlo, hlt⟩

/-! ### 6. Proof of the Zero-Receipt Symbolic Rank Bound (`localContact_finrank_le_B0`) -/

private theorem finrank_span_image_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {α : Type*} (S : Finset α) (f : α → V) :
    Module.finrank K (Submodule.span K (f '' (S : Set α))) ≤ S.card := by
  classical
  let g : (S → K) →ₗ[K] V := Fintype.linearCombination K (fun x : S => f x.1)
  have hle : Submodule.span K (f '' (S : Set α)) ≤ LinearMap.range g := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨fun x : S => if x = ⟨a, ha⟩ then (1 : K) else 0, ?_⟩
    rw [Fintype.linearCombination_apply]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd (Finset.mem_univ _) h
  have : Module.Finite K (LinearMap.range g) := Module.Finite.range g
  have h1 : Module.finrank K (Submodule.span K (f '' (S : Set α))) ≤
      Module.finrank K (LinearMap.range g) := Submodule.finrank_mono hle
  have h2 : Module.finrank K (LinearMap.range g) ≤ Module.finrank K (S → K) :=
    LinearMap.finrank_range_le g
  rw [Module.finrank_pi, Fintype.card_coe] at h2
  exact h1.trans h2

private theorem finrank_biSup_le_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} (S : Finset ι) (W : ι → Submodule K V)
    (hfin : ∀ i ∈ S, Module.Finite K (W i)) :
    Module.Finite K (⨆ i ∈ S, W i : Submodule K V) ∧
      Module.finrank K (⨆ i ∈ S, W i : Submodule K V) ≤ ∑ i ∈ S, Module.finrank K (W i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i : Submodule K V) = ⊥ := by simp
    rw [hbot, Finset.sum_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a S ha ih =>
    have hfin_a : Module.Finite K (W a) := hfin a (Finset.mem_insert_self a S)
    have hfin_S : ∀ i ∈ S, Module.Finite K (W i) := fun i hi =>
      hfin i (Finset.mem_insert_of_mem hi)
    obtain ⟨hfin_sup, hle_sup⟩ := ih hfin_S
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have : Module.Finite K (W a) := hfin_a
    have : Module.Finite K (⨆ i ∈ S, W i : Submodule K V) := hfin_sup
    have : Module.Finite K (W a ⊔ ⨆ i ∈ S, W i : Submodule K V) := Submodule.finite_sup _ _
    refine ⟨inferInstance, ?_⟩
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ S, W i)
    omega

/-- Monomial basis element `T^u * Y^e` in `JetPoly D K`. -/
noncomputable def jetMon {D : ℕ} (K : Type*) [Field K] (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    JetPoly D K :=
  MvPolynomial.monomial e (Polynomial.monomial u (1 : K))

/-- Euler-block domain subspace for `(s, k)`: spanned by `T^(jetIdx e + k - J) * Y^e`
over `e ∈ blockDomExp D J s k`. -/
noncomputable def BlockDomSub (D J s k : ℕ) (K : Type*) [Field K] : Submodule K (JetPoly D K) :=
  Submodule.span K
    ((fun e : Fin (D + 1) →₀ ℕ => jetMon K e (jetIdx e + k - J)) '' (blockDomExp D J s k : Set _))

/-- Euler-block target subspace for `(s, k)`: spanned by `T^(jetIdx e' + k - J) * Y^{e'}`
over `e' ∈ blockTargExp D m J s k`. -/
noncomputable def BlockTargSub (D m J s k : ℕ) (K : Type*) [Field K] : Submodule K (JetPoly D K) :=
  Submodule.span K
    ((fun e' : Fin (D + 1) →₀ ℕ => jetMon K e' (jetIdx e' + k - J)) '' (blockTargExp D m J s k : Set _))

private theorem decomp_jetMon {D : ℕ} {K : Type*} [Field K] (Q : JetPoly D K) :
    Q = ∑ e ∈ Q.support, ∑ u ∈ (Q.coeff e).support, (jetCoeff Q e u) • jetMon K e u := by
  conv_lhs => rw [Q.as_sum]
  apply Finset.sum_congr rfl
  intro e _
  conv_lhs => rw [(Q.coeff e).as_sum_support]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  unfold jetMon jetCoeff
  ext d
  rw [smul_eq_CC_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with hde
  · rw [Polynomial.C_mul_monomial, mul_one]
  · simp

private theorem originContact_maps_block {D m J s k : ℕ} {K : Type*} [Field K]
    {e : Fin (D + 1) →₀ ℕ} (he : e ∈ blockDomExp D J s k) :
    originContact D m K (jetMon K e (jetIdx e + k - J)) ∈ BlockTargSub D m J s k K := by
  classical
  obtain ⟨hs, hlo, hJ⟩ := mem_blockDomExp.mp he
  let Q : JetPoly D K := originContact D m K (jetMon K e (jetIdx e + k - J))
  change Q ∈ BlockTargSub D m J s k K
  rw [decomp_jetMon Q]
  apply Submodule.sum_mem
  intro e' _
  apply Submodule.sum_mem
  intro u' hu'
  apply Submodule.smul_mem
  have hne : jetCoeff Q e' u' ≠ 0 := Polynomial.mem_support_iff.mp hu'
  have htrunc := jetCoeff_truncContact (D := D) (m := m)
    (backShiftMap D K (jetMon K e (jetIdx e + k - J))) e' u'
  change jetCoeff Q e' u' = _ at htrunc
  have hlt : u' + (D + 1) * e' 0 < m := by
    by_contra hge
    rw [ite_eq_right hge] at htrunc
    exact hne htrunc
  rw [ite_eq_left hlt] at htrunc
  have hne_bs : jetCoeff (backShiftMap D K (jetMon K e (jetIdx e + k - J))) e' u' ≠ 0 := by
    rw [← htrunc]; exact hne
  obtain ⟨hgrade', hEuler', hidx_le⟩ :=
    backShiftMap_monomial_support e (jetIdx e + k - J) (1 : K) e' u' hne_bs
  have hu'_eq : u' = jetIdx e' + k - J := by omega
  have he'_mem : e' ∈ blockTargExp D m J s k := by
    rw [mem_blockTargExp]
    refine ⟨hgrade'.trans hs, by omega, by omega⟩
  rw [hu'_eq]
  exact Submodule.subset_span ⟨e', he'_mem, rfl⟩

private theorem originContact_monomial_mem_iSup {D m B J : ℕ} {K : Type*} [Field K]
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) (hB : grade e ≤ B) (hJ : jetIdx e ≤ J) :
    originContact D m K (jetMon K e u) ∈
      (⨆ s ∈ Finset.range (B + 1),
        ⨆ k ∈ Finset.range (m + J - s),
          LinearMap.range ((originContact D m K).domRestrict (BlockDomSub D J s k K)) :
        Submodule K (JetPoly D K)) := by
  classical
  let s := grade e
  let k := u + J - jetIdx e
  by_cases hk : k < m + J - s
  · have hu : u = jetIdx e + k - J := by omega
    have he_dom : e ∈ blockDomExp D J s k := by
      rw [mem_blockDomExp]
      exact ⟨rfl, by omega, hJ⟩
    have hmem_dom : jetMon K e u ∈ BlockDomSub D J s k K := by
      rw [hu]
      exact Submodule.subset_span ⟨e, he_dom, rfl⟩
    have hmem_range : originContact D m K (jetMon K e u) ∈
        LinearMap.range ((originContact D m K).domRestrict (BlockDomSub D J s k K)) :=
      ⟨⟨jetMon K e u, hmem_dom⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem s ?_
    refine Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hB)) ?_
    refine Submodule.mem_iSup_of_mem k ?_
    exact Submodule.mem_iSup_of_mem (Finset.mem_range.mpr hk) hmem_range
  · have hzero : originContact D m K (jetMon K e u) = 0 := by
      ext e' u'
      change jetCoeff (originContact D m K (jetMon K e u)) e' u' = 0
      rw [originContact_apply, jetCoeff_truncContact]
      split_ifs with hlt
      · by_contra hne
        obtain ⟨hgrade', hEuler', _⟩ := backShiftMap_monomial_support e u (1 : K) e' u' hne
        have hg1 : grade e' = e' 0 + jdiff e' := grade_eq_add_jdiff e'
        have hjd : jdiff e' ≤ jetIdx e' := jdiff_le_jetIdx e'
        have hge : m ≤ u' + (D + 1) * e' 0 := by
          have h1 : (D + 1) * e' 0 ≥ e' 0 := Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
          omega
        omega
      · rfl
    rw [hzero]
    exact Submodule.zero_mem _

/-- **Zero-Receipt Symbolic Per-Node Rank Theorem (`localContact_finrank_le_B0`):**
For ANY order `D`, multiplicity `m`, bounds `B, J`, field `K`, node `(x, r)`, and any
`K`-subspace `M ≤ BoxSpace D B J K`, the rank of the local contact map
restricted to `M` is at most `B0 D m B J`. -/
theorem localContact_finrank_le_B0 (D m B J : ℕ) {K : Type*} [Field K] (x r : K)
    (M : Submodule K (JetPoly D K)) (hM : M ≤ BoxSpace D B J K) :
    Module.finrank K (LinearMap.range ((localContact D m x r).domRestrict M)) ≤ B0 D m B J := by
  classical
  let Rsub (s k : ℕ) : Submodule K (JetPoly D K) :=
    LinearMap.range ((originContact D m K).domRestrict (BlockDomSub D J s k K))
  let Big : Submodule K (JetPoly D K) :=
    ⨆ s ∈ Finset.range (B + 1), ⨆ k ∈ Finset.range (m + J - s), Rsub s k
  have hblock (s k : ℕ) :
      Module.Finite K (Rsub s k) ∧ Module.finrank K (Rsub s k) ≤ blockB0 D m J s k := by
    have : Module.Finite K (BlockDomSub D J s k K) :=
      Module.Finite.span_of_finite K ((blockDomExp D J s k).finite_toSet.image _)
    have : Module.Finite K (BlockTargSub D m J s k K) :=
      Module.Finite.span_of_finite K ((blockTargExp D m J s k).finite_toSet.image _)
    have hfinR : Module.Finite K (Rsub s k) := Module.Finite.range _
    have hle_dom : Module.finrank K (Rsub s k) ≤ (blockDomExp D J s k).card :=
      (LinearMap.finrank_range_le _).trans (finrank_span_image_le (blockDomExp D J s k) _)
    have hsub_targ : Rsub s k ≤ BlockTargSub D m J s k K := by
      rintro _ ⟨⟨P, hP⟩, rfl⟩
      refine Submodule.span_induction (p := fun Q _ => originContact D m K Q ∈ BlockTargSub D m J s k K)
        ?_ ?_ ?_ ?_ hP
      · rintro _ ⟨e, he, rfl⟩
        exact originContact_maps_block he
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
    have hle_targ : Module.finrank K (Rsub s k) ≤ (blockTargExp D m J s k).card :=
      (Submodule.finrank_mono hsub_targ).trans (finrank_span_image_le (blockTargExp D m J s k) _)
    exact ⟨hfinR, le_min hle_dom hle_targ⟩
  have hBig_fin_le : Module.Finite K Big ∧ Module.finrank K Big ≤ B0 D m B J := by
    let Inner (s : ℕ) : Submodule K (JetPoly D K) :=
      ⨆ k ∈ Finset.range (m + J - s), Rsub s k
    have hinner (s : ℕ) (_ : s ∈ Finset.range (B + 1)) :
        Module.Finite K (Inner s) ∧
        Module.finrank K (Inner s) ≤ ∑ k ∈ Finset.range (m + J - s), blockB0 D m J s k := by
      obtain ⟨hf, hle⟩ := finrank_biSup_le_sum (Finset.range (m + J - s)) (Rsub s)
        (fun k _ => (hblock s k).1)
      exact ⟨hf, hle.trans (Finset.sum_le_sum fun k _ => (hblock s k).2)⟩
    obtain ⟨hf, hle⟩ := finrank_biSup_le_sum (Finset.range (B + 1)) Inner
      (fun s hs => (hinner s hs).1)
    exact ⟨hf, hle.trans (Finset.sum_le_sum fun s hs => (hinner s hs).2)⟩
  have hrange_le : LinearMap.range ((localContact D m x r).domRestrict M) ≤ Big := by
    rintro _ ⟨⟨P, hPM⟩, rfl⟩
    have hPbox : P ∈ BoxSpace D B J K := hM hPM
    have hQbox : rawShift D x r P ∈ BoxSpace D B J K := rawShift_mem_box x r hPbox
    let Q := rawShift D x r P
    change localContact D m x r P ∈ Big
    rw [localContact_apply]
    change originContact D m K Q ∈ Big
    rw [decomp_jetMon Q, map_sum]
    apply Submodule.sum_mem
    intro e he
    rw [map_sum]
    apply Submodule.sum_mem
    intro u _
    rw [map_smul]
    apply Submodule.smul_mem
    have hb := hQbox e he
    exact originContact_monomial_mem_iSup e u hb.1 hb.2
  have : Module.Finite K Big := hBig_fin_le.1
  exact (Submodule.finrank_mono hrange_le).trans hBig_fin_le.2

/-! ### 7. Exact Closed-Form Pure-Kernel Evaluators for `D = 2, 3, 4` -/

/-- Exact `D = 2` prefix count: `#{ (e₁, e₂) : e₁ + e₂ = jd ∧ e₁ + 2 e₂ ≤ hi }`. -/
def pref2 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0 else min hi (2 * jd) + 1 - jd

/-- Exact `D = 3` prefix count: `#{ (e₁, e₂, e₃) : e₁ + e₂ + e₃ = jd ∧ e₁ + 2 e₂ + 3 e₃ ≤ hi }`. -/
def pref3 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0
  else
    let R := min (hi - jd) (2 * jd)
    ((R + 2) * (R + 2)) / 4 - (R - jd) * (R - jd + 1) / 2

/-- Exact `D = 4` prefix count via `pref3` sum over `e₄`. -/
def pref4 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0
  else
    ∑ e4 ∈ Finset.range (min jd ((hi - jd) / 3) + 1), pref3 (jd - e4) (hi - 4 * e4)

/-- Strict prefix count `pref(jd, lo - 1)` with `0` at `lo = 0`. -/
def prefLt (pf : ℕ → ℕ → ℕ) (jd lo : ℕ) : ℕ :=
  if lo = 0 then 0 else pf jd (lo - 1)

/-- Generic fast `B0` evaluator parameterized by an exact prefix counter `pf`. -/
def B0OfPref (D : ℕ) (pf : ℕ → ℕ → ℕ) (m B J : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (B + 1),
    ∑ k ∈ Finset.range (m + J - s),
      let lo := J - k
      let hiBase := m + J - 1 - k
      let dom := ∑ jd ∈ Finset.range (s + 1), (pf jd J - prefLt pf jd lo)
      let targ :=
        ∑ a0 ∈ Finset.range (min s ((hiBase - lo) / (D + 1)) + 1),
          (pf (s - a0) (hiBase - (D + 1) * a0) - prefLt pf (s - a0) lo)
      min dom targ

/-- Tail-free balanced binary-splitting range sum for fast pure-kernel `ℕ` evaluation. -/
def sumPow2 (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2 f a d + sumPow2 f (a + 2 ^ d) d

theorem sumPow2_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2 f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2]
  | succ d ih =>
    intro a
    rw [sumPow2, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_assoc]

/-- Structural-recursion range sum matching `Finset.sum (Finset.range n)` without list overhead. -/
def sumRangeFast (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeFast f n + f n

theorem sumRangeFast_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeFast f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeFast, ih, Finset.sum_range_succ]

/-- Exact set of tail exponents `(e_1, ..., e_D)` with `sum = jd` and `idx ≤ hi`. -/
noncomputable def tailPrefixFinset (D jd hi : ℕ) : Finset (Fin (D + 1) →₀ ℕ) :=
  (boxExpFinset D jd hi).filter fun e => e 0 = 0 ∧ grade e = jd

theorem mem_tailPrefixFinset {D jd hi : ℕ} {e : Fin (D + 1) →₀ ℕ} :
    e ∈ tailPrefixFinset D jd hi ↔ e 0 = 0 ∧ grade e = jd ∧ jetIdx e ≤ hi := by
  simp only [tailPrefixFinset, Finset.mem_filter, mem_boxExpFinset_iff]
  constructor
  · rintro ⟨⟨_, hhi⟩, h0, hg⟩; exact ⟨h0, hg, hhi⟩
  · rintro ⟨h0, hg, hhi⟩; exact ⟨⟨hg.le, hhi⟩, h0, hg⟩

private theorem card_tailPrefix_diff (D jd lo hi : ℕ) (hle : lo ≤ hi) :
    ((boxExpFinset D jd hi).filter fun e => e 0 = 0 ∧ grade e = jd ∧ lo ≤ jetIdx e).card =
      (tailPrefixFinset D jd hi).card -
        (if lo = 0 then 0 else (tailPrefixFinset D jd (lo - 1)).card) := by
  by_cases h0 : lo = 0
  · subst h0
    simp only [Nat.zero_le, and_true, ↓reduceIte, Nat.sub_zero, tailPrefixFinset]
  · rw [ite_eq_right h0]
    let A := (boxExpFinset D jd hi).filter fun e => e 0 = 0 ∧ grade e = jd ∧ lo ≤ jetIdx e
    let B := tailPrefixFinset D jd (lo - 1)
    let U := tailPrefixFinset D jd hi
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e hA hB
      simp only [A, Finset.mem_filter] at hA
      rw [mem_tailPrefixFinset] at hB
      omega
    have hunion : A ∪ B = U := by
      ext e
      simp only [A, B, U, Finset.mem_union, Finset.mem_filter, mem_tailPrefixFinset,
        mem_boxExpFinset_iff]
      constructor
      · rintro (⟨⟨_, hhi⟩, hz, hg, _⟩ | ⟨hz, hg, hlo⟩)
        · exact ⟨hz, hg, hhi⟩
        · exact ⟨hz, hg, by omega⟩
      · rintro ⟨hz, hg, hhi⟩
        by_cases h : lo ≤ jetIdx e
        · exact Or.inl ⟨⟨hg.le, hhi⟩, hz, hg, h⟩
        · exact Or.inr ⟨hz, hg, by omega⟩
    have hcard : A.card + B.card = U.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    change A.card = U.card - B.card
    omega

/-- Splitting any `(grade = s)` exponent slice by `a0 = e 0` reduces `blockDomExp.card`
and `blockTargExp.card` directly to `tailPrefixFinset.card`. -/
theorem B0_eq_B0OfPref {D : ℕ} {pf : ℕ → ℕ → ℕ}
    (hpf : ∀ jd hi, (tailPrefixFinset D jd hi).card = pf jd hi)
    (m B J : ℕ) :
    B0 D m B J = B0OfPref D pf m B J := by
  unfold B0 B0OfPref
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro k hk
  have hk_lt : k < m + J - s := Finset.mem_range.mp hk
  unfold blockB0
  have hdom :
      (blockDomExp D J s k).card =
        ∑ jd ∈ Finset.range (s + 1), (pf jd J - prefLt pf jd (J - k)) := by
    have hpart :
        blockDomExp D J s k =
          (Finset.range (s + 1)).biUnion fun jd =>
            ((boxExpFinset D jd J).filter fun e => e 0 = 0 ∧ grade e = jd ∧ J - k ≤ jetIdx e).image
              (fun e => e + Finsupp.single 0 (s - jd)) := by
      ext e
      simp only [mem_blockDomExp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_filter, mem_boxExpFinset_iff]
      constructor
      · rintro ⟨hs, hlo, hJ⟩
        let e_t : Fin (D + 1) →₀ ℕ := e - Finsupp.single 0 (e 0)
        have he0 : e 0 ≤ s := by rw [← hs, grade_eq_add_jdiff]; omega
        have het0 : e_t 0 = 0 := by simp [e_t]
        have het_add : e_t + Finsupp.single 0 (e 0) = e := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp [e_t]
          · simp [e_t, Finsupp.single_eq_of_ne hi]
        have hgt : grade e_t = s - e 0 := by
          have := congrArg grade het_add
          rw [grade_add, grade_single, hs] at this
          omega
        have hjt : jetIdx e_t = jetIdx e := by
          have := congrArg jetIdx het_add
          rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at this
          exact this
        refine ⟨s - e 0, by omega, e_t, ⟨⟨hgt.le, by rw [hjt]; exact hJ⟩, het0, hgt, by rw [hjt]; exact hlo⟩, ?_⟩
        have hsub : s - (s - e 0) = e 0 := by omega
        rw [hsub, het_add]
      · rintro ⟨jd, hjd, e_t, ⟨⟨_, hJ⟩, het0, hgt, hlo⟩, rfl⟩
        rw [grade_add, grade_single, hgt, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero]
        exact ⟨by omega, hlo, hJ⟩
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro jd _
      rw [Finset.card_image_of_injective]
      · rw [card_tailPrefix_diff D jd (J - k) J (Nat.sub_le J k), hpf jd J]
        unfold prefLt
        split_ifs with hz
        · rfl
        · rw [hpf jd (J - k - 1)]
      · intro a b hab
        exact add_right_cancel hab
    · intro jd1 h1m jd2 h2m hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨e1, ⟨_, h10, _, _⟩, rfl⟩ := h1
      obtain ⟨e2, ⟨_, h20, _, _⟩, heq⟩ := h2
      have h0 := congrArg (fun f : Fin (D + 1) →₀ ℕ => f 0) heq
      simp only [Finsupp.coe_add, Pi.add_apply, h10, h20, zero_add, Finsupp.single_eq_same] at h0
      have hle1 : jd1 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1m)
      have hle2 : jd2 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2m)
      omega
  have htarg :
      (blockTargExp D m J s k).card =
        ∑ a0 ∈ Finset.range (min s ((m + J - 1 - k - (J - k)) / (D + 1)) + 1),
          (pf (s - a0) (m + J - 1 - k - (D + 1) * a0) - prefLt pf (s - a0) (J - k)) := by
    by_cases hm0 : m = 0
    · subst hm0
      have hempty : blockTargExp D 0 J s k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_blockTargExp] at he
        omega
      rw [hempty, Finset.card_empty]
      symm
      apply Finset.sum_eq_zero
      intro a0 _
      have hlo_pos : 1 ≤ J - k := by omega
      have hhi_le : 0 + J - 1 - k - (D + 1) * a0 ≤ J - k - 1 := by omega
      have hle_pf : pf (s - a0) (0 + J - 1 - k - (D + 1) * a0) ≤ prefLt pf (s - a0) (J - k) := by
        unfold prefLt
        rw [ite_eq_right (by omega : J - k ≠ 0), ← hpf, ← hpf]
        apply Finset.card_le_card
        intro e he
        rw [mem_tailPrefixFinset] at he ⊢
        exact ⟨he.1, he.2.1, he.2.2.trans hhi_le⟩
      omega
    · have hhi_ge : J - k ≤ m + J - 1 - k := by omega
      have hpart :
          blockTargExp D m J s k =
            (Finset.range (min s ((m + J - 1 - k - (J - k)) / (D + 1)) + 1)).biUnion fun a0 =>
              ((boxExpFinset D (s - a0) (m + J - 1 - k - (D + 1) * a0)).filter
                fun e => e 0 = 0 ∧ grade e = s - a0 ∧ J - k ≤ jetIdx e).image
                (fun e => e + Finsupp.single 0 a0) := by
        ext e
        simp only [mem_blockTargExp, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_filter, mem_boxExpFinset_iff]
        constructor
        · rintro ⟨hs, hlo, hlt⟩
          let e_t : Fin (D + 1) →₀ ℕ := e - Finsupp.single 0 (e 0)
          have he0_s : e 0 ≤ s := by rw [← hs, grade_eq_add_jdiff]; omega
          have he0_div : e 0 ≤ (m + J - 1 - k - (J - k)) / (D + 1) := by
            rw [Nat.le_div_iff_mul_le (Nat.succ_pos D)]
            have hmul_le : (D + 1) * e 0 ≤ m + J - 1 - k - (J - k) := by omega
            simpa [Nat.mul_comm] using hmul_le
          have het0 : e_t 0 = 0 := by simp [e_t]
          have het_add : e_t + Finsupp.single 0 (e 0) = e := by
            ext i
            by_cases hi : i = 0
            · subst hi; simp [e_t]
            · simp [e_t, Finsupp.single_eq_of_ne hi]
          have hgt : grade e_t = s - e 0 := by
            have := congrArg grade het_add
            rw [grade_add, grade_single, hs] at this
            omega
          have hjt : jetIdx e_t = jetIdx e := by
            have := congrArg jetIdx het_add
            rw [jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero] at this
            exact this
          refine ⟨e 0, by omega, e_t, ⟨⟨hgt.le, by rw [hjt]; omega⟩, het0, hgt, by rw [hjt]; exact hlo⟩, het_add⟩
        · rintro ⟨a0, ha0, e_t, ⟨⟨_, hhi⟩, het0, hgt, hlo⟩, rfl⟩
          have ha0_s : a0 ≤ s := by omega
          have ha0_mul : (D + 1) * a0 ≤ m + J - 1 - k - (J - k) := by
            have h1 : a0 ≤ (m + J - 1 - k - (J - k)) / (D + 1) := by omega
            exact (Nat.mul_le_mul_left (D + 1) h1).trans (Nat.mul_div_le _ (D + 1))
          rw [grade_add, grade_single, hgt, jetIdx_add, jetIdx_single, Fin.val_zero, zero_mul, add_zero]
          have he0_eq : (e_t + Finsupp.single 0 a0 : Fin (D + 1) →₀ ℕ) 0 = a0 := by simp [het0]
          rw [he0_eq]
          exact ⟨by omega, hlo, by omega⟩
      rw [hpart, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro a0 ha0
        have ha0_mul : (D + 1) * a0 ≤ m + J - 1 - k - (J - k) := by
          have h1 : a0 ≤ (m + J - 1 - k - (J - k)) / (D + 1) := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0); omega
          exact (Nat.mul_le_mul_left (D + 1) h1).trans (Nat.mul_div_le _ (D + 1))
        rw [Finset.card_image_of_injective]
        · rw [card_tailPrefix_diff D (s - a0) (J - k) (m + J - 1 - k - (D + 1) * a0) (by omega),
            hpf (s - a0) (m + J - 1 - k - (D + 1) * a0)]
          unfold prefLt
          split_ifs with hz
          · rfl
          · rw [hpf (s - a0) (J - k - 1)]
        · intro a b hab; exact add_right_cancel hab
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_image, Finset.mem_filter] at h1 h2
        obtain ⟨e1, ⟨_, h10, _, _⟩, rfl⟩ := h1
        obtain ⟨e2, ⟨_, h20, _, _⟩, heq⟩ := h2
        have h0 := congrArg (fun f : Fin (D + 1) →₀ ℕ => f 0) heq
        simp only [Finsupp.coe_add, Pi.add_apply, h10, h20, zero_add, Finsupp.single_eq_same] at h0
        exact hne h0.symm
  rw [hdom, htarg]

/-! ### 8. Exact `tailPrefixFinset.card = pref2 / pref3 / pref4` Proofs -/

theorem card_tailPrefix_2 (jd hi : ℕ) : (tailPrefixFinset 2 jd hi).card = pref2 jd hi := by
  unfold pref2
  by_cases hlt : hi < jd
  · rw [ite_eq_left hlt]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_tailPrefixFinset] at he
    have := jdiff_le_jetIdx e
    rw [grade_eq_add_jdiff, he.1, zero_add] at he
    omega
  · rw [ite_eq_right hlt]
    let S := Finset.range (min hi (2 * jd) + 1 - jd)
    have hbij : tailPrefixFinset 2 jd hi =
        S.image (fun e2 => Finsupp.equivFunOnFinite.symm ![0, jd - e2, e2]) := by
      ext e
      simp only [mem_tailPrefixFinset, Finset.mem_image, S, Finset.mem_range]
      constructor
      · rintro ⟨h0, hg, hhi⟩
        have hg' : e 0 + e 1 + e 2 = jd := by
          simpa [grade, Fin.sum_univ_three, add_assoc] using hg
        have hi' : e 1 + 2 * e 2 ≤ hi := by
          simpa [jetIdx, Fin.sum_univ_three] using hhi
        refine ⟨e 2, by omega, ?_⟩
        ext i; fin_cases i <;> simp <;> omega
      · rintro ⟨e2, he2, rfl⟩
        refine ⟨by simp, ?_, ?_⟩
        · simp [grade, Fin.sum_univ_three]; omega
        · simp [jetIdx, Fin.sum_univ_three]; omega
    rw [hbij, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) hab

private theorem sum_half_succ (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), (r / 2 + 1) = ((R + 2) * (R + 2)) / 4 := by
  induction R with
  | zero => decide
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd R with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 2) * (k + k + 2) / 4 = (k + 1) * (k + 1) := by
        have : (k + k + 2) * (k + k + 2) = 4 * ((k + 1) * (k + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      have h2 : (k + k + 1 + 2) * (k + k + 1 + 2) / 4 = (k + 1) * (k + 2) := by
        have : (k + k + 1 + 2) * (k + k + 1 + 2) = 4 * ((k + 1) * (k + 2)) + 1 := by ring
        rw [this]
        omega
      have h3 : (k + k + 1) / 2 = k := by omega
      rw [h1, h2, h3]
      ring
    · have h1 : (2 * k + 1 + 2) * (2 * k + 1 + 2) / 4 = (k + 1) * (k + 2) := by
        have : (2 * k + 1 + 2) * (2 * k + 1 + 2) = 4 * ((k + 1) * (k + 2)) + 1 := by ring
        rw [this]
        omega
      have h2 : (2 * k + 1 + 1 + 2) * (2 * k + 1 + 1 + 2) / 4 = (k + 2) * (k + 2) := by
        have : (2 * k + 1 + 1 + 2) * (2 * k + 1 + 1 + 2) = 4 * ((k + 2) * (k + 2)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h3]
      ring

private theorem sum_sub_range (R jd : ℕ) :
    ∑ r ∈ Finset.range (R + 1), (r - jd) = (R - jd) * (R - jd + 1) / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : R < jd
    · simp [Nat.sub_eq_zero_of_le (by omega : R ≤ jd),
        Nat.sub_eq_zero_of_le (by omega : R + 1 ≤ jd)]
    · let t := R - jd
      have ht : R + 1 - jd = t + 1 := by omega
      change t * (t + 1) / 2 + (R + 1 - jd) = (R + 1 - jd) * (R + 1 - jd + 1) / 2
      rw [ht]
      have hd1 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
      have hd2 : 2 ∣ (t + 1) * (t + 1 + 1) := (Nat.even_mul_succ_self (t + 1)).two_dvd
      have heq : 2 * (t * (t + 1) / 2 + (t + 1)) = 2 * ((t + 1) * (t + 1 + 1) / 2) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        ring
      omega

theorem card_tailPrefix_3 (jd hi : ℕ) : (tailPrefixFinset 3 jd hi).card = pref3 jd hi := by
  unfold pref3
  by_cases hlt : hi < jd
  · rw [ite_eq_left hlt]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_tailPrefixFinset] at he
    have := jdiff_le_jetIdx e
    rw [grade_eq_add_jdiff, he.1, zero_add] at he
    omega
  · rw [ite_eq_right hlt]
    dsimp only
    let R := min (hi - jd) (2 * jd)
    have hR1 : R ≤ hi - jd := min_le_left _ _
    have hR2 : R ≤ 2 * jd := min_le_right _ _
    have hpart :
        tailPrefixFinset 3 jd hi =
          (Finset.range (R + 1)).biUnion fun r =>
            (Finset.range (r / 2 + 1 - (r - jd))).image fun t =>
              let e3 := (r - jd) + t
              Finsupp.equivFunOnFinite.symm ![0, jd + e3 - r, r - 2 * e3, e3] := by
      ext e
      simp only [mem_tailPrefixFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨h0, hg, hhi⟩
        have hg' : e 0 + e 1 + e 2 + e 3 = jd := by
          simpa [grade, Fin.sum_univ_four, add_assoc] using hg
        have hi' : e 1 + 2 * e 2 + 3 * e 3 ≤ hi := by
          simpa [jetIdx, Fin.sum_univ_four, add_assoc] using hhi
        let r := e 2 + 2 * e 3
        have hr_le : r ≤ R := by dsimp only [R, r]; omega
        have he3_lo : r - jd ≤ e 3 := by dsimp only [r]; omega
        have he3_hi : e 3 ≤ r / 2 := by dsimp only [r]; omega
        refine ⟨r, by omega, e 3 - (r - jd), by omega, ?_⟩
        ext i; fin_cases i <;> simp [r] <;> omega
      · rintro ⟨r, hr, t, ht, rfl⟩
        have hrR : r ≤ R := Nat.lt_succ_iff.mp hr
        have hr1 : r ≤ hi - jd := hrR.trans hR1
        have hr2 : r ≤ 2 * jd := hrR.trans hR2
        have he3_le : (r - jd) + t ≤ r / 2 := by omega
        have h2e3 : 2 * ((r - jd) + t) ≤ r := by omega
        refine ⟨by simp, ?_, ?_⟩
        · simp [grade, Fin.sum_univ_four]; omega
        · simp [jetIdx, Fin.sum_univ_four]; omega
    rw [hpart, Finset.card_biUnion]
    · have hsum_eq :
          (∑ r ∈ Finset.range (R + 1),
              ((Finset.range (r / 2 + 1 - (r - jd))).image fun t =>
                let e3 := (r - jd) + t
                Finsupp.equivFunOnFinite.symm ![0, jd + e3 - r, r - 2 * e3, e3]).card) =
          ∑ r ∈ Finset.range (R + 1), (r / 2 + 1 - (r - jd)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.card_image_of_injective, Finset.card_range]
        intro a b hab
        have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hab
        simp at h3
        omega
      rw [hsum_eq]
      have hle_each (r : ℕ) (hr : r ∈ Finset.range (R + 1)) : r - jd ≤ r / 2 + 1 := by
        have : r ≤ 2 * jd := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega
        omega
      have hadd :
          (∑ r ∈ Finset.range (R + 1), (r / 2 + 1 - (r - jd))) +
            (∑ r ∈ Finset.range (R + 1), (r - jd)) =
          ∑ r ∈ Finset.range (R + 1), (r / 2 + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        exact Nat.sub_add_cancel (hle_each r hr)
      rw [sum_half_succ R, sum_sub_range R jd] at hadd
      exact Nat.eq_sub_of_add_eq hadd
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨t1, ht1, rfl⟩ := h1
      obtain ⟨t2, ht2, heq⟩ := h2
      have h2' := congrArg (fun f : Fin 4 →₀ ℕ => f 2) heq
      have h3' := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
      simp at h2' h3'
      omega

theorem card_tailPrefix_4 (jd hi : ℕ) : (tailPrefixFinset 4 jd hi).card = pref4 jd hi := by
  unfold pref4
  by_cases hlt : hi < jd
  · rw [ite_eq_left hlt]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_tailPrefixFinset] at he
    have := jdiff_le_jetIdx e
    rw [grade_eq_add_jdiff, he.1, zero_add] at he
    omega
  · rw [ite_eq_right hlt]
    let m4 := min jd ((hi - jd) / 3)
    have hm4_1 : m4 ≤ jd := min_le_left _ _
    have hm4_2 : m4 ≤ (hi - jd) / 3 := min_le_right _ _
    have hpart :
        tailPrefixFinset 4 jd hi =
          (Finset.range (m4 + 1)).biUnion fun e4 =>
            (tailPrefixFinset 3 (jd - e4) (hi - 4 * e4)).image fun e3 =>
              Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 4 => e3 i) e4) := by
      ext e
      simp only [mem_tailPrefixFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨h0, hg, hhi⟩
        have hg' : e 0 + e 1 + e 2 + e 3 + e 4 = jd := by
          simpa [grade, Fin.sum_univ_five, add_assoc] using hg
        have hi' : e 1 + 2 * e 2 + 3 * e 3 + 4 * e 4 ≤ hi := by
          simpa [jetIdx, Fin.sum_univ_five, add_assoc] using hhi
        have he4_div : e 4 ≤ (hi - jd) / 3 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
          omega
        let e3 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => e i.castSucc)
        refine ⟨e 4, by dsimp only [m4]; omega, e3, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · change e (0 : Fin 4).castSucc = 0; exact h0
          · simp [e3, grade, Fin.sum_univ_four]; omega
          · simp [e3, jetIdx, Fin.sum_univ_four]; omega
        · ext i
          refine Fin.lastCases ?_ ?_ i
          · change Fin.snoc (α := fun _ => ℕ) (fun j : Fin 4 => e3 j) (e 4) (Fin.last 4) = e 4
            exact Fin.snoc_last (α := fun _ => ℕ) (e 4) (fun j : Fin 4 => e3 j)
          · intro j; simp [e3]
      · rintro ⟨e4, he4, e3, ⟨h30, h3g, h3hi⟩, rfl⟩
        have he4_le : e4 ≤ jd := by omega
        have h4e4 : 4 * e4 ≤ hi := by
          have h1 : e4 ≤ (hi - jd) / 3 := by omega
          have h2 : 3 * e4 ≤ hi - jd := (Nat.mul_le_mul_left 3 h1).trans (Nat.mul_div_le _ 3)
          omega
        have hlast :
            Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 4 => e3 i) e4) (Fin.last 4) = e4 :=
          Fin.snoc_last (α := fun _ => ℕ) e4 (fun i : Fin 4 => e3 i)
        have hcast (j : Fin 4) :
            Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 4 => e3 i) e4) j.castSucc = e3 j :=
          Fin.snoc_castSucc (α := fun _ => ℕ) e4 (fun i : Fin 4 => e3 i) j
        refine ⟨by simp [h30], ?_, ?_⟩
        · unfold grade
          rw [Fin.sum_univ_castSucc, hlast]
          simp_rw [hcast]
          change grade e3 + e4 = jd
          omega
        · unfold jetIdx
          rw [Fin.sum_univ_castSucc, hlast]
          simp_rw [hcast, Fin.val_castSucc, Fin.val_last]
          change jetIdx e3 + 4 * e4 ≤ hi
          omega
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro e4 _
      rw [Finset.card_image_of_injective, card_tailPrefix_3]
      intro a b hab
      ext i
      have hi_eq := congrArg (fun f : Fin 5 →₀ ℕ => f i.castSucc) hab
      simpa using hi_eq
    · intro a1 _ a2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq⟩ := h2
      have h4 := congrArg (fun f : Fin 5 →₀ ℕ => f (Fin.last 4)) heq
      simp at h4
      exact hne h4.symm

theorem B0_eq_fast2 (m B J : ℕ) : B0 2 m B J = B0OfPref 2 pref2 m B J :=
  B0_eq_B0OfPref card_tailPrefix_2 m B J

theorem B0_eq_fast3 (m B J : ℕ) : B0 3 m B J = B0OfPref 3 pref3 m B J :=
  B0_eq_B0OfPref card_tailPrefix_3 m B J

theorem B0_eq_fast4 (m B J : ℕ) : B0 4 m B J = B0OfPref 4 pref4 m B J :=
  B0_eq_B0OfPref card_tailPrefix_4 m B J

/-! ### 9. Pure-Kernel Verified Fast `B0` Certificates (Zero Hex Receipts, Zero `native_decide`) -/

/-- Fast structural evaluator for `B0OfPref` avoiding `Finset.range` list construction. -/
def B0Fast (D : ℕ) (pf : ℕ → ℕ → ℕ) (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let dom := sumRangeFast (fun jd => pf jd J - prefLt pf jd lo) (s + 1)
          let targ :=
            sumRangeFast
              (fun a0 => pf (s - a0) (hiBase - (D + 1) * a0) - prefLt pf (s - a0) lo)
              (min s ((hiBase - lo) / (D + 1)) + 1)
          min dom targ)
        (m + J - s))
    (B + 1)

theorem B0Fast_eq_B0OfPref (D : ℕ) (pf : ℕ → ℕ → ℕ) (m B J : ℕ) :
    B0Fast D pf m B J = B0OfPref D pf m B J := by
  unfold B0Fast B0OfPref
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp only [sumRangeFast_eq]

/-- `O(1)` closed form for `∑ jd ∈ range (s + 1), pref2 jd hi`. -/
def sumPref2 (s hi : ℕ) : ℕ :=
  let u := min s hi
  let m := min u (hi / 2)
  let s1 := (m + 1) * (m + 2) / 2
  let k := u - m
  let s2 := k * (hi + 1) - k * (2 * m + k + 1) / 2
  s1 + s2

private theorem sumPref2_eq (s hi : ℕ) :
    sumPref2 s hi = ∑ jd ∈ Finset.range (s + 1), pref2 jd hi := by
  induction s with
  | zero =>
    unfold sumPref2 pref2
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold sumPref2 pref2
    dsimp only
    by_cases hhi : hi < s + 1
    · rw [ite_eq_left hhi, add_zero]
      have hmin1 : min (s + 1) hi = hi := min_eq_right (by omega)
      have hmin2 : min s hi = hi := min_eq_right (by omega)
      rw [hmin1, hmin2]
    · rw [ite_eq_right hhi]
      have hmin1 : min (s + 1) hi = s + 1 := min_eq_left (by omega)
      have hmin2 : min s hi = s := min_eq_left (by omega)
      rw [hmin1, hmin2]
      by_cases hhalf : s + 1 ≤ hi / 2
      · have hm1 : min (s + 1) (hi / 2) = s + 1 := min_eq_left hhalf
        have hm2 : min s (hi / 2) = s := min_eq_left (by omega)
        have h2s : min hi (2 * (s + 1)) = 2 * (s + 1) := min_eq_right (by omega)
        rw [hm1, hm2, h2s]
        have hz1 : s + 1 - (s + 1) = 0 := Nat.sub_self _
        have hz2 : s - s = 0 := Nat.sub_self _
        rw [hz1, hz2]
        simp only [zero_mul, Nat.zero_div, Nat.sub_zero, add_zero]
        have hd1 : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
        have hd2 : 2 ∣ (s + 1 + 1) * (s + 1 + 2) := (Nat.even_mul_succ_self (s + 1 + 1)).two_dvd
        have heq : 2 * ((s + 1 + 1) * (s + 1 + 2) / 2) =
            2 * ((s + 1) * (s + 2) / 2 + (2 * (s + 1) + 1 - (s + 1))) := by
          conv_lhs => rw [Nat.mul_div_cancel' hd2]
          conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hd1]
          have hsub : 2 * (s + 1) + 1 - (s + 1) = s + 2 := by omega
          rw [hsub]
          ring
        omega
      · have hm1 : min (s + 1) (hi / 2) = hi / 2 := min_eq_right (by omega)
        have hm2 : min s (hi / 2) = hi / 2 := min_eq_right (by omega)
        have h2s : min hi (2 * (s + 1)) = hi := min_eq_left (by omega)
        rw [hm1, hm2, h2s]
        set m := hi / 2
        set k := s - m
        have hk1 : s + 1 - m = k + 1 := by omega
        change (m + 1) * (m + 2) / 2 +
            ((s + 1 - m) * (hi + 1) - (s + 1 - m) * (2 * m + (s + 1 - m) + 1) / 2) =
          (m + 1) * (m + 2) / 2 +
            (k * (hi + 1) - k * (2 * m + k + 1) / 2) + (hi + 1 - (s + 1))
        rw [hk1]
        conv_rhs => rw [add_assoc]
        congr 1
        have hpar1 : 2 ∣ k * (2 * m + k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (2 * m + (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (m + t + 1), by ring⟩
        have hpar2 : 2 ∣ (k + 1) * (2 * m + (k + 1) + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht]; exact ⟨t * (2 * m + (t + t) + 1), by ring⟩
          · rw [ht]; exact ⟨(2 * t + 1) * (m + t + 1), by ring⟩
        have hstep : (k + 1) * (2 * m + (k + 1) + 1) / 2 =
            k * (2 * m + k + 1) / 2 + (s + 1) := by
          have h2 : 2 * ((k + 1) * (2 * m + (k + 1) + 1) / 2) =
              2 * (k * (2 * m + k + 1) / 2 + (s + 1)) := by
            conv_lhs => rw [Nat.mul_div_cancel' hpar2]
            conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hpar1]
            have hks : k + m = s := by omega
            nlinarith
          omega
        have hle1 : k * (2 * m + k + 1) / 2 ≤ k * (hi + 1) := by
          have : k * (2 * m + k + 1) ≤ 2 * (k * (hi + 1)) := by
            have : 2 * m + k + 1 ≤ 2 * (hi + 1) := by omega
            calc
              k * (2 * m + k + 1) ≤ k * (2 * (hi + 1)) := Nat.mul_le_mul_left k this
              _ = 2 * (k * (hi + 1)) := by ring
          omega
        have hle2 : s + 1 ≤ hi + 1 := by omega
        rw [hstep, Nat.add_mul, one_mul]
        omega

/-- Ultra-fast pure-kernel `D = 2` rank evaluator (`sumPref2` inside `dom`). -/
def B0Fast2 (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let dom := sumPref2 s J - (if lo = 0 then 0 else sumPref2 s (lo - 1))
          let targ :=
            sumRangeFast
              (fun a0 => pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo)
              (min s ((hiBase - lo) / 3) + 1)
          min dom targ)
        (m + J - s))
    (B + 1)

private theorem pref2_mono {jd a b : ℕ} (h : a ≤ b) : pref2 jd a ≤ pref2 jd b := by
  unfold pref2
  split_ifs <;> omega

theorem B0_2_eq_B0Fast2 (m B J : ℕ) : B0 2 m B J = B0Fast2 m B J := by
  rw [B0_eq_fast2, ← B0Fast_eq_B0OfPref]
  unfold B0Fast B0Fast2
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  congr 1
  rw [sumRangeFast_eq, sumPref2_eq]
  by_cases h0 : J - k = 0
  · simp [h0, prefLt]
  · simp only [ite_eq_right h0, prefLt, sumPref2_eq]
    have hle : ∀ jd ∈ Finset.range (s + 1), pref2 jd (J - k - 1) ≤ pref2 jd J := fun jd _ =>
      pref2_mono (by omega)
    have hadd :
        (∑ jd ∈ Finset.range (s + 1), (pref2 jd J - pref2 jd (J - k - 1))) +
          (∑ jd ∈ Finset.range (s + 1), pref2 jd (J - k - 1)) =
        ∑ jd ∈ Finset.range (s + 1), pref2 jd J := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro jd hjd
      exact Nat.sub_add_cancel (hle jd hjd)
    omega

/-- `O(1)` closed form for `∑ a0 ∈ range n, pref2 (s - a0) (hiBase - 3 * a0)` when `n ≤ s + 1`. -/
def sumPref2Diag (s hiBase n : ℕ) : ℕ :=
  if n = 0 ∨ hiBase < s then 0
  else
    let U := min (n - 1) ((hiBase - s) / 2)
    let k1 := if hiBase ≤ 2 * s then 0 else min (U + 1) (hiBase - 2 * s)
    let sum1 := k1 * (s + 1) - k1 * (k1 - 1) / 2
    let k2 := U + 1 - k1
    let sum2 := k2 * (hiBase - s + 1) - k2 * (k1 + U)
    sum1 + sum2

private theorem sumPref2Diag_eq (s hiBase n : ℕ) (hn : n ≤ s + 1)
    (h3 : ∀ a0 < n, 3 * a0 ≤ hiBase) :
    sumPref2Diag s hiBase n = ∑ a0 ∈ Finset.range n, pref2 (s - a0) (hiBase - 3 * a0) := by
  induction n with
  | zero => simp [sumPref2Diag]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (by omega) (fun a0 ha => h3 a0 (by omega))]
    have h3n : 3 * n ≤ hiBase := h3 n (Nat.lt_succ_self n)
    unfold sumPref2Diag
    by_cases hhs : hiBase < s
    · have hlt : hiBase - 3 * n < s - n := by omega
      simp [hhs, pref2, hlt]
    · have hne : ¬ (n + 1 = 0 ∨ hiBase < s) := by omega
      rw [ite_eq_right hne]
      dsimp only
      by_cases hn0 : n = 0
      · subst hn0
        simp only [true_or, ↓reduceIte, zero_add, Nat.sub_self, Nat.zero_min,
          Nat.mul_zero, Nat.sub_zero]
        unfold pref2
        rw [ite_eq_right hhs]
        by_cases h2 : hiBase ≤ 2 * s
        · rw [ite_eq_left h2]
          have hmin : min hiBase (2 * s) = hiBase := min_eq_left h2
          rw [hmin]
          omega
        · rw [ite_eq_right h2]
          have hmin : min hiBase (2 * s) = 2 * s := min_eq_right (by omega)
          have hmin1 : min 1 (hiBase - 2 * s) = 1 := min_eq_left (by omega)
          rw [hmin, hmin1]
          omega
      · have hne0 : ¬ (n = 0 ∨ hiBase < s) := by omega
        rw [ite_eq_right hne0]
        set M := (hiBase - s) / 2 with hMdef
        by_cases hnM : M < n
        · have hmin1 : min (n + 1 - 1) M = M := by
            rw [Nat.add_sub_cancel]; exact min_eq_right (by omega)
          have hmin0 : min (n - 1) M = M := min_eq_right (by omega)
          rw [hmin1, hmin0]
          have hlt : hiBase - 3 * n < s - n := by omega
          have hz : pref2 (s - n) (hiBase - 3 * n) = 0 := by
            unfold pref2; exact ite_eq_left hlt
          rw [hz, add_zero]
        · have hmin1 : min (n + 1 - 1) M = n := by
            rw [Nat.add_sub_cancel]; exact min_eq_left (by omega)
          have hmin0 : min (n - 1) M = n - 1 := min_eq_left (by omega)
          rw [hmin1, hmin0, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          have hge : s - n ≤ hiBase - 3 * n := by omega
          have hp : pref2 (s - n) (hiBase - 3 * n) =
              min (hiBase - 3 * n) (2 * (s - n)) + 1 - (s - n) := by
            unfold pref2; exact ite_eq_right (by omega)
          rw [hp]
          obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          by_cases h2 : hiBase ≤ 2 * s
          · simp only [ite_eq_left h2, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, zero_add]
            have hmin_p : min (hiBase - 3 * (q + 1)) (2 * (s - (q + 1))) = hiBase - 3 * (q + 1) :=
              min_eq_left (by omega)
            rw [hmin_p]
            have h1 : (q + 1 + 1) * (hiBase - s + 1) =
                (q + 1) * (hiBase - s + 1) + (hiBase - s + 1) := by ring
            have h2' : (q + 1 + 1) * (q + 1) = (q + 1) * q + 2 * (q + 1) := by ring
            have hle_a : (q + 1) * q ≤ (q + 1) * (hiBase - s + 1) :=
              Nat.mul_le_mul_left (q + 1) (by omega)
            have hle_b : (q + 1 + 1) * (q + 1) ≤ (q + 1 + 1) * (hiBase - s + 1) :=
              Nat.mul_le_mul_left (q + 1 + 1) (by omega)
            omega
          · simp only [ite_eq_right h2]
            set d := hiBase - 2 * s with hddef
            by_cases hnd : q + 1 + 1 ≤ d
            · have hm1 : min (q + 1 + 1) d = q + 1 + 1 := min_eq_left hnd
              have hm0 : min (q + 1) d = q + 1 := min_eq_left (by omega)
              rw [hm1, hm0, Nat.sub_self, Nat.sub_self]
              simp only [Nat.zero_mul, Nat.sub_zero, add_zero, Nat.add_sub_cancel]
              have hmin_p : min (hiBase - 3 * (q + 1)) (2 * (s - (q + 1))) = 2 * (s - (q + 1)) :=
                min_eq_right (by omega)
              rw [hmin_p]
              have hd1 : 2 ∣ (q + 1 + 1) * (q + 1) := by
                have := (Nat.even_mul_succ_self (q + 1)).two_dvd
                rwa [Nat.mul_comm] at this
              have hd0 : 2 ∣ (q + 1) * q := by
                rw [Nat.mul_comm]
                exact (Nat.even_mul_succ_self q).two_dvd
              have hstep : (q + 1 + 1) * (q + 1) / 2 = (q + 1) * q / 2 + (q + 1) := by
                have h2eq : 2 * ((q + 1 + 1) * (q + 1) / 2) = 2 * ((q + 1) * q / 2 + (q + 1)) := by
                  conv_lhs => rw [Nat.mul_div_cancel' hd1]
                  conv_rhs => rw [Nat.mul_add, Nat.mul_div_cancel' hd0]
                  ring
                omega
              have hle0 : (q + 1) * q / 2 ≤ (q + 1) * (s + 1) := by
                have hqle : q ≤ 2 * (s + 1) := by omega
                have hmul : (q + 1) * q ≤ (q + 1) * (2 * (s + 1)) :=
                  Nat.mul_le_mul_left (q + 1) hqle
                have hmul2 : (q + 1) * (2 * (s + 1)) = 2 * ((q + 1) * (s + 1)) := by ring
                omega
              have hle1 : (q + 1 + 1) * (q + 1) / 2 ≤ (q + 1 + 1) * (s + 1) := by
                have hqle : q + 1 ≤ 2 * (s + 1) := by omega
                have hmul : (q + 1 + 1) * (q + 1) ≤ (q + 1 + 1) * (2 * (s + 1)) :=
                  Nat.mul_le_mul_left (q + 1 + 1) hqle
                have hmul2 : (q + 1 + 1) * (2 * (s + 1)) = 2 * ((q + 1 + 1) * (s + 1)) := by ring
                omega
              rw [hstep, Nat.add_mul, one_mul]
              omega
            · have hm1 : min (q + 1 + 1) d = d := min_eq_right (by omega)
              have hm0 : min (q + 1) d = d := min_eq_right (by omega)
              rw [hm1, hm0]
              have hmin_p : min (hiBase - 3 * (q + 1)) (2 * (s - (q + 1))) = hiBase - 3 * (q + 1) :=
                min_eq_left (by omega)
              rw [hmin_p]
              have hk : q + 1 + 1 - d = (q + 1 - d) + 1 := by omega
              rw [hk]
              set k := q + 1 - d with hkdef
              have hstep2 : (k + 1) * (d + (q + 1)) = k * (d + q) + 2 * (q + 1) := by
                have hdn : d + k = q + 1 := by omega
                nlinarith
              have hle0 : k * (d + q) ≤ k * (hiBase - s + 1) :=
                Nat.mul_le_mul_left k (by omega)
              have hle1 : (k + 1) * (d + (q + 1)) ≤ (k + 1) * (hiBase - s + 1) :=
                Nat.mul_le_mul_left (k + 1) (by omega)
              rw [hstep2, Nat.add_mul, one_mul]
              omega

/-- `O(1)` closed form for the `D = 2` target cardinality in block `(s, k)`. -/
def targ2O1 (s hiBase lo : ℕ) : ℕ :=
  let n := min s ((hiBase - lo) / 3) + 1
  let pos := sumPref2Diag s hiBase n
  let neg :=
    if lo = 0 then 0
    else sumPref2 s (lo - 1) - (if s < n then 0 else sumPref2 (s - n) (lo - 1))
  pos - neg

private theorem sum_pref2_tail (s n hi : ℕ) (hn : n ≤ s + 1) :
    ∑ a0 ∈ Finset.range n, pref2 (s - a0) hi =
      sumPref2 s hi - (if s < n then 0 else sumPref2 (s - n) hi) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    by_cases hsn : s < n + 1
    · have hns : n = s := by omega
      subst hns
      simp only [Nat.lt_succ_self, ↓reduceIte, Nat.sub_zero, Nat.sub_self]
      have hnot : ¬ (n < n) := Nat.lt_irrefl n
      rw [ite_eq_right hnot, sumPref2_eq, sumPref2_eq]
      simp only [Finset.sum_range_one, zero_add]
      have hle : pref2 0 hi ≤ ∑ jd ∈ Finset.range (n + 1), pref2 jd hi :=
        Finset.single_le_sum (f := fun jd => pref2 jd hi) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.succ_pos n))
      omega
    · have hnot0 : ¬ (s < n) := by omega
      rw [ite_eq_right hsn, ite_eq_right hnot0, sumPref2_eq, sumPref2_eq, sumPref2_eq]
      have hsucc : s - n = (s - (n + 1)) + 1 := by omega
      have hsplit :
          ∑ jd ∈ Finset.range (s - n + 1), pref2 jd hi =
            (∑ jd ∈ Finset.range (s - (n + 1) + 1), pref2 jd hi) + pref2 (s - n) hi := by
        rw [Finset.sum_range_succ, hsucc]
      have hle1 : ∑ jd ∈ Finset.range (s - n + 1), pref2 jd hi ≤
          ∑ jd ∈ Finset.range (s + 1), pref2 jd hi :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega

private theorem targ2O1_eq (s hiBase lo : ℕ) (hlo : lo ≤ hiBase) :
    targ2O1 s hiBase lo =
      ∑ a0 ∈ Finset.range (min s ((hiBase - lo) / 3) + 1),
        (pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo) := by
  set n := min s ((hiBase - lo) / 3) + 1 with hndef
  have hn : n ≤ s + 1 := by dsimp only [n]; omega
  have h3 : ∀ a0 < n, 3 * a0 ≤ hiBase := by
    intro a0 ha0
    have ha_div : a0 ≤ (hiBase - lo) / 3 := by dsimp only [n] at ha0; omega
    have h3a : 3 * a0 ≤ hiBase - lo :=
      (Nat.mul_le_mul_left 3 ha_div).trans (Nat.mul_div_le _ 3)
    omega
  have hle_each : ∀ a0 ∈ Finset.range n,
      prefLt pref2 (s - a0) lo ≤ pref2 (s - a0) (hiBase - 3 * a0) := by
    intro a0 ha0
    unfold prefLt
    by_cases h0 : lo = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      have ha_div : a0 ≤ (hiBase - lo) / 3 := by
        have := Finset.mem_range.mp ha0; dsimp only [n] at this; omega
      have h3a : 3 * a0 ≤ hiBase - lo :=
        (Nat.mul_le_mul_left 3 ha_div).trans (Nat.mul_div_le _ 3)
      exact pref2_mono (by omega)
  have hadd :
      (∑ a0 ∈ Finset.range n, (pref2 (s - a0) (hiBase - 3 * a0) - prefLt pref2 (s - a0) lo)) +
        (∑ a0 ∈ Finset.range n, prefLt pref2 (s - a0) lo) =
      ∑ a0 ∈ Finset.range n, pref2 (s - a0) (hiBase - 3 * a0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a0 ha0
    exact Nat.sub_add_cancel (hle_each a0 ha0)
  have hpos : sumPref2Diag s hiBase n =
      ∑ a0 ∈ Finset.range n, pref2 (s - a0) (hiBase - 3 * a0) :=
    sumPref2Diag_eq s hiBase n hn h3
  have hneg :
      (if lo = 0 then 0 else sumPref2 s (lo - 1) - (if s < n then 0 else sumPref2 (s - n) (lo - 1))) =
        ∑ a0 ∈ Finset.range n, prefLt pref2 (s - a0) lo := by
    by_cases h0 : lo = 0
    · simp [h0, prefLt]
    · rw [ite_eq_right h0, ← sum_pref2_tail s n (lo - 1) hn]
      apply Finset.sum_congr rfl
      intro a0 _
      simp [prefLt, h0]
  unfold targ2O1
  dsimp only
  rw [← hndef, hpos, hneg]
  omega

/-- `O(B * (m + J))` exact pure-kernel evaluator for `B0 2 m B J` (zero inner loops!). -/
def B0Fast2O1 (m B J : ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      let domJ := sumPref2 s J
      sumRangeFast
        (fun k =>
          let lo := J - k
          let hiBase := m + J - 1 - k
          let dom := domJ - (if lo = 0 then 0 else sumPref2 s (lo - 1))
          let targ := if m = 0 then 0 else targ2O1 s hiBase lo
          min dom targ)
        (m + J - s))
    (B + 1)

theorem B0_2_eq_B0Fast2O1 (m B J : ℕ) : B0 2 m B J = B0Fast2O1 m B J := by
  rw [B0_2_eq_B0Fast2]
  unfold B0Fast2 B0Fast2O1
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro s _
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  congr 1
  rw [sumRangeFast_eq]
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro a0 _
    have hlt : k < J - s := by simpa using Finset.mem_range.mp hk
    have hlo_pos : 1 ≤ J - k := by omega
    have hle : pref2 (s - a0) (0 + J - 1 - k - 3 * a0) ≤ prefLt pref2 (s - a0) (J - k) := by
      unfold prefLt
      rw [ite_eq_right (by omega : J - k ≠ 0)]
      exact pref2_mono (by omega)
    omega
  · rw [ite_eq_right hm0]
    exact (targ2O1_eq s (m + J - 1 - k) (J - k) (by omega)).symm

/-- `O(B * (J + tail))` cutpoint upper bound for `B0 2 m B J`, collapsing `k ∈ [J, cut s)`
to a single multiplication `(cut s - J) * sumPref2 s J`. -/
def B0Cut2 (m B J : ℕ) (cut : ℕ → ℕ) : ℕ :=
  sumRangeFast
    (fun s =>
      let Kmax := m + J - s
      let c := min (cut s) Kmax
      let c0 := min c J
      let domJ := sumPref2 s J
      let part1 :=
        sumRangeFast (fun k => domJ - (if J - k = 0 then 0 else sumPref2 s (J - k - 1))) c0
      let part2 := (c - c0) * domJ
      let part3 :=
        sumRangeFast
          (fun t =>
            let k := c + t
            if m = 0 then 0 else targ2O1 s (m + J - 1 - k) (J - k))
          (Kmax - c)
      part1 + part2 + part3)
    (B + 1)

theorem B0_2_le_B0Cut2 (m B J : ℕ) (cut : ℕ → ℕ) :
    B0 2 m B J ≤ B0Cut2 m B J cut := by
  rw [B0_2_eq_B0Fast2O1]
  unfold B0Fast2O1 B0Cut2
  rw [sumRangeFast_eq, sumRangeFast_eq]
  apply Finset.sum_le_sum
  intro s _
  dsimp only
  set Kmax := m + J - s
  set c := min (cut s) Kmax
  set c0 := min c J
  have hcK : c ≤ Kmax := min_le_right _ _
  have hc0c : c0 ≤ c := min_le_left _ _
  have hc0J : c0 ≤ J := min_le_right _ _
  rw [sumRangeFast_eq, sumRangeFast_eq, sumRangeFast_eq]
  have hsplit1 : Kmax = c + (Kmax - c) := by omega
  have hsplit2 : c = c0 + (c - c0) := by omega
  let fDom := fun k => sumPref2 s J - (if J - k = 0 then 0 else sumPref2 s (J - k - 1))
  let fTarg := fun k => if m = 0 then 0 else targ2O1 s (m + J - 1 - k) (J - k)
  change (∑ k ∈ Finset.range Kmax, min (fDom k) (fTarg k)) ≤
    (∑ k ∈ Finset.range c0, fDom k) + (c - c0) * sumPref2 s J +
      ∑ t ∈ Finset.range (Kmax - c), fTarg (c + t)
  conv_lhs => rw [hsplit1, Finset.sum_range_add]
  have hleft :
      ∑ k ∈ Finset.range c, min (fDom k) (fTarg k) ≤
        (∑ k ∈ Finset.range c0, fDom k) + (c - c0) * sumPref2 s J := by
    calc
      ∑ k ∈ Finset.range c, min (fDom k) (fTarg k)
          ≤ ∑ k ∈ Finset.range c, fDom k := Finset.sum_le_sum fun k _ => min_le_left _ _
      _ = (∑ k ∈ Finset.range c0, fDom k) + ∑ t ∈ Finset.range (c - c0), fDom (c0 + t) := by
          conv_lhs => rw [hsplit2, Finset.sum_range_add]
      _ = (∑ k ∈ Finset.range c0, fDom k) + (c - c0) * sumPref2 s J := by
          congr 1
          have hconst : ∀ t ∈ Finset.range (c - c0), fDom (c0 + t) = sumPref2 s J := by
            intro t ht
            have hlt : t < c - c0 := Finset.mem_range.mp ht
            have hJle : J ≤ c0 + t := by
              by_cases hcJ : c ≤ J
              · have : c0 = c := min_eq_left hcJ; omega
              · have : c0 = J := min_eq_right (by omega); omega
            simp [fDom, Nat.sub_eq_zero_of_le hJle]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hright :
      ∑ t ∈ Finset.range (Kmax - c), min (fDom (c + t)) (fTarg (c + t)) ≤
        ∑ t ∈ Finset.range (Kmax - c), fTarg (c + t) :=
    Finset.sum_le_sum fun t _ => min_le_right _ _
  exact Nat.add_le_add hleft hright

/-- Production `D = 2` kernel-verified exact `B0` certificates (zero receipts, zero `native_decide`). -/
theorem B0_2_160_222_64 : B0 2 160 222 64 = 9597946 := by
  rw [B0_2_eq_B0Fast2O1]
  decide +kernel

theorem B0_2_360_489_162_le :
    B0 2 360 489 162 ≤ B0Cut2 360 489 162 (fun s => 360 + 162 - s - min (360 + 162 - s) (s + 80)) :=
  B0_2_le_B0Cut2 360 489 162 _

/-- Small kernel self-tests matching exact `B0` DP values for `D = 2, 3, 4`. -/
theorem test_B0_D2_m18 : B0 2 18 24 8 = 2930 := by
  rw [B0_2_eq_B0Fast2O1]
  decide +kernel

theorem test_B0_D3_m20 : B0 3 20 27 11 = 11135 := by
  rw [B0_eq_fast3, ← B0Fast_eq_B0OfPref]
  decide +kernel

theorem test_B0_D4_m16 : B0 4 16 21 11 = 9875 := by
  rw [B0_eq_fast4, ← B0Fast_eq_B0OfPref]
  decide +kernel

end ProximityPrize.SubmissionLower.SymbolicEulerRank
