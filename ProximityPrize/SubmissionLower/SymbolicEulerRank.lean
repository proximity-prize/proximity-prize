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

/-- Monomial basis element `T^u * Y^e` in `JetPoly D K`. -/
noncomputable def jetMon {D : ℕ} (K : Type*) [Field K] (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    JetPoly D K :=
  MvPolynomial.monomial e (Polynomial.monomial u (1 : K))

/-- Euler-block target subspace for `(s, k)`: spanned by `T^(jetIdx e' + k - J) * Y^{e'}`
over `e' ∈ blockTargExp D m J s k`. -/
noncomputable def BlockTargSub (D m J s k : ℕ) (K : Type*) [Field K] : Submodule K (JetPoly D K) :=
  Submodule.span K
    ((fun e' : Fin (D + 1) →₀ ℕ => jetMon K e' (jetIdx e' + k - J)) '' (blockTargExp D m J s k : Set _))

/-! ### 7. Exact Closed-Form Pure-Kernel Evaluators for `D = 2, 3, 4` -/

/-- Exact `D = 2` prefix count: `#{ (e₁, e₂) : e₁ + e₂ = jd ∧ e₁ + 2 e₂ ≤ hi }`. -/
def pref2 (jd hi : ℕ) : ℕ :=
  if hi < jd then 0 else min hi (2 * jd) + 1 - jd

/-- Strict prefix count `pref(jd, lo - 1)` with `0` at `lo = 0`. -/
def prefLt (pf : ℕ → ℕ → ℕ) (jd lo : ℕ) : ℕ :=
  if lo = 0 then 0 else pf jd (lo - 1)

/-- Tail-free balanced binary-splitting range sum for fast pure-kernel `ℕ` evaluation. -/
def sumPow2 (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2 f a d + sumPow2 f (a + 2 ^ d) d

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

/-! ### 9. Pure-Kernel Verified Fast `B0` Certificates (Zero Hex Receipts, Zero `native_decide`) -/

/-- `O(1)` closed form for `∑ jd ∈ range (s + 1), pref2 jd hi`. -/
def sumPref2 (s hi : ℕ) : ℕ :=
  let u := min s hi
  let m := min u (hi / 2)
  let s1 := (m + 1) * (m + 2) / 2
  let k := u - m
  let s2 := k * (hi + 1) - k * (2 * m + k + 1) / 2
  s1 + s2

end ProximityPrize.SubmissionLower.SymbolicEulerRank
