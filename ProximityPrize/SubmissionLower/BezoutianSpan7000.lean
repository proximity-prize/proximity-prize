import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

set_option Elab.async false
set_option autoImplicit false

/-!
# Three-Cap Bezoutian Spanning Theorem (`BezoutianSpan7000.lean`)

Pure commutative-algebra proof of Proposition A.6 (Bezoutian spanning for 3-cap isolated curves):
if `m ⊆ E[X₀, X₁, X₂]` is a maximal ideal whose residue field `A = E[X₀, X₁, X₂] ⧸ m` is a
finite separable extension of `E`, and `P₀, P₁, P₂ ∈ E[X₀, X₁, X₂]` have 3-cap supports summing
to at most `L0 + (3, 2, 1)` and isolate `m` as a minimal prime of `Ideal.span {P₀, P₁, P₂}`,
then the monomials in `Cap3 L0.1 L0.2.1 L0.2.2` span `A` over `E`.

Architecture:
1. Elementary Koszul syzygy decomposition in `R[X₀, X₁, X₂]` and exact `3 × 3` syzygy determinant
   identity (`det M₁ - det M₂ ∈ Ideal.span (M₂ *ᵥ y)`).
2. Telescoping divided differences `divDiff` and the `3 × 3` Bezoutian `bezoutian Q`, with exact
   `X'`-support in `Cap3 L0.1 L0.2.1 L0.2.2`.
3. Base change to `K = AlgebraicClosure E`, minimal-prime localization power witness
   `s * (X_i - a_i)^N ∈ Ideal.span {Q₀, Q₁, Q₂}`, and top-coefficient functional `extractTopCoeff`
   separating `a_σ` from all `a_τ` (`τ ≠ σ`).
4. Dedekind linear independence of `E`-embeddings `A →ₐ[E] K` to conclude `span_E (Cap3 L0) = ⊤`.
-/

namespace BezoutianSpan7000

noncomputable section

open scoped BigOperators Classical
open MvPolynomial

/-- Three-cap monomial support in `Fin 3` (`y + z + e ≤ d`, `z + e ≤ t`, `e ≤ u`). -/
def Cap3 (d t u : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {m | m 0 + m 1 + m 2 ≤ d ∧ m 1 + m 2 ≤ t ∧ m 2 ≤ u}

/-! ## Section 1: Elementary Koszul Syzygies and the `3 × 3` Syzygy Determinant Identity -/

section KoszulSyzygy

variable {R : Type*} [CommRing R]

/-- Keep only the terms of `p` with degree `0` in variable `i`. -/
def zeroAtVar (i : Fin 3) (p : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  ∑ α ∈ p.support.filter (fun α => α i = 0), monomial α (p.coeff α)

/-- Quotient of `p - zeroAtVar i p` by `X i`. -/
def divVar (i : Fin 3) (p : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  ∑ α ∈ p.support.filter (fun α => α i ≠ 0),
    monomial (α - Finsupp.single i 1) (p.coeff α)

lemma coeff_zeroAtVar (i : Fin 3) (p : MvPolynomial (Fin 3) R) (α : Fin 3 →₀ ℕ) :
    (zeroAtVar i p).coeff α = if α i = 0 then p.coeff α else 0 := by
  unfold zeroAtVar
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hα : α i = 0
  · rw [ite_eq_left hα]
    by_cases hmem : α ∈ p.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; exact ite_eq_right hβα
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hα⟩) hnot
    · rw [Finset.sum_eq_zero]
      · exact (notMem_support_iff.mp hmem).symm
      · intro β hβ
        have hβα : β ≠ α := fun h => hmem (h ▸ (Finset.mem_filter.mp hβ).1)
        exact ite_eq_right hβα
  · rw [ite_eq_right hα]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hβα : β ≠ α := fun h => hα (h ▸ (Finset.mem_filter.mp hβ).2)
    exact ite_eq_right hβα

lemma coeff_X_mul_divVar (i : Fin 3) (p : MvPolynomial (Fin 3) R) (α : Fin 3 →₀ ℕ) :
    (X i * divVar i p).coeff α = if α i = 0 then 0 else p.coeff α := by
  unfold divVar
  rw [Finset.mul_sum, coeff_sum]
  have hterm : ∀ β : Fin 3 →₀ ℕ,
      (X i * monomial (β - Finsupp.single i 1) (p.coeff β)).coeff α =
        if Finsupp.single i 1 + (β - Finsupp.single i 1) = α then p.coeff β else 0 := fun β => by
    rw [X, monomial_mul_monomial, one_mul, coeff_monomial]
  simp_rw [hterm]
  by_cases hα : α i = 0
  · rw [ite_eq_left hα]
    refine Finset.sum_eq_zero fun β _ => ?_
    refine ite_eq_right fun heq => ?_
    have hi := DFunLike.congr_fun heq i
    simp [hα] at hi
  · rw [ite_eq_right hα]
    have hadd : ∀ β ∈ p.support.filter (fun β => β i ≠ 0),
        Finsupp.single i 1 + (β - Finsupp.single i 1) = β := fun β hβ => by
      have hβi : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hβ).2
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    rw [Finset.sum_congr rfl fun β hβ => by rw [hadd β hβ]]
    by_cases hmem : α ∈ p.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα; exact ite_eq_right hβα
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hα⟩) hnot
    · rw [Finset.sum_eq_zero]
      · exact (notMem_support_iff.mp hmem).symm
      · intro β hβ
        have hβα : β ≠ α := fun h => hmem (h ▸ (Finset.mem_filter.mp hβ).1)
        exact ite_eq_right hβα

lemma eq_zeroAtVar_add_X_mul_divVar (i : Fin 3) (p : MvPolynomial (Fin 3) R) :
    p = zeroAtVar i p + X i * divVar i p := by
  ext α
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zeroAtVar, coeff_X_mul_divVar]
  split_ifs <;> simp

lemma coeff_X_mul_eq_zero_of_zero (i : Fin 3) (q : MvPolynomial (Fin 3) R)
    {α : Fin 3 →₀ ℕ} (hα : α i = 0) :
    (X i * q).coeff α = 0 := by
  rw [X, coeff_monomial_mul']
  refine ite_eq_right fun hle => ?_
  have := hle i
  simp [hα] at this

lemma coeff_mul_X_eq_zero_of_zero (i : Fin 3) (q : MvPolynomial (Fin 3) R)
    {α : Fin 3 →₀ ℕ} (hα : α i = 0) :
    (q * X i).coeff α = 0 := by
  rw [mul_comm]; exact coeff_X_mul_eq_zero_of_zero i q hα

lemma coeff_mul_X_add_single (i : Fin 3) (q : MvPolynomial (Fin 3) R) (α : Fin 3 →₀ ℕ) :
    (q * X i).coeff (α + Finsupp.single i 1) = q.coeff α := by
  rw [X, coeff_mul_monomial, mul_one]

/-- Constructive Koszul syzygy theorem for `(X 0, X 1, X 2)` in `MvPolynomial (Fin 3) R` over a
domain `R`: every syzygy `(e₀, e₁, e₂)` is a cross product `u × X`. -/
lemma koszul_syzygy_X [IsDomain R] (e₀ e₁ e₂ : MvPolynomial (Fin 3) R)
    (he : e₀ * X 0 + e₁ * X 1 + e₂ * X 2 = 0) :
    ∃ u₀ u₁ u₂ : MvPolynomial (Fin 3) R,
      e₀ = u₁ * X 2 - u₂ * X 1 ∧
      e₁ = u₂ * X 0 - u₀ * X 2 ∧
      e₂ = u₀ * X 1 - u₁ * X 0 := by
  let e₀₀ := zeroAtVar 2 e₀
  let q₀ := divVar 2 e₀
  let e₁₀ := zeroAtVar 2 e₁
  let q₁ := divVar 2 e₁
  have he₀ : e₀ = e₀₀ + X 2 * q₀ := eq_zeroAtVar_add_X_mul_divVar 2 e₀
  have he₁ : e₁ = e₁₀ + X 2 * q₁ := eq_zeroAtVar_add_X_mul_divVar 2 e₁
  have h2 : e₀₀ * X 0 + e₁₀ * X 1 = 0 := by
    ext α
    by_cases hα2 : α 2 = 0
    · have h0 := congr_arg (fun p : MvPolynomial (Fin 3) R => p.coeff α) he
      rw [he₀, he₁] at h0
      have hrew : (e₀₀ + X 2 * q₀) * X 0 + (e₁₀ + X 2 * q₁) * X 1 + e₂ * X 2 =
          (e₀₀ * X 0 + e₁₀ * X 1) + X 2 * (q₀ * X 0 + q₁ * X 1 + e₂) := by ring
      rw [hrew, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_X_mul_eq_zero_of_zero 2 _ hα2, add_zero] at h0
      simpa using h0
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
      have h0a : (e₀₀ * X 0).coeff α = 0 := by
        rw [X, coeff_mul_monomial']
        split_ifs with hle
        · rw [coeff_zeroAtVar]
          have hsub : ((α - Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ)) 2 ≠ 0 := by simpa using hα2
          rw [ite_eq_right hsub, zero_mul]
        · rfl
      have h1a : (e₁₀ * X 1).coeff α = 0 := by
        rw [X, coeff_mul_monomial']
        split_ifs with hle
        · rw [coeff_zeroAtVar]
          have hsub : ((α - Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ)) 2 ≠ 0 := by simpa using hα2
          rw [ite_eq_right hsub, zero_mul]
        · rfl
      rw [h0a, h1a, add_zero]
  have he₀₀_zero1 : zeroAtVar 1 e₀₀ = 0 := by
    ext α
    rw [coeff_zeroAtVar, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hα1
    · have hc := congr_arg (fun p : MvPolynomial (Fin 3) R => p.coeff (α + Finsupp.single 0 1)) h2
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X_add_single,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      have h1z : (e₁₀ * X 1).coeff (α + Finsupp.single 0 1) = 0 :=
        coeff_mul_X_eq_zero_of_zero 1 e₁₀ (by simp [hα1])
      rw [h1z, add_zero] at hc
      exact hc
    · rfl
  let r := divVar 1 e₀₀
  have he₀₀_eq : e₀₀ = X 1 * r := by
    have h := eq_zeroAtVar_add_X_mul_divVar 1 e₀₀
    rw [he₀₀_zero1, zero_add] at h
    exact h
  have hX1_ne : (X (1 : Fin 3) : MvPolynomial (Fin 3) R) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX2_ne : (X (2 : Fin 3) : MvPolynomial (Fin 3) R) ≠ 0 := MvPolynomial.X_ne_zero 2
  have he₁₀_eq : e₁₀ = -r * X 0 := by
    have h1 : X 1 * (r * X 0 + e₁₀) = 0 := by
      calc X 1 * (r * X 0 + e₁₀) = (X 1 * r) * X 0 + e₁₀ * X 1 := by ring
        _ = e₀₀ * X 0 + e₁₀ * X 1 := by rw [← he₀₀_eq]
        _ = 0 := h2
    have h0 := (mul_eq_zero.mp h1).resolve_left hX1_ne
    have h3 : e₁₀ = -(r * X 0) := eq_neg_of_add_eq_zero_right h0
    rw [h3]; ring
  have he₂_eq : e₂ = -q₀ * X 0 - q₁ * X 1 := by
    have h1 : X 2 * (q₀ * X 0 + q₁ * X 1 + e₂) = 0 := by
      have hrew : (e₀₀ + X 2 * q₀) * X 0 + (e₁₀ + X 2 * q₁) * X 1 + e₂ * X 2 =
          (e₀₀ * X 0 + e₁₀ * X 1) + X 2 * (q₀ * X 0 + q₁ * X 1 + e₂) := by ring
      rw [he₀, he₁] at he
      rw [hrew, h2, zero_add] at he
      exact he
    have h0 := (mul_eq_zero.mp h1).resolve_left hX2_ne
    have h3 : e₂ = -(q₀ * X 0 + q₁ * X 1) := eq_neg_of_add_eq_zero_right h0
    rw [h3]; ring
  refine ⟨-q₁, q₀, -r, ?_, ?_, ?_⟩
  · rw [he₀, he₀₀_eq]; ring
  · rw [he₁, he₁₀_eq]; ring
  · rw [he₂_eq]; ring

/-- Translation `R`-algebra automorphism `X i ↦ X i + C (a i)` on `MvPolynomial (Fin 3) R`. -/
def translateEquiv (a : Fin 3 → R) : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AlgEquiv.ofAlgHom
    (aeval (fun i => X i + C (a i)))
    (aeval (fun i => X i - C (a i)))
    (algHom_ext fun i => by simp)
    (algHom_ext fun i => by simp)

lemma translateEquiv_X (a : Fin 3 → R) (i : Fin 3) :
    translateEquiv a (X i) = X i + C (a i) := by
  simp [translateEquiv]

lemma translateEquiv_symm_X (a : Fin 3 → R) (i : Fin 3) :
    (translateEquiv a).symm (X i) = X i - C (a i) := by
  simp [translateEquiv]

lemma translateEquiv_X_sub_C (a : Fin 3 → R) (i : Fin 3) :
    translateEquiv a (X i - C (a i)) = X i := by
  simp [translateEquiv]

lemma eval_zero_translateEquiv (a : Fin 3 → R) (p : MvPolynomial (Fin 3) R) :
    eval (0 : Fin 3 → R) (translateEquiv a p) = eval a p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [translateEquiv]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, translateEquiv_X, map_add, eval_X, eval_X, eval_C,
      Pi.zero_apply, zero_add, hp]

/-- Shifted Koszul syzygy decomposition for `(X 0 - a 0, X 1 - a 1, X 2 - a 2)`. -/
lemma koszul_syzygy_shifted [IsDomain R] (a : Fin 3 → R) (e₀ e₁ e₂ : MvPolynomial (Fin 3) R)
    (he : e₀ * (X 0 - C (a 0)) + e₁ * (X 1 - C (a 1)) + e₂ * (X 2 - C (a 2)) = 0) :
    ∃ u₀ u₁ u₂ : MvPolynomial (Fin 3) R,
      e₀ = u₁ * (X 2 - C (a 2)) - u₂ * (X 1 - C (a 1)) ∧
      e₁ = u₂ * (X 0 - C (a 0)) - u₀ * (X 2 - C (a 2)) ∧
      e₂ = u₀ * (X 1 - C (a 1)) - u₁ * (X 0 - C (a 0)) := by
  let τ := translateEquiv a
  have hτ : τ e₀ * X 0 + τ e₁ * X 1 + τ e₂ * X 2 = 0 := by
    have h0 := congr_arg τ he
    simp only [map_add, map_mul, map_zero, τ, translateEquiv_X_sub_C] at h0
    exact h0
  obtain ⟨v₀, v₁, v₂, h0, h1, h2⟩ := koszul_syzygy_X (τ e₀) (τ e₁) (τ e₂) hτ
  refine ⟨τ.symm v₀, τ.symm v₁, τ.symm v₂, ?_, ?_, ?_⟩
  · have := congr_arg τ.symm h0
    simp only [AlgEquiv.symm_apply_apply, map_sub, map_mul, τ, translateEquiv_symm_X] at this
    exact this
  · have := congr_arg τ.symm h1
    simp only [AlgEquiv.symm_apply_apply, map_sub, map_mul, τ, translateEquiv_symm_X] at this
    exact this
  · have := congr_arg τ.symm h2
    simp only [AlgEquiv.symm_apply_apply, map_sub, map_mul, τ, translateEquiv_symm_X] at this
    exact this

/-- Pure polynomial `3 × 3` Koszul Syzygy Determinant Identity:
if `M₁ = M₂ + E` where row `i` of `E` is the cross product `u i × y`, then
`M₁.det - M₂.det ∈ Ideal.span {g 0, g 1, g 2}` where `g i = ∑ j, M₂ i j * y j`. -/
lemma det_sub_det_mem_span_of_cross (y : Fin 3 → R)
    (M₁ M₂ : Matrix (Fin 3) (Fin 3) R) (u : Fin 3 → Fin 3 → R)
    (h0 : ∀ i, M₁ i 0 = M₂ i 0 + (u i 1 * y 2 - u i 2 * y 1))
    (h1 : ∀ i, M₁ i 1 = M₂ i 1 + (u i 2 * y 0 - u i 0 * y 2))
    (h2 : ∀ i, M₁ i 2 = M₂ i 2 + (u i 0 * y 1 - u i 1 * y 0)) :
    M₁.det - M₂.det ∈ Ideal.span
      ({∑ j : Fin 3, M₂ 0 j * y j, ∑ j : Fin 3, M₂ 1 j * y j, ∑ j : Fin 3, M₂ 2 j * y j} : Set R) := by
  let g0 := ∑ j : Fin 3, M₂ 0 j * y j
  let g1 := ∑ j : Fin 3, M₂ 1 j * y j
  let g2 := ∑ j : Fin 3, M₂ 2 j * y j
  let dot : (Fin 3 → R) → (Fin 3 → R) → R := fun a b => a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  let det3 : (Fin 3 → R) → (Fin 3 → R) → (Fin 3 → R) → R := fun a b c =>
    a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)
  let A0 : R := -dot (M₂ 1) (u 2) + dot (M₂ 2) (u 1) + det3 (u 1) (u 2) y
  let A1 : R := dot (M₂ 0) (u 2) - dot (M₂ 2) (u 0) + det3 (u 2) (u 0) y
  let A2 : R := -dot (M₂ 0) (u 1) + dot (M₂ 1) (u 0) + det3 (u 0) (u 1) y
  have hid : M₁.det - M₂.det = A0 * g0 + A1 * g1 + A2 * g2 := by
    rw [Matrix.det_fin_three M₁, Matrix.det_fin_three M₂]
    simp only [h0, h1, h2, A0, A1, A2, g0, g1, g2, dot, det3, Fin.sum_univ_three]
    ring
  rw [hid]
  have hg0 : g0 ∈ Ideal.span ({g0, g1, g2} : Set R) := Ideal.subset_span (by simp)
  have hg1 : g1 ∈ Ideal.span ({g0, g1, g2} : Set R) := Ideal.subset_span (by simp)
  have hg2 : g2 ∈ Ideal.span ({g0, g1, g2} : Set R) := Ideal.subset_span (by simp)
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ A0 hg0) (Ideal.mul_mem_left _ A1 hg1))
    (Ideal.mul_mem_left _ A2 hg2)

/-- Combined `3 × 3` Koszul Syzygy Determinant Lemma in `MvPolynomial (Fin 3) R` (`[IsDomain R]`):
if `M₁ *ᵥ y = M₂ *ᵥ y` for `y i = X i - C (a i)`, then `M₁.det - M₂.det` lies in the ideal
generated by the entries of `M₂ *ᵥ y`. -/
lemma det_sub_det_mem_span_of_mulVec_eq [IsDomain R] (a : Fin 3 → R)
    (M₁ M₂ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R))
    (hEq : ∀ i : Fin 3,
      ∑ j : Fin 3, M₁ i j * (X j - C (a j)) = ∑ j : Fin 3, M₂ i j * (X j - C (a j))) :
    M₁.det - M₂.det ∈ Ideal.span
      ({∑ j : Fin 3, M₂ 0 j * (X j - C (a j)),
        ∑ j : Fin 3, M₂ 1 j * (X j - C (a j)),
        ∑ j : Fin 3, M₂ 2 j * (X j - C (a j))} : Set (MvPolynomial (Fin 3) R)) := by
  have hrow : ∀ i : Fin 3, ∃ u : Fin 3 → MvPolynomial (Fin 3) R,
      M₁ i 0 - M₂ i 0 = u 1 * (X 2 - C (a 2)) - u 2 * (X 1 - C (a 1)) ∧
      M₁ i 1 - M₂ i 1 = u 2 * (X 0 - C (a 0)) - u 0 * (X 2 - C (a 2)) ∧
      M₁ i 2 - M₂ i 2 = u 0 * (X 1 - C (a 1)) - u 1 * (X 0 - C (a 0)) := fun i => by
    have h0 : (M₁ i 0 - M₂ i 0) * (X 0 - C (a 0)) + (M₁ i 1 - M₂ i 1) * (X 1 - C (a 1)) +
        (M₁ i 2 - M₂ i 2) * (X 2 - C (a 2)) = 0 := by
      have hi := hEq i
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hi
      linear_combination hi
    obtain ⟨u₀, u₁, u₂, h0', h1', h2'⟩ := koszul_syzygy_shifted a _ _ _ h0
    exact ⟨![u₀, u₁, u₂], h0', h1', h2'⟩
  choose u hu using hrow
  exact det_sub_det_mem_span_of_cross (fun j => X j - C (a j)) M₁ M₂ u
    (fun i => eq_add_of_sub_eq' (hu i).1)
    (fun i => eq_add_of_sub_eq' (hu i).2.1)
    (fun i => eq_add_of_sub_eq' (hu i).2.2)

end KoszulSyzygy

/-! ## Section 2: Three-Cap Divided Differences and the Bezoutian -/

section Bezoutian

variable {K : Type*} [CommRing K]

/-- Divided differences of a single monomial `X^m` in `MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)`
(outer variables are `X'`, inner coefficients are in `MvPolynomial (Fin 3) K` = `X`). -/
def monomDivDiff (m : Fin 3 →₀ ℕ) : Fin 3 → MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)
  | 0 => ∑ k ∈ Finset.range (m 0),
      C (X 0 ^ (m 0 - 1 - k) * X 1 ^ (m 1) * X 2 ^ (m 2)) * X 0 ^ k
  | 1 => ∑ k ∈ Finset.range (m 1),
      C (X 1 ^ (m 1 - 1 - k) * X 2 ^ (m 2)) * (X 0 ^ (m 0) * X 1 ^ k)
  | 2 => ∑ k ∈ Finset.range (m 2),
      C (X 2 ^ (m 2 - 1 - k)) * (X 0 ^ (m 0) * X 1 ^ (m 1) * X 2 ^ k)

/-- Divided difference `Δ_j P(X, X')` of a 3-variable polynomial `P(X)`. -/
def divDiff (P : MvPolynomial (Fin 3) K) (j : Fin 3) :
    MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K) :=
  ∑ m ∈ P.support, C (C (P.coeff m)) * monomDivDiff m j

/-- The `3 × 3` Bezoutian `det (Δ_j Q_i (X, X'))` in `X'`-variables over `K[X]`. -/
def bezoutian (Q : Fin 3 → MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K) :=
  Matrix.det (fun i j => divDiff (Q i) j)

private lemma telescoping_pow {A : Type*} [CommRing A] (a b : A) (n : ℕ) :
    (a - b) * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_add]
    have hsplit : ∑ k ∈ Finset.range n, a ^ (n - k) * b ^ k =
        a * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hexp : n - k = (n - 1 - k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsplit]
    calc (a - b) * (a * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k) + (a - b) * b ^ n
        = a * ((a - b) * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k) + (a - b) * b ^ n := by ring
      _ = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by rw [ih]
      _ = a ^ (n + 1) - b ^ (n + 1) := by rw [pow_succ, pow_succ]; ring

lemma eval_monomDivDiff_identity (m : Fin 3 →₀ ℕ) (b : Fin 3 → K) :
    ∑ j : Fin 3, (X j - C (b j)) * eval (fun k => C (b k)) (monomDivDiff m j) =
      monomial m (1 : K) - C (eval b (monomial m 1)) := by
  have hm_eq : (monomial m (1 : K) : MvPolynomial (Fin 3) K) =
      X 0 ^ (m 0) * X 1 ^ (m 1) * X 2 ^ (m 2) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  have hbm_eq : (C (eval b (monomial m (1 : K))) : MvPolynomial (Fin 3) K) =
      C (b 0) ^ (m 0) * C (b 1) ^ (m 1) * C (b 2) ^ (m 2) := by
    rw [hm_eq]; simp [map_mul, map_pow]
  rw [Fin.sum_univ_three, hbm_eq, hm_eq]
  have h0 : (X 0 - C (b 0)) * eval (fun r => C (b r)) (monomDivDiff m 0) =
      (X 0 ^ (m 0) - C (b 0) ^ (m 0)) * X 1 ^ (m 1) * X 2 ^ (m 2) := by
    have hsum : eval (fun r => C (b r)) (monomDivDiff m 0) =
        (∑ k ∈ Finset.range (m 0), X 0 ^ (m 0 - 1 - k) * C (b 0) ^ k) * X 1 ^ (m 1) * X 2 ^ (m 2) := by
      dsimp only [monomDivDiff]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [map_mul, map_pow]; ring
    rw [hsum, ← mul_assoc, ← mul_assoc, telescoping_pow]
  have h1 : (X 1 - C (b 1)) * eval (fun r => C (b r)) (monomDivDiff m 1) =
      C (b 0) ^ (m 0) * (X 1 ^ (m 1) - C (b 1) ^ (m 1)) * X 2 ^ (m 2) := by
    have hsum : eval (fun r => C (b r)) (monomDivDiff m 1) =
        C (b 0) ^ (m 0) * (∑ k ∈ Finset.range (m 1), X 1 ^ (m 1 - 1 - k) * C (b 1) ^ k) * X 2 ^ (m 2) := by
      dsimp only [monomDivDiff]
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [map_mul, map_pow]; ring
    rw [hsum]
    calc (X (1 : Fin 3) - C (b 1)) * (C (b 0) ^ m 0 * (∑ k ∈ Finset.range (m 1), X 1 ^ (m 1 - 1 - k) * C (b 1) ^ k) * X 2 ^ m 2)
        = C (b 0) ^ m 0 * ((X (1 : Fin 3) - C (b 1)) * ∑ k ∈ Finset.range (m 1), X 1 ^ (m 1 - 1 - k) * C (b 1) ^ k) * X 2 ^ m 2 := by ring
      _ = C (b 0) ^ m 0 * (X (1 : Fin 3) ^ m 1 - C (b 1) ^ m 1) * X 2 ^ m 2 := by rw [telescoping_pow]
  have h2 : (X 2 - C (b 2)) * eval (fun r => C (b r)) (monomDivDiff m 2) =
      C (b 0) ^ (m 0) * C (b 1) ^ (m 1) * (X 2 ^ (m 2) - C (b 2) ^ (m 2)) := by
    have hsum : eval (fun r => C (b r)) (monomDivDiff m 2) =
        C (b 0) ^ (m 0) * C (b 1) ^ (m 1) * (∑ k ∈ Finset.range (m 2), X 2 ^ (m 2 - 1 - k) * C (b 2) ^ k) := by
      dsimp only [monomDivDiff]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [map_mul, map_pow]; ring
    rw [hsum]
    calc (X (2 : Fin 3) - C (b 2)) * (C (b 0) ^ m 0 * C (b 1) ^ m 1 * ∑ k ∈ Finset.range (m 2), X 2 ^ (m 2 - 1 - k) * C (b 2) ^ k)
        = C (b 0) ^ m 0 * C (b 1) ^ m 1 * ((X (2 : Fin 3) - C (b 2)) * ∑ k ∈ Finset.range (m 2), X 2 ^ (m 2 - 1 - k) * C (b 2) ^ k) := by ring
      _ = C (b 0) ^ m 0 * C (b 1) ^ m 1 * (X (2 : Fin 3) ^ m 2 - C (b 2) ^ m 2) := by rw [telescoping_pow]
  rw [h0, h1, h2]; ring

lemma eval_divDiff_identity (P : MvPolynomial (Fin 3) K) (b : Fin 3 → K) :
    ∑ j : Fin 3, (X j - C (b j)) * eval (fun k => C (b k)) (divDiff P j) =
      P - C (eval b P) := by
  have hlhs : ∑ j : Fin 3, (X j - C (b j)) * eval (fun k => C (b k)) (divDiff P j) =
      ∑ m ∈ P.support, C (P.coeff m) *
        ∑ j : Fin 3, (X j - C (b j)) * eval (fun k => C (b k)) (monomDivDiff m j) := by
    simp only [divDiff, map_sum, map_mul, eval_C, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs]
  simp_rw [eval_monomDivDiff_identity, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ m ∈ P.support, C (P.coeff m) * monomial m (1 : K) = P := by
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
  have h2 : (∑ m ∈ P.support, C (P.coeff m) * C (eval b (monomial m (1 : K))) : MvPolynomial (Fin 3) K) =
      C (eval b P) := by
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_mul]
    congr 1
    rw [eval_monomial, eval_monomial, one_mul]
  rw [h1, h2]

lemma eval_bezoutian (Q : Fin 3 → MvPolynomial (Fin 3) K) (b : Fin 3 → K) :
    eval (fun k => C (b k)) (bezoutian Q) =
      Matrix.det (fun i j => eval (fun k => C (b k)) (divDiff (Q i) j)) := by
  unfold bezoutian
  exact RingHom.map_det (eval (fun k => C (b k))) _

private lemma support_C_mul_X_pow_subset {A : Type*} [CommRing A] (c : A) (e₀ e₁ e₂ : ℕ) :
    ∀ α ∈ (C c * (X (0 : Fin 3) ^ e₀ * X 1 ^ e₁ * X 2 ^ e₂ : MvPolynomial (Fin 3) A)).support,
      α 0 = e₀ ∧ α 1 = e₁ ∧ α 2 = e₂ := by
  intro α hα
  have hmon : (C c * (X (0 : Fin 3) ^ e₀ * X 1 ^ e₁ * X 2 ^ e₂ : MvPolynomial (Fin 3) A)) =
      monomial (Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂) c := by
    rw [X, X, X, monomial_pow, monomial_pow, monomial_pow,
      monomial_mul_monomial, monomial_mul_monomial, C_mul_monomial]
    simp [Finsupp.smul_single]
  rw [hmon] at hα
  have heq : α = Finsupp.single 0 e₀ + Finsupp.single 1 e₁ + Finsupp.single 2 e₂ :=
    Finset.mem_singleton.mp (support_monomial_subset hα)
  rw [heq]; simp

private lemma support_C_eq_zero {A : Type*} [CommRing A] {c : A} {β : Fin 3 →₀ ℕ}
    (hβ : β ∈ (C c : MvPolynomial (Fin 3) A).support) : β = 0 := by
  rw [C_apply] at hβ
  exact Finset.mem_singleton.mp (support_monomial_subset hβ)

lemma support_divDiff_0 {P : MvPolynomial (Fin 3) K} {d t u : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Cap3 d t u) {α : Fin 3 →₀ ℕ} (hα : α ∈ (divDiff P 0).support) :
    1 ≤ d ∧ α ∈ Cap3 (d - 1) 0 0 := by
  unfold divDiff at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαm' : α ∈ (monomDivDiff (K := K) m 0).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (support_sum hαm')
  have hk_lt : k < m 0 := Finset.mem_range.mp hk
  have hterm : C (X 0 ^ (m 0 - 1 - k) * X 1 ^ m 1 * X 2 ^ m 2 : MvPolynomial (Fin 3) K) *
      (X (0 : Fin 3) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)) ^ k =
      C (X 0 ^ (m 0 - 1 - k) * X 1 ^ m 1 * X 2 ^ m 2) * (X 0 ^ k * X 1 ^ 0 * X 2 ^ 0) := by
    simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2⟩ := support_C_mul_X_pow_subset _ k 0 0 α hαk
  have hm_cap := hP m hm
  refine ⟨by have := hm_cap.1; omega, ?_, ?_, ?_⟩
  · have := hm_cap.1; omega
  · omega
  · omega

lemma support_divDiff_1 {P : MvPolynomial (Fin 3) K} {d t u : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Cap3 d t u) {α : Fin 3 →₀ ℕ} (hα : α ∈ (divDiff P 1).support) :
    1 ≤ d ∧ 1 ≤ t ∧ α ∈ Cap3 (d - 1) (t - 1) 0 := by
  unfold divDiff at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαm' : α ∈ (monomDivDiff (K := K) m 1).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (support_sum hαm')
  have hk_lt : k < m 1 := Finset.mem_range.mp hk
  have hterm : C (X 1 ^ (m 1 - 1 - k) * X 2 ^ m 2 : MvPolynomial (Fin 3) K) *
      ((X (0 : Fin 3) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)) ^ m 0 * X 1 ^ k) =
      C (X 1 ^ (m 1 - 1 - k) * X 2 ^ m 2) * (X 0 ^ m 0 * X 1 ^ k * X 2 ^ 0) := by
    simp
  rw [hterm] at hαk
  obtain ⟨h0, h1, h2⟩ := support_C_mul_X_pow_subset _ (m 0) k 0 α hαk
  have hm_cap := hP m hm
  refine ⟨by have := hm_cap.1; omega, by have := hm_cap.2.1; omega, ?_, ?_, ?_⟩
  · have := hm_cap.1; omega
  · have := hm_cap.2.1; omega
  · omega

lemma support_divDiff_2 {P : MvPolynomial (Fin 3) K} {d t u : ℕ}
    (hP : ∀ m ∈ P.support, m ∈ Cap3 d t u) {α : Fin 3 →₀ ℕ} (hα : α ∈ (divDiff P 2).support) :
    1 ≤ d ∧ 1 ≤ t ∧ 1 ≤ u ∧ α ∈ Cap3 (d - 1) (t - 1) (u - 1) := by
  unfold divDiff at hα
  obtain ⟨m, hm, hαm⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαm' : α ∈ (monomDivDiff (K := K) m 2).support := by
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hαm)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  dsimp only [monomDivDiff] at hαm'
  obtain ⟨k, hk, hαk⟩ := Finset.mem_biUnion.mp (support_sum hαm')
  have hk_lt : k < m 2 := Finset.mem_range.mp hk
  obtain ⟨h0, h1, h2⟩ := support_C_mul_X_pow_subset _ (m 0) (m 1) k α hαk
  have hm_cap := hP m hm
  refine ⟨by have := hm_cap.1; omega, by have := hm_cap.2.1; omega, by have := hm_cap.2.2; omega,
    ?_, ?_, ?_⟩
  · have := hm_cap.1; omega
  · have := hm_cap.2.1; omega
  · have := hm_cap.2.2; omega

/-- Every `X'`-monomial in the `3 × 3` Bezoutian `bezoutian Q` lies in `Cap3 L0.1 L0.2.1 L0.2.2`
when the 3-cap supports of `Q 0, Q 1, Q 2` sum to at most `L0 + (3, 2, 1)`. -/
lemma support_bezoutian {L0 : ℕ × ℕ × ℕ} {s : Fin 3 → ℕ × ℕ × ℕ}
    {Q : Fin 3 → MvPolynomial (Fin 3) K}
    (hs1 : (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3)
    (hs2 : (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2)
    (hs3 : (s 0).2.2 + (s 1).2.2 + (s 2).2.2 ≤ L0.2.2 + 1)
    (hQ : ∀ i, ∀ m ∈ (Q i).support, m ∈ Cap3 (s i).1 (s i).2.1 (s i).2.2) :
    ∀ α ∈ (bezoutian Q).support, α ∈ Cap3 L0.1 L0.2.1 L0.2.2 := by
  intro α hα
  have hdet_eq : bezoutian Q = ∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 3, divDiff (Q (σ i)) i := by
    unfold bezoutian; exact Matrix.det_apply (Matrix.of fun i j => divDiff (Q i) j)
  rw [hdet_eq] at hα
  obtain ⟨σ, _, hασ⟩ := Finset.mem_biUnion.mp (support_sum hα)
  have hαprod : α ∈ (∏ i : Fin 3, divDiff (Q (σ i)) i).support := by
    have hsmul : (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin 3, divDiff (Q (σ i)) i) =
        C ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) K) *
          (∏ i : Fin 3, divDiff (Q (σ i)) i) := by
      rw [zsmul_eq_mul, map_intCast]
    rw [hsmul] at hασ
    obtain ⟨β, hβ, γ, hγ, hadd⟩ := Finset.mem_add.mp (support_mul _ _ hασ)
    have hβ0 : β = 0 := support_C_eq_zero (A := MvPolynomial (Fin 3) K) hβ
    subst hβ0; rw [zero_add] at hadd; exact hadd ▸ hγ
  rw [Fin.prod_univ_three] at hαprod
  obtain ⟨α01, hα01, α2, hα2, hadd2⟩ := Finset.mem_add.mp (support_mul _ _ hαprod)
  obtain ⟨α0, hα0, α1, hα1, hadd1⟩ := Finset.mem_add.mp (support_mul _ _ hα01)
  have hα_eq : α = α0 + α1 + α2 := by rw [← hadd2, ← hadd1]
  obtain ⟨hd0, hcap0⟩ := support_divDiff_0 (hQ (σ 0)) hα0
  obtain ⟨hd1, ht1, hcap1⟩ := support_divDiff_1 (hQ (σ 1)) hα1
  obtain ⟨hd2, ht2, hu2, hcap2⟩ := support_divDiff_2 (hQ (σ 2)) hα2
  have hsum1 : (s (σ 0)).1 + (s (σ 1)).1 + (s (σ 2)).1 = (s 0).1 + (s 1).1 + (s 2).1 := by
    have := Equiv.sum_comp σ (fun i => (s i).1)
    simpa [Fin.sum_univ_three] using this
  have hsum2 : (s (σ 0)).2.1 + (s (σ 1)).2.1 + (s (σ 2)).2.1 =
      (s 0).2.1 + (s 1).2.1 + (s 2).2.1 := by
    have := Equiv.sum_comp σ (fun i => (s i).2.1)
    simpa [Fin.sum_univ_three] using this
  have hsum3 : (s (σ 0)).2.2 + (s (σ 1)).2.2 + (s (σ 2)).2.2 =
      (s 0).2.2 + (s 1).2.2 + (s 2).2.2 := by
    have := Equiv.sum_comp σ (fun i => (s i).2.2)
    simpa [Fin.sum_univ_three] using this
  rw [hα_eq]
  simp only [Cap3, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply] at hcap0 hcap1 hcap2 ⊢
  refine ⟨by omega, by omega, by omega⟩

end Bezoutian

/-! ## Section 3: Local Power Witness and Top-Coefficient Extraction -/

section LocalExtraction

variable {K : Type*} [Field K]

/-- Linear functional extracting the coefficient of `(X₀ - a₀)^{N-1} (X₁ - a₁)^{N-1} (X₂ - a₂)^{N-1}`
in the shifted monomial basis around `a`. -/
def extractTopCoeff (a : Fin 3 → K) (N : ℕ) : MvPolynomial (Fin 3) K →ₗ[K] K :=
  (MvPolynomial.lcoeff K
    (Finsupp.single 0 (N - 1) + Finsupp.single 1 (N - 1) + Finsupp.single 2 (N - 1))).comp
    (translateEquiv a).toLinearMap

lemma extractTopCoeff_eq_zero_of_mem_J (a : Fin 3 → K) {N : ℕ} (hN : 1 ≤ N)
    {h : MvPolynomial (Fin 3) K}
    (hh : h ∈ Ideal.span ({(X 0 - C (a 0)) ^ N, (X 1 - C (a 1)) ^ N, (X 2 - C (a 2)) ^ N} :
      Set (MvPolynomial (Fin 3) K))) :
    extractTopCoeff a N h = 0 := by
  let topExp : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (N - 1) + Finsupp.single 1 (N - 1) + Finsupp.single 2 (N - 1)
  have htop_lt : ∀ i : Fin 3, topExp i < N := fun i => by
    fin_cases i <;> simp [topExp] <;> omega
  have hgen : ∀ i : Fin 3, ∀ q : MvPolynomial (Fin 3) K,
      extractTopCoeff a N (q * (X i - C (a i)) ^ N) = 0 := fun i q => by
    change (translateEquiv a (q * (X i - C (a i)) ^ N)).coeff topExp = 0
    rw [map_mul, map_pow, translateEquiv_X_sub_C, X, monomial_pow,
      coeff_mul_monomial']
    refine ite_eq_right fun hle => ?_
    have hli := hle i
    simp [Finsupp.smul_single] at hli
    have := htop_lt i
    omega
  have hmem_all : ∀ x ∈ Ideal.span ({(X 0 - C (a 0)) ^ N, (X 1 - C (a 1)) ^ N, (X 2 - C (a 2)) ^ N} :
      Set (MvPolynomial (Fin 3) K)), ∀ r : MvPolynomial (Fin 3) K,
      extractTopCoeff a N (r * x) = 0 := by
    intro x hx
    refine Submodule.span_induction
      (p := fun y _ => ∀ r : MvPolynomial (Fin 3) K, extractTopCoeff a N (r * y) = 0)
      ?_ (fun r => by rw [mul_zero, map_zero])
      (fun y z _ _ hy hz r => by rw [mul_add, map_add, hy r, hz r, add_zero])
      (fun c y _ hy r => by
        change extractTopCoeff a N (r * (c * y)) = 0
        rw [← mul_assoc]; exact hy (r * c)) hx
    rintro _ (rfl | rfl | rfl) r
    · exact hgen 0 r
    · exact hgen 1 r
    · exact hgen 2 r
  simpa using hmem_all h hh 1

lemma coeff_zero_eq_eval_zero (p : MvPolynomial (Fin 3) K) :
    p.coeff 0 = eval (0 : Fin 3 → K) p := by
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  by_cases h0 : (0 : Fin 3 →₀ ℕ) ∈ p.support
  · rw [Finset.sum_eq_single (0 : Fin 3 →₀ ℕ)]
    · simp
    · intro m _ hm0
      rw [eval_monomial]
      have hex : ∃ i : Fin 3, m i ≠ 0 := by
        by_contra h; push Not at h
        exact hm0 (Finsupp.ext h)
      obtain ⟨i, hi⟩ := hex
      have hprod0 : (m.prod fun j k => (0 : Fin 3 → K) j ^ k) = 0 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hprod0, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [notMem_support_iff.mp h0]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := fun h => h0 (h ▸ hm)
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, m i ≠ 0 := by
      by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

lemma extractTopCoeff_s_pow_mul (a : Fin 3 → K) {N : ℕ} (s : MvPolynomial (Fin 3) K) :
    extractTopCoeff a N
      (s ^ 3 * ((X 0 - C (a 0)) * (X 1 - C (a 1)) * (X 2 - C (a 2))) ^ (N - 1)) =
      (eval a s) ^ 3 := by
  let topExp : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (N - 1) + Finsupp.single 1 (N - 1) + Finsupp.single 2 (N - 1)
  change (translateEquiv a
    (s ^ 3 * ((X 0 - C (a 0)) * (X 1 - C (a 1)) * (X 2 - C (a 2))) ^ (N - 1))).coeff topExp = _
  rw [map_mul, map_pow, map_pow, map_mul, map_mul,
    translateEquiv_X_sub_C, translateEquiv_X_sub_C, translateEquiv_X_sub_C]
  have hmon : ((X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) K) ^ (N - 1)) =
      monomial topExp (1 : K) := by
    rw [mul_pow, mul_pow, X, X, X, monomial_pow, monomial_pow, monomial_pow,
      monomial_mul_monomial, monomial_mul_monomial]
    simp [topExp, Finsupp.smul_single]
  rw [hmon]
  have hcoeff : ((translateEquiv a s) ^ 3 * monomial topExp (1 : K)).coeff (0 + topExp) =
      ((translateEquiv a s) ^ 3).coeff 0 * 1 := coeff_mul_monomial _ _ _ _
  rw [zero_add, mul_one] at hcoeff
  rw [hcoeff, coeff_zero_eq_eval_zero, map_pow, eval_zero_translateEquiv]

/-- Off-diagonal vanishing: if `b ≠ a` and `A *ᵥ (X - b) = (s * (X_i - a_i)^N)_i`, then
`A.det ∈ Ideal.span {(X 0 - a 0)^N, (X 1 - a 1)^N, (X 2 - a 2)^N}`. -/
lemma det_mem_J_of_ne (a b : Fin 3 → K) (hba : b ≠ a) {N : ℕ}
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K))
    (s : MvPolynomial (Fin 3) K)
    (hEq : ∀ i : Fin 3, ∑ j : Fin 3, A i j * (X j - C (b j)) = s * (X i - C (a i)) ^ N) :
    A.det ∈ Ideal.span ({(X 0 - C (a 0)) ^ N, (X 1 - C (a 1)) ^ N, (X 2 - C (a 2)) ^ N} :
      Set (MvPolynomial (Fin 3) K)) := by
  let y : Fin 3 → MvPolynomial (Fin 3) K := fun i => X i - C (a i)
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span ({y 0 ^ N, y 1 ^ N, y 2 ^ N} : Set _)
  have hy_mem : ∀ i : Fin 3, y i ^ N ∈ J := fun i => by
    fin_cases i
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  have hex : ∃ k : Fin 3, b k ≠ a k := by
    by_contra h; push Not at h; exact hba (funext h)
  obtain ⟨k, hk⟩ := hex
  have hdet_mul : A.det * (X k - C (b k)) ∈ J := by
    have hmul : A.det * (X k - C (b k)) =
        ∑ i : Fin 3, (A.adjugate k i * s) * y i ^ N := by
      have hadj : ∀ j : Fin 3, (A.adjugate * A) k j = if k = j then A.det else 0 := fun j => by
        rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      have h1 : A.det * (X k - C (b k)) =
          ∑ j : Fin 3, (A.adjugate * A) k j * (X j - C (b j)) := by
        simp_rw [hadj]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk.symm]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [h1]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← hEq i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    exact Ideal.sum_mem J fun i _ => Ideal.mul_mem_left J (A.adjugate k i * s) (hy_mem i)
  let c : K := a k - b k
  have hc : c ≠ 0 := sub_ne_zero.mpr hk.symm
  have hshift : X k - C (b k) = y k + C c := by
    dsimp only [y, c]; rw [map_sub]; ring
  rw [hshift] at hdet_mul
  let u : MvPolynomial (Fin 3) K :=
    C c⁻¹ * ∑ m ∈ Finset.range N, (1 : MvPolynomial (Fin 3) K) ^ (N - 1 - m) * (-C c⁻¹ * y k) ^ m
  have hu_mul : (y k + C c) * u = 1 - (-C c⁻¹ * y k) ^ N := by
    have h1 : (y k + C c) * C c⁻¹ = 1 - (-C c⁻¹ * y k) := by
      rw [add_mul, ← map_mul, mul_inv_cancel₀ hc, map_one]; ring
    dsimp only [u]
    rw [← mul_assoc, h1, telescoping_pow (1 : MvPolynomial (Fin 3) K) (-C c⁻¹ * y k) N, one_pow]
  have hdet_eq : A.det = (A.det * (y k + C c)) * u + (A.det * (-C c⁻¹) ^ N) * y k ^ N := by
    calc A.det = A.det * (1 - (-C c⁻¹ * y k) ^ N) + A.det * (-C c⁻¹ * y k) ^ N := by ring
      _ = A.det * ((y k + C c) * u) + A.det * ((-C c⁻¹) ^ N * y k ^ N) := by rw [hu_mul, mul_pow]
      _ = (A.det * (y k + C c)) * u + (A.det * (-C c⁻¹) ^ N) * y k ^ N := by ring
  rw [hdet_eq]
  exact Ideal.add_mem J (Ideal.mul_mem_right u J hdet_mul)
    (Ideal.mul_mem_left J (A.det * (-C c⁻¹) ^ N) (hy_mem k))

private lemma mem_span_triple_iff {A : Type*} [CommRing A] (q₀ q₁ q₂ x : A) :
    x ∈ Ideal.span ({q₀, q₁, q₂} : Set A) ↔ ∃ c₀ c₁ c₂ : A, x = c₀ * q₀ + c₁ * q₁ + c₂ * q₂ := by
  constructor
  · intro hx
    rw [Ideal.mem_span_insert] at hx
    obtain ⟨c₀, y, hy, rfl⟩ := hx
    rw [Ideal.mem_span_insert] at hy
    obtain ⟨c₁, z, hz, rfl⟩ := hy
    rw [Ideal.mem_span_singleton] at hz
    obtain ⟨c₂, rfl⟩ := hz
    exact ⟨c₀, c₁, c₂, by ring⟩
  · rintro ⟨c₀, c₁, c₂, rfl⟩
    exact Ideal.add_mem _
      (Ideal.add_mem _
        (Ideal.mul_mem_left _ c₀ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ c₁ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ c₂ (Ideal.subset_span (by simp)))

/-- Minimal-prime localization power witness: if `ker(eval a)` is a minimal prime of
`Ideal.span {Q 0, Q 1, Q 2}`, then there exist `N ≥ 1`, `s` with `eval a s ≠ 0`, and a `3 × 3`
matrix `C_mat` such that `s * (X i - C (a i))^N = ∑ l, C_mat i l * Q l`. -/
lemma minimal_prime_local_power (Q : Fin 3 → MvPolynomial (Fin 3) K) (a : Fin 3 → K)
    (hmin : (Ideal.span ({Q 0, Q 1, Q 2} : Set (MvPolynomial (Fin 3) K))).IsMinimalPrime
      (RingHom.ker (eval a))) :
    ∃ (N : ℕ) (s : MvPolynomial (Fin 3) K)
      (C_mat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K)),
      1 ≤ N ∧ eval a s ≠ 0 ∧
      ∀ i : Fin 3, s * (X i - C (a i)) ^ N = ∑ l : Fin 3, C_mat i l * Q l := by
  let R := MvPolynomial (Fin 3) K
  let I : Ideal R := Ideal.span ({Q 0, Q 1, Q 2} : Set R)
  let M : Ideal R := RingHom.ker (eval a)
  have hM_max : M.IsMaximal := by
    have hsurj : Function.Surjective (eval a : R →+* K) := fun c => ⟨C c, eval_C c⟩
    exact RingHom.ker_isMaximal_of_surjective (eval a) hsurj
  have : M.IsPrime := hM_max.isPrime
  let R_M := Localization.AtPrime M
  let ι : R →+* R_M := algebraMap R R_M
  let I_M : Ideal R_M := I.map ι
  let M_M : Ideal R_M := M.map ι
  have hrad : M_M ≤ I_M.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hIP, hP_prime⟩ => ?_
    have hP_comap_prime : (P.comap ι).IsPrime := Ideal.IsPrime.comap ι
    have hI_le : I ≤ P.comap ι := (Ideal.map_le_iff_le_comap.mp hIP)
    have hP_le_M : P.comap ι ≤ M := by
      intro x hx
      by_contra hxM
      have hunit : IsUnit (ι x) := IsLocalization.map_units R_M (⟨x, hxM⟩ : M.primeCompl)
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hx hunit)
    have hM_le : M ≤ P.comap ι := hmin.2 ⟨hP_comap_prime, hI_le⟩ hP_le_M
    exact Ideal.map_le_iff_le_comap.mpr hM_le
  have hpow : ∀ i : Fin 3, ∃ (n : ℕ) (t : R), eval a t ≠ 0 ∧ t * (X i - C (a i)) ^ n ∈ I := by
    intro i
    have hxi_M : X i - C (a i) ∈ M := by
      rw [RingHom.mem_ker, map_sub, eval_X, eval_C, sub_self]
    have hrad_i : ι (X i - C (a i)) ∈ I_M.radical := hrad (Ideal.mem_map_of_mem ι hxi_M)
    obtain ⟨n, hn⟩ := hrad_i
    rw [← map_pow] at hn
    rw [IsLocalization.mem_map_algebraMap_iff M.primeCompl R_M] at hn
    obtain ⟨⟨⟨y, hyI⟩, ⟨t, htM⟩⟩, hty⟩ := hn
    have hinj : Function.Injective ι :=
      IsLocalization.injective R_M (M := M.primeCompl) (fun x hx => mem_nonZeroDivisors_of_ne_zero
        (fun h0 => hx (h0 ▸ M.zero_mem)))
    have hteq : t * (X i - C (a i)) ^ n = y := hinj (by
      rw [map_mul, mul_comm]; exact hty)
    refine ⟨n, t, ?_, hteq ▸ hyI⟩
    intro h0; exact htM (RingHom.mem_ker.mpr h0)
  choose n t ht_ne ht_mem using hpow
  let N : ℕ := max 1 (max (n 0) (max (n 1) (n 2)))
  let s : R := t 0 * t 1 * t 2
  have hs_ne : eval a s ≠ 0 := by
    simp only [s, map_mul]
    exact mul_ne_zero (mul_ne_zero (ht_ne 0) (ht_ne 1)) (ht_ne 2)
  have hmem_I : ∀ i : Fin 3, s * (X i - C (a i)) ^ N ∈ I := fun i => by
    have hni : n i ≤ N := by
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hpow_dvd : (X i - C (a i)) ^ n i ∣ (X i - C (a i)) ^ N := pow_dvd_pow _ hni
    have ht_dvd : t i ∣ s := by
      fin_cases i
      · change t 0 ∣ t 0 * t 1 * t 2; exact ⟨t 1 * t 2, by ring⟩
      · change t 1 ∣ t 0 * t 1 * t 2; exact ⟨t 0 * t 2, by ring⟩
      · change t 2 ∣ t 0 * t 1 * t 2; exact ⟨t 0 * t 1, by ring⟩
    obtain ⟨u, hu⟩ := ht_dvd
    obtain ⟨v, hv⟩ := hpow_dvd
    have heq : s * (X i - C (a i)) ^ N = (u * v) * (t i * (X i - C (a i)) ^ n i) := by
      rw [hu, hv]; ring
    rw [heq]
    exact Ideal.mul_mem_left I (u * v) (ht_mem i)
  have hex_row : ∀ i : Fin 3, ∃ c : Fin 3 → R,
      s * (X i - C (a i)) ^ N = ∑ l : Fin 3, c l * Q l := fun i => by
    obtain ⟨c₀, c₁, c₂, hci⟩ := (mem_span_triple_iff (Q 0) (Q 1) (Q 2) _).mp (hmem_I i)
    exact ⟨![c₀, c₁, c₂], by rw [Fin.sum_univ_three]; exact hci⟩
  choose C_mat hC_mat using hex_row
  exact ⟨N, s, C_mat, le_max_left 1 _, hs_ne, hC_mat⟩

end LocalExtraction

/-! ## Section 4: Separable Base Change and Main Three-Cap Bezoutian Spanning Theorem -/

section MainTheorem

/-- For any finite separable field extension `A / E` with `d = [A : E]` and `K = AlgebraicClosure E`,
there are `d` distinct `E`-embeddings `σ : Fin d → (A →ₐ[E] K)` whose `K`-linear span contains
every `E`-linear functional `A →ₗ[E] E` (post-composed with `algebraMap E K`). -/
lemma exists_algHom_decomp {E A : Type*} [Field E] [Field A] [Algebra E A]
    [FiniteDimensional E A] [Algebra.IsSeparable E A] :
    let K := AlgebraicClosure E
    let d := Module.finrank E A
    ∃ σ : Fin d → (A →ₐ[E] K),
      Function.Injective σ ∧
      ∀ ℓ : A →ₗ[E] E, ∃ c : Fin d → K,
        ∀ x : A, algebraMap E K (ℓ x) = ∑ i : Fin d, c i * σ i x := by
  intro K d
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E A
  let bα := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := E) α)
  let eTop : IntermediateField.adjoin E ({α} : Set A) ≃ₐ[E] A :=
    (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  let pb : PowerBasis E A := bα.map eTop
  have hpb_dim : pb.dim = d := pb.finrank.symm
  let p : Polynomial E := minpoly E pb.gen
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable E pb.gen
  have hp_deg : p.natDegree = d := by
    rw [pb.natDegree_minpoly, hpb_dim]
  let pK : Polynomial K := p.map (algebraMap E K)
  have hpK_splits : pK.Splits := IsAlgClosed.splits pK
  have hpK_sep : pK.Separable := hp_sep.map
  have hpK_deg : pK.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E K).injective, hp_deg]
  have hpK_nodup : pK.roots.Nodup := Polynomial.nodup_roots hpK_sep
  have hpK_card : pK.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hpK_nodup, hpK_splits.natDegree_eq_card_roots.symm, hpK_deg]
  let eRoot : Fin d ≃ pK.roots.toFinset :=
    (Fintype.equivFinOfCardEq (by simp [hpK_card])).symm
  let r : Fin d → K := fun i => (eRoot i).1
  have hr_inj : Function.Injective r := fun i j hij =>
    eRoot.injective (Subtype.ext hij)
  have hr_root : ∀ i : Fin d, Polynomial.aeval (r i) p = 0 := fun i => by
    have hmem : r i ∈ pK.roots := Multiset.mem_toFinset.mp (eRoot i).2
    have h0 : pK.IsRoot (r i) := Polynomial.isRoot_of_mem_roots hmem
    rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at h0
  let σ : Fin d → (A →ₐ[E] K) := fun i => pb.lift (r i) (hr_root i)
  have hσ_gen : ∀ i : Fin d, σ i pb.gen = r i := fun i => pb.lift_gen (r i) (hr_root i)
  have hσ_inj : Function.Injective σ := fun i j hij =>
    hr_inj (by rw [← hσ_gen i, ← hσ_gen j, hij])
  have hli : LinearIndependent K (fun i : Fin d => (σ i).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap E A K).comp σ hσ_inj
  -- Compute `finrank K (A →ₗ[E] K) = d` using `pb.basis`.
  let evEquiv : (A →ₗ[E] K) ≃ₗ[K] (Fin pb.dim → K) :=
    { toFun := fun f j => f (pb.basis j)
      invFun := fun v => pb.basis.constr E v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => pb.basis.ext fun j => by
        change (pb.basis.constr E (fun k => f (pb.basis k))) (pb.basis j) = f (pb.basis j)
        rw [Module.Basis.constr_basis]
      right_inv := fun v => funext fun j => by
        change (pb.basis.constr E v) (pb.basis j) = v j
        rw [Module.Basis.constr_basis] }
  have hfinrank : Module.finrank K (A →ₗ[E] K) = Fintype.card (Fin d) := by
    rw [evEquiv.finrank_eq, Module.finrank_fin_fun, Fintype.card_fin, hpb_dim]
  have : FiniteDimensional K (A →ₗ[E] K) := evEquiv.symm.finiteDimensional
  have : Nonempty (Fin d) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hspan : Submodule.span K (Set.range (fun i : Fin d => (σ i).toLinearMap)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hfinrank.symm
  refine ⟨σ, hσ_inj, fun ℓ => ?_⟩
  let ℓK : A →ₗ[E] K := (Algebra.linearMap E K).comp ℓ
  have hmem : ℓK ∈ Submodule.span K (Set.range (fun i : Fin d => (σ i).toLinearMap)) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine ⟨fun i => c i, fun x => ?_⟩
  have hx := LinearMap.congr_fun hc.symm x
  simpa [ℓK, Finsupp.sum_fintype, LinearMap.smul_apply, smul_eq_mul] using hx

/-- Lifting a minimal prime `m` of `Ideal.span {P 0, P 1, P 2}` along `E ↪ K = AlgebraicClosure E`:
for every `E`-embedding `σ : (E[X₀, X₁, X₂] ⧸ m) →ₐ[E] K`, the maximal ideal `ker(eval a_σ)` is
a minimal prime of `Ideal.span {φ (P 0), φ (P 1), φ (P 2)}`. -/
lemma isMinimalPrime_eval_ker_of_isMinimalPrime {E : Type*} [Field E]
    (m : Ideal (MvPolynomial (Fin 3) E)) [m.IsMaximal]
    (P : Fin 3 → MvPolynomial (Fin 3) E)
    (hmin : (Ideal.span ({P 0, P 1, P 2} : Set (MvPolynomial (Fin 3) E))).IsMinimalPrime m)
    (σ : (MvPolynomial (Fin 3) E ⧸ m) →ₐ[E] AlgebraicClosure E) :
    let K := AlgebraicClosure E
    let φ : MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) K := MvPolynomial.map (algebraMap E K)
    let a : Fin 3 → K := fun j => σ (Ideal.Quotient.mk m (X j))
    (Ideal.span ({φ (P 0), φ (P 1), φ (P 2)} : Set (MvPolynomial (Fin 3) K))).IsMinimalPrime
      (RingHom.ker (eval a)) := by
  intro K φ a
  let R_E := MvPolynomial (Fin 3) E
  let R_K := MvPolynomial (Fin 3) K
  let I : Ideal R_E := Ideal.span ({P 0, P 1, P 2} : Set R_E)
  let I_K : Ideal R_K := Ideal.span ({φ (P 0), φ (P 1), φ (P 2)} : Set R_K)
  let M : Ideal R_K := RingHom.ker (eval a)
  have heval_φ : ∀ f : R_E, eval a (φ f) = σ (Ideal.Quotient.mk m f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [map_C, eval_C]
      change algebraMap E K c = σ (algebraMap E (R_E ⧸ m) c)
      rw [σ.commutes]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf => simp [map_mul, φ, map_X, eval_X, a, hf]
  have hM_comap : M.comap φ = m := by
    ext f
    rw [Ideal.mem_comap, RingHom.mem_ker, heval_φ]
    let : Field (R_E ⧸ m) := Ideal.Quotient.field m
    rw [map_eq_zero_iff σ σ.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hM_max : M.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (eval a) (fun c => ⟨C c, eval_C c⟩)
  have hI_le_M : I_K ≤ M := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · change P 0 ∈ M.comap φ; rw [hM_comap]; exact hmin.1.2 (Ideal.subset_span (by simp))
    · change P 1 ∈ M.comap φ; rw [hM_comap]; exact hmin.1.2 (Ideal.subset_span (by simp))
    · change P 2 ∈ M.comap φ; rw [hM_comap]; exact hmin.1.2 (Ideal.subset_span (by simp))
  refine ⟨⟨hM_max.isPrime, hI_le_M⟩, fun Q ⟨hQ_prime, hIQ⟩ hQM => ?_⟩
  have hI_le_Qcomap : I ≤ Q.comap φ := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · exact hIQ (Ideal.subset_span (by simp))
    · exact hIQ (Ideal.subset_span (by simp))
    · exact hIQ (Ideal.subset_span (by simp))
  have hQcomap_le_m : Q.comap φ ≤ m := by
    rw [← hM_comap]; exact Ideal.comap_mono hQM
  have hQcomap_eq : Q.comap φ = m :=
    le_antisymm hQcomap_le_m (hmin.2 ⟨Ideal.IsPrime.comap φ, hI_le_Qcomap⟩ hQcomap_le_m)
  -- `R_K ⧸ Q` is an integral domain that is integral over the field `R_E ⧸ m`, hence a field!
  let : Field (R_E ⧸ m) := Ideal.Quotient.field m
  have : Q.IsPrime := hQ_prime
  have : IsDomain (R_K ⧸ Q) := Ideal.Quotient.isDomain Q
  let ψ : (R_E ⧸ m) →+* (R_K ⧸ Q) :=
    Ideal.Quotient.lift m ((Ideal.Quotient.mk Q).comp φ) fun x hx => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hQcomap_eq] at hx
      exact hx
  let : Algebra (R_E ⧸ m) (R_K ⧸ Q) := ψ.toAlgebra
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ
  have : Algebra.IsIntegral (R_E ⧸ m) (R_K ⧸ Q) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction g using MvPolynomial.induction_on with
    | C c =>
      have hc_int : IsIntegral E c := Algebra.IsIntegral.isIntegral c
      obtain ⟨q, hq_mon, hq_eval⟩ := hc_int
      let ιE : E →+* (R_E ⧸ m) := (Ideal.Quotient.mk m).comp C
      refine ⟨q.map ιE, hq_mon.map ιE, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (R_E ⧸ m) (R_K ⧸ Q)).comp ιE =
          ((Ideal.Quotient.mk Q).comp C).comp (algebraMap E K) := by
        ext e
        change ψ (Ideal.Quotient.mk m (C e)) = Ideal.Quotient.mk Q (C (algebraMap E K e))
        change Ideal.Quotient.mk Q (φ (C e)) = _
        rw [map_C]
      rw [hcomp]
      change Polynomial.eval₂ (((Ideal.Quotient.mk Q).comp C).comp (algebraMap E K))
        (((Ideal.Quotient.mk Q).comp C) c) q = 0
      rw [← Polynomial.hom_eval₂, hq_eval, map_zero]
    | add g₁ g₂ h₁ h₂ => exact h₁.add h₂
    | mul_X g i hg =>
      have hXi : IsIntegral (R_E ⧸ m) (Ideal.Quotient.mk Q (X i)) := by
        have heq : Ideal.Quotient.mk Q (X i) = algebraMap (R_E ⧸ m) (R_K ⧸ Q) (Ideal.Quotient.mk m (X i)) := by
          change Ideal.Quotient.mk Q (X i) = Ideal.Quotient.mk Q (φ (X i))
          rw [map_X]
        rw [heq]; exact isIntegral_algebraMap
      rw [map_mul]; exact hg.mul hXi
  have hfield : IsField (R_K ⧸ Q) :=
    (Algebra.IsIntegral.isField_iff_isField hψ_inj).mp (Field.toIsField (R_E ⧸ m))
  have hQ_max : Q.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient Q).mpr hfield
  exact (hQ_max.eq_of_le hM_max.ne_top hQM).ge

/-- **Main Three-Cap Bezoutian Spanning Theorem (`Proposition A.6`):**
If `m ⊆ E[X₀, X₁, X₂]` is a maximal ideal whose residue field `A = E[X₀, X₁, X₂] ⧸ m` is finite
separable over `E`, and `P₀, P₁, P₂ ∈ E[X₀, X₁, X₂]` have 3-cap supports summing to at most
`L0 + (3, 2, 1)` and isolate `m` as a minimal prime of `Ideal.span {P₀, P₁, P₂}`, then the images
of the monomials in `Cap3 L0.1 L0.2.1 L0.2.2` span `A` over `E`. -/
theorem support3Cap3_spans_of_isMinimalPrime {E : Type*} [Field E]
    (m : Ideal (MvPolynomial (Fin 3) E)) [m.IsMaximal]
    [Module.Finite E (MvPolynomial (Fin 3) E ⧸ m)]
    [Algebra.IsSeparable E (MvPolynomial (Fin 3) E ⧸ m)]
    (L0 : ℕ × ℕ × ℕ) (s : Fin 3 → ℕ × ℕ × ℕ)
    (P : Fin 3 → MvPolynomial (Fin 3) E)
    (hs1 : (s 0).1 + (s 1).1 + (s 2).1 ≤ L0.1 + 3)
    (hs2 : (s 0).2.1 + (s 1).2.1 + (s 2).2.1 ≤ L0.2.1 + 2)
    (hs3 : (s 0).2.2 + (s 1).2.2 + (s 2).2.2 ≤ L0.2.2 + 1)
    (hP : ∀ i, ∀ α ∈ (P i).support, α ∈ Cap3 (s i).1 (s i).2.1 (s i).2.2)
    (hmin : (Ideal.span ({P 0, P 1, P 2} : Set (MvPolynomial (Fin 3) E))).IsMinimalPrime m) :
    Submodule.span E
      ((fun α => Ideal.Quotient.mk m (monomial α (1 : E))) '' Cap3 L0.1 L0.2.1 L0.2.2) = ⊤ := by
  let A := MvPolynomial (Fin 3) E ⧸ m
  let : Field A := Ideal.Quotient.field m
  let S : Submodule E A :=
    Submodule.span E ((fun α => Ideal.Quotient.mk m (monomial α (1 : E))) '' Cap3 L0.1 L0.2.1 L0.2.2)
  by_contra hS_ne_top
  -- Build a nonzero `E`-linear functional `ℓ : A →ₗ[E] E` vanishing on `S`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hW_ne_bot : W ≠ ⊥ := fun hbot =>
    hS_ne_top (by simpa [hbot] using hW.codisjoint.eq_top)
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  let bW := Module.Basis.ofVectorSpace E W
  have hw₀_repr_ne : ∃ j, bW.repr ⟨w₀, hw₀_mem⟩ j ≠ 0 := by
    by_contra h; push Not at h
    have h0 : (⟨w₀, hw₀_mem⟩ : W) = 0 := bW.repr.injective (Finsupp.ext fun j => by simpa using h j)
    exact hw₀_ne (congr_arg Subtype.val h0)
  obtain ⟨j₀, hj₀⟩ := hw₀_repr_ne
  let projW : A →ₗ[E] W := W.projectionOnto S hW.symm
  let ℓ : A →ₗ[E] E := ((Finsupp.lapply j₀).comp bW.repr.toLinearMap).comp projW
  have hℓ_S : ∀ x ∈ S, ℓ x = 0 := fun x hx => by
    change (bW.repr (W.projectionOnto S hW.symm x)) j₀ = 0
    have h0 : W.projectionOnto S hW.symm x = 0 :=
      Submodule.projectionOnto_apply_right hW.symm ⟨x, hx⟩
    rw [h0, map_zero, Finsupp.zero_apply]
  have hℓ_ne : ℓ w₀ ≠ 0 := by
    change (bW.repr (W.projectionOnto S hW.symm (⟨w₀, hw₀_mem⟩ : W))) j₀ ≠ 0
    have h1 : W.projectionOnto S hW.symm (⟨w₀, hw₀_mem⟩ : W) = ⟨w₀, hw₀_mem⟩ :=
      Submodule.projectionOnto_apply_left hW.symm ⟨w₀, hw₀_mem⟩
    rw [h1]
    exact hj₀
  -- Decompose `algebraMap E K ∘ ℓ` in terms of the `d` distinct `E`-embeddings `σ : Fin d → (A →ₐ[E] K)`.
  let K := AlgebraicClosure E
  let d := Module.finrank E A
  obtain ⟨σ, hσ_inj, hσ_decomp⟩ := exists_algHom_decomp (E := E) (A := A)
  obtain ⟨c, hc⟩ := hσ_decomp ℓ
  have hex_c : ∃ i₀ : Fin d, c i₀ ≠ 0 := by
    by_contra h; push Not at h
    have h0 : algebraMap E K (ℓ w₀) = 0 := by
      rw [hc w₀]; exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]
    exact hℓ_ne ((map_eq_zero_iff (algebraMap E K) (algebraMap E K).injective).mp h0)
  obtain ⟨i₀, hi₀⟩ := hex_c
  let φ : MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) K := MvPolynomial.map (algebraMap E K)
  let Q : Fin 3 → MvPolynomial (Fin 3) K := fun l => φ (P l)
  have hQ_supp : ∀ l, ∀ α ∈ (Q l).support, α ∈ Cap3 (s l).1 (s l).2.1 (s l).2.2 := fun l α hα =>
    hP l α (MvPolynomial.support_map_subset (algebraMap E K) (P l) hα)
  let a : Fin d → (Fin 3 → K) := fun i j => σ i (Ideal.Quotient.mk m (X j))
  have ha_inj : Function.Injective a := fun i j hij => by
    apply hσ_inj
    refine AlgHom.ext fun x => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C r =>
      change σ i (algebraMap E A r) = σ j (algebraMap E A r)
      rw [AlgHom.commutes, AlgHom.commutes]
    | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X f k hf =>
      simp only [map_mul, hf]
      have hk : σ i (Ideal.Quotient.mk m (X k)) = σ j (Ideal.Quotient.mk m (X k)) :=
        congr_fun hij k
      rw [hk]
  have ha_mon : ∀ (i : Fin d) (α : Fin 3 →₀ ℕ),
      σ i (Ideal.Quotient.mk m (monomial α (1 : E))) = eval (a i) (monomial α (1 : K)) := fun i α => by
    rw [monomial_eq, map_one, one_mul, monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp [a, map_pow]
  have hQ_zero : ∀ (i : Fin d) (l : Fin 3), eval (a i) (Q l) = 0 := fun i l => by
    have hev : eval (a i) (φ (P l)) = σ i (Ideal.Quotient.mk m (P l)) := by
      induction (P l) using MvPolynomial.induction_on with
      | C r =>
        rw [map_C, eval_C]
        change algebraMap E K r = σ i (algebraMap E A r)
        rw [AlgHom.commutes]
      | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X f k hf => simp [map_mul, φ, map_X, eval_X, a, hf]
    rw [hev]
    have hPl_m : P l ∈ m := hmin.1.2 (Ideal.subset_span (by fin_cases l <;> simp))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hPl_m, map_zero]
  -- Apply local minimal-prime power witness at `a i₀`.
  have hmin_K := isMinimalPrime_eval_ker_of_isMinimalPrime m P hmin (σ i₀)
  obtain ⟨N, sw, C_mat, hN, hsw_ne, hC_eq⟩ := minimal_prime_local_power Q (a i₀) hmin_K
  let B := bezoutian Q
  have hB_supp := support_bezoutian hs1 hs2 hs3 hQ_supp
  -- Define `Ψ : R_K →ₗ[K] K` by `h ↦ extractTopCoeff (a i₀) N (C_mat.det * h)`.
  let Ψ : MvPolynomial (Fin 3) K →ₗ[K] K :=
    (extractTopCoeff (a i₀) N).comp (LinearMap.mulLeft K C_mat.det)
  -- Check `Ψ (eval (C ∘ a i) B)`: nonzero at `i = i₀`, zero at `i ≠ i₀`!
  have hΨ_eval : ∀ i : Fin d,
      Ψ (eval (fun k => C (a i k)) B) = if i = i₀ then (eval (a i₀) sw) ^ 3 else 0 := by
    intro i
    let D_mat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
      Matrix.of fun l j => eval (fun k => C (a i k)) (divDiff (Q l) j)
    let A_mat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) := C_mat * D_mat
    have hdet_eq : C_mat.det * eval (fun k => C (a i k)) B = A_mat.det := by
      rw [eval_bezoutian]
      exact (Matrix.det_mul C_mat D_mat).symm
    change extractTopCoeff (a i₀) N (C_mat.det * eval (fun k => C (a i k)) B) = _
    rw [hdet_eq]
    have hA_mulVec : ∀ r : Fin 3,
        ∑ j : Fin 3, A_mat r j * (X j - C (a i j)) = sw * (X r - C (a i₀ r)) ^ N := fun r => by
      simp_rw [A_mat, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin 3,
          ∑ j : Fin 3, C_mat r l * D_mat l j * (X j - C (a i j)) = C_mat r l * Q l := fun l => by
        have hid := eval_divDiff_identity (Q l) (a i)
        rw [hQ_zero i l, map_zero, sub_zero] at hid
        calc ∑ j : Fin 3, C_mat r l * D_mat l j * (X j - C (a i j))
            = C_mat r l * ∑ j : Fin 3, (X j - C (a i j)) * D_mat l j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = C_mat r l * Q l := by
              rw [show (∑ j : Fin 3, (X j - C (a i j)) * D_mat l j) = Q l from hid]
      simp_rw [hinner]
      exact (hC_eq r).symm
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      let y : Fin 3 → MvPolynomial (Fin 3) K := fun j => X j - C (a i j)
      let M₂ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) K) :=
        Matrix.diagonal (fun j => sw * y j ^ (N - 1))
      have hM₂_mul : ∀ r : Fin 3,
          ∑ j : Fin 3, M₂ r j * y j = sw * y r ^ N := fun r => by
        rw [Finset.sum_eq_single r]
        · simp only [M₂, Matrix.diagonal_apply_eq]
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
        · intro j _ hjr; simp [M₂, Matrix.diagonal_apply_ne _ hjr.symm]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      have hdiff_mem := det_sub_det_mem_span_of_mulVec_eq (a i) A_mat M₂
        (fun r => (hA_mulVec r).trans (hM₂_mul r).symm)
      have hspan_le : Ideal.span ({∑ j : Fin 3, M₂ 0 j * y j, ∑ j : Fin 3, M₂ 1 j * y j,
          ∑ j : Fin 3, M₂ 2 j * y j} : Set (MvPolynomial (Fin 3) K)) ≤
          Ideal.span ({y 0 ^ N, y 1 ^ N, y 2 ^ N} : Set (MvPolynomial (Fin 3) K)) := by
        rw [Ideal.span_le]
        rintro _ (rfl | rfl | rfl)
        · rw [hM₂_mul 0]; exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
        · rw [hM₂_mul 1]; exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
        · rw [hM₂_mul 2]; exact Ideal.mul_mem_left _ sw (Ideal.subset_span (by simp))
      have hdiff0 : extractTopCoeff (a i) N (A_mat.det - M₂.det) = 0 :=
        extractTopCoeff_eq_zero_of_mem_J (a i) hN (hspan_le hdiff_mem)
      have hM₂_det : M₂.det = sw ^ 3 * (y 0 * y 1 * y 2) ^ (N - 1) := by
        rw [Matrix.det_diagonal, Fin.prod_univ_three, mul_pow, mul_pow]; ring
      have heq_ext : extractTopCoeff (a i) N A_mat.det = extractTopCoeff (a i) N M₂.det :=
        sub_eq_zero.mp (by rw [← map_sub]; exact hdiff0)
      rw [heq_ext, hM₂_det]
      exact extractTopCoeff_s_pow_mul (a i) sw
    · rw [ite_eq_right hi]
      have hne : a i ≠ a i₀ := fun h => hi (ha_inj h)
      exact extractTopCoeff_eq_zero_of_mem_J (a i₀) hN (det_mem_J_of_ne (a i₀) (a i) hne A_mat sw hA_mulVec)
  -- Swap the finite sum over `B.support ⊆ Cap3 L0` and `i : Fin d`: contradiction!
  have hsum_zero : ∑ α ∈ B.support, Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) = 0 := by
    refine Finset.sum_eq_zero fun α hα => ?_
    have hmemS : Ideal.Quotient.mk m (monomial α (1 : E)) ∈ S :=
      Submodule.subset_span ⟨α, hB_supp α hα, rfl⟩
    rw [hℓ_S _ hmemS, map_zero, mul_zero]
  have hsum_nonzero : ∑ α ∈ B.support, Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) =
      c i₀ * (eval (a i₀) sw) ^ 3 := by
    have hexpand : ∀ α ∈ B.support,
        Ψ (B.coeff α) * algebraMap E K (ℓ (Ideal.Quotient.mk m (monomial α 1))) =
        ∑ i : Fin d, c i * (Ψ (B.coeff α) * eval (a i) (monomial α (1 : K))) := fun α _ => by
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha_mon i α]; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hinner : ∀ i : Fin d,
        ∑ α ∈ B.support, c i * (Ψ (B.coeff α) * eval (a i) (monomial α (1 : K))) =
        c i * Ψ (eval (fun k => C (a i k)) B) := fun i => by
      rw [← Finset.mul_sum]
      congr 1
      conv_rhs => rw [B.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hev : eval (fun k => C (a i k)) (monomial α (B.coeff α)) =
          (eval (a i) (monomial α (1 : K))) • (B.coeff α) := by
        rw [eval_monomial, eval_monomial, one_mul, Algebra.smul_def, mul_comm]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        refine Finset.prod_congr rfl fun j _ => by rw [map_pow]; rfl
      rw [hev, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hinner, hΨ_eval]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hii₀; simp [hii₀]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  rw [hsum_zero] at hsum_nonzero
  exact mul_ne_zero hi₀ (pow_ne_zero 3 hsw_ne) hsum_nonzero.symm

end MainTheorem

end
end BezoutianSpan7000
