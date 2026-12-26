-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart038
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace BezoutianSpan7000
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
section KoszulSyzygy
variable {R : Type*} [CommRing R]
def zeroAtVar (i : Fin 3) (p : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  ∑ α ∈ p.support.filter (fun α => α i = 0), monomial α (p.coeff α)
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
    rw [ X, monomial_mul_monomial, one_mul, coeff_monomial]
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
  rw [ X, coeff_monomial_mul']
  refine ite_eq_right fun hle => ?_
  have := hle i
  simp [hα] at this
lemma coeff_mul_X_eq_zero_of_zero (i : Fin 3) (q : MvPolynomial (Fin 3) R)
    {α : Fin 3 →₀ ℕ} (hα : α i = 0) :
    (q * X i).coeff α = 0 := by
  rw [mul_comm]; exact coeff_X_mul_eq_zero_of_zero i q hα
lemma coeff_mul_X_add_single (i : Fin 3) (q : MvPolynomial (Fin 3) R) (α : Fin 3 →₀ ℕ) :
    (q * X i).coeff (α + Finsupp.single i 1) = q.coeff α := by
  rw [ X, coeff_mul_monomial, mul_one]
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
        rw [ X, coeff_mul_monomial']
        split_ifs with hle
        · rw [coeff_zeroAtVar]
          have hsub : ((α - Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ)) 2 ≠ 0 := by simpa using hα2
          rw [ite_eq_right hsub, zero_mul]
        · rfl
      have h1a : (e₁₀ * X 1).coeff α = 0 := by
        rw [ X, coeff_mul_monomial']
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
section Bezoutian
variable {K : Type*} [CommRing K]
def monomDivDiff (m : Fin 3 →₀ ℕ) : Fin 3 → MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K)
  | 0 => ∑ k ∈ Finset.range (m 0),
      C (X 0 ^ (m 0 - 1 - k) * X 1 ^ (m 1) * X 2 ^ (m 2)) * X 0 ^ k
  | 1 => ∑ k ∈ Finset.range (m 1),
      C (X 1 ^ (m 1 - 1 - k) * X 2 ^ (m 2)) * (X 0 ^ (m 0) * X 1 ^ k)
  | 2 => ∑ k ∈ Finset.range (m 2),
      C (X 2 ^ (m 2 - 1 - k)) * (X 0 ^ (m 0) * X 1 ^ (m 1) * X 2 ^ k)
def divDiff (P : MvPolynomial (Fin 3) K) (j : Fin 3) :
    MvPolynomial (Fin 3) (MvPolynomial (Fin 3) K) :=
  ∑ m ∈ P.support, C (C (P.coeff m)) * monomDivDiff m j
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
end Bezoutian
section LocalExtraction
variable {K : Type*} [Field K]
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
section MainTheorem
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
end MainTheorem
end
end BezoutianSpan7000
end
