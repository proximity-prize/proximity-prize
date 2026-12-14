import ProximityPrize.SubmissionLower.UnramFin68
import ProximityPrize.SubmissionLower.Inseparable68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2024 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
-- Adapted from Mathlib/RingTheory/Unramified/Field.lean with the lower benchmark import.
open Algebra Module Polynomial
open scoped TensorProduct

universe u

variable (K A L : Type*) [Field K] [Field L] [CommRing A] [Algebra K A] [Algebra K L]

namespace Algebra.FormallyUnramified

variable [FormallyUnramified K L] [EssFiniteType K L]
theorem range_eq_top_of_isPurelyInseparable
    [IsPurelyInseparable K L] : (algebraMap K L).range = ⊤ := by
  classical
  have : Nontrivial (L ⊗[K] L) := by
    rw [← not_subsingleton_iff_nontrivial, ← rank_zero_iff (R := K), rank_tensorProduct',
      mul_eq_zero, or_self, rank_zero_iff, not_subsingleton_iff_nontrivial]
    infer_instance
  have hn : KaehlerDifferential.ideal K L ≤ nilradical (L ⊗[K] L) := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) x
    have : ExpChar (L ⊗[K] L) (ringExpChar K) :=
      expChar_of_injective_ringHom (algebraMap K _).injective (ringExpChar K)
    refine show IsNilpotent _ from ⟨(ringExpChar K) ^ n, ?_⟩
    rw [sub_pow_expChar_pow, TensorProduct.tmul_pow, one_pow, TensorProduct.tmul_pow, one_pow]
    obtain ⟨r, hr⟩ := hn
    rw [← hr, algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
  have hnil : IsNilpotent (1 - elem K L) := hn (by
    simp [KaehlerDifferential.ideal, RingHom.mem_ker, lmul_elem])
  have hu : IsUnit (elem K L) := by
    simpa using hnil.isUnit_one_sub
  rw [← top_le_iff]
  intro x _
  have H : (1 ⊗ₜ x : L ⊗[K] L) = x ⊗ₜ 1 :=
    hu.mul_right_cancel (one_tmul_mul_elem (R := K) x)
  by_cases h' : LinearIndependent K ![1, x]
  · have h := h'.linearIndepOn_id
    let S := h.extend (Set.subset_univ _)
    let a : S := ⟨1, h.subset_extend _ (by simp)⟩
    have ha : Basis.extend h a = 1 := by simp [a]
    let b : S := ⟨x, h.subset_extend _ (by simp)⟩
    have hb : Basis.extend h b = x := by simp [b]
    by_cases e : a = b
    · obtain rfl : 1 = x := congr($(e).val)
      exact ⟨1, map_one _⟩
    have := DFunLike.congr_fun
      congr(((Basis.extend h).tensorProduct (Basis.extend h)).repr $H) (a, b)
    simp only [Basis.tensorProduct_repr_tmul_apply, ← ha, ← hb, Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, e, Ne.symm e, ↓reduceIte, mul_one, mul_zero, one_ne_zero] at this
  · rw [LinearIndependent.pair_iff] at h'
    simp only [not_forall, not_and, exists_prop] at h'
    obtain ⟨a, b, e, hab⟩ := h'
    have : IsUnit b := by
      rw [isUnit_iff_ne_zero]
      rintro rfl
      rw [zero_smul, ← algebraMap_eq_smul_one, add_zero,
        (injective_iff_map_eq_zero' _).mp (algebraMap K L).injective] at e
      cases hab e rfl
    use (-this.unit⁻¹ * a)
    rw [map_mul, ← Algebra.smul_def, algebraMap_eq_smul_one, eq_neg_iff_add_eq_zero.mpr e,
      smul_neg, neg_smul, neg_neg, smul_smul, this.val_inv_mul, one_smul]

theorem isSeparable : Algebra.IsSeparable K L := by
  have := finite_of_free (R := K) (S := L)
  rw [← separableClosure.eq_top_iff]
  have : FormallyUnramified (separableClosure K L) L :=
    ⟨Function.Surjective.subsingleton (KaehlerDifferential.map_surjective K (separableClosure K L) L)⟩
  have := EssFiniteType.of_comp K (separableClosure K L) L
  ext
  change _ ↔ _ ∈ (⊤ : Subring _)
  rw [← range_eq_top_of_isPurelyInseparable (separableClosure K L) L]
  simp

end Algebra.FormallyUnramified
