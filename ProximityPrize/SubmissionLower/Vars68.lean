import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
-- Adapted from Mathlib/RingTheory/MvPolynomial/Ideal.lean with the lower benchmark import.
variable {σ R : Type*}

namespace MvPolynomial

variable [CommSemiring R]
section idealOfVars

open Finset Finsupp

variable (σ R) in
/-- The ideal spanned by all variables. -/
noncomputable abbrev idealOfVars : Ideal (MvPolynomial σ R) := .span (.range MvPolynomial.X)

set_option backward.isDefEq.respectTransparency false in
lemma idealOfVars_eq_restrictSupportIdeal :
    idealOfVars σ R = restrictSupportIdeal _ _ ((IsUpperSet.Ici 1).preimage degree_mono) := by
  apply le_antisymm
  · simp [idealOfVars, Ideal.span_le, Set.range_subset_iff, restrictSupportIdeal, MvPolynomial.X]
  · simp only [IsConcreteLE.le_iff, restrictSupportIdeal, Submodule.mem_mk,
      Submodule.mem_toAddSubmonoid, ← Submodule.restrictScalars_mem R (idealOfVars σ R)]
    rw [← IsConcreteLE.le_iff, restrictSupport_eq_span, Submodule.span_le, Set.image_subset_iff]
    intro x hx
    obtain ⟨i, hi⟩ : x.support.Nonempty := by aesop
    obtain ⟨c, rfl⟩ := le_iff_exists_add'.mp (show single i 1 ≤ x by simp_all; lia)
    simpa [monomial_add_single] using Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

open scoped Pointwise in
theorem pow_idealOfVars (n : ℕ) :
    idealOfVars σ R ^ n = restrictSupportIdeal _ _ ((IsUpperSet.Ici n).preimage degree_mono) := by
  rw [idealOfVars_eq_restrictSupportIdeal]
  apply Submodule.restrictScalars_injective R
  by_cases hn : n = 0
  · simp [hn, Set.Ici_zero_eq_univ]
  rw [Submodule.restrictScalars_pow hn]
  simp [← restrictSupport_nsmul, ← degree_preimage_nsmul, hn, Set.Ici_nsmul_eq]
set_option backward.isDefEq.respectTransparency.types false in
theorem mem_pow_idealOfVars_iff (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ^ n ↔ ∀ x ∈ p.support, n ≤ degree x := by
  rw [pow_idealOfVars]
  simp [restrictSupportIdeal, mem_restrictSupport_iff, Set.subset_def]

theorem mem_pow_idealOfVars_iff' (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ^ n ↔ ∀ x, degree x < n → p.coeff x = 0 := by
  grind only [mem_pow_idealOfVars_iff, mem_support_iff]

end idealOfVars
end MvPolynomial
