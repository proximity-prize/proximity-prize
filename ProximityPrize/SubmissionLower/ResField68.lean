import ProximityPrize.SubmissionLower.ResSpec68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/Data/Polynomial/FractionFieldResultant.lean for the lower benchmark.

namespace Polynomial

variable {R K : Type*} [CommRing R]

/-- Padding the derivative degree preserves the nonzero resultant of a separable polynomial.
This also covers nonzero constant polynomials, where both dimensions are zero. -/
theorem resultant_derivative_ne_zero_of_separable [IsDomain R] (f : (Polynomial R)) (hsep : f.Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hf : f ≠ 0 := hsep.ne_zero
  have hdegree := natDegree_derivative_le f
  rw [← Nat.add_sub_of_le hdegree,
    resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero f f.derivative hsep)

variable [Field K]

/-- The original resultant provides a coprimality certificate after any coefficient map to a
field where its value remains nonzero. No preservation of degrees under the map is required. -/
theorem isCoprime_map_of_resultant_ne_zero (φ : R →+* K) (f g : (Polynomial R))
    (hdegree : 0 < f.natDegree + g.natDegree) (hres : φ (resultant f g) ≠ 0) :
    IsCoprime (f.map φ) (g.map φ) :=
  isCoprime_map_of_resultant_padded_ne_zero φ f g le_rfl le_rfl (by omega) hres

/-- Nonvanishing of the original derivative resultant after specialization is sufficient for
separability, including specializations where the outer polynomial degree drops. -/
theorem separable_map_of_resultant_derivative_ne_zero (φ : R →+* K) (f : (Polynomial R))
    (hdegree : 0 < f.natDegree) (hres : φ (resultant f f.derivative) ≠ 0) :
    (f.map φ).Separable := by
  rw [separable_def, derivative_map]
  exact isCoprime_map_of_resultant_ne_zero φ f f.derivative
    (hdegree.trans_le (Nat.le_add_right _ _)) hres

/-- Separability over the fraction field gives a nonzero actual-degree derivative resultant
in the coefficient domain. This does not assert a Bezout identity equal to one over that domain. -/
theorem resultant_derivative_ne_zero_of_fractionField_separable
    [Algebra R K] [IsFractionRing R K] (f : (Polynomial R))
    (hf : (f.map (algebraMap R K)).Separable) : resultant f f.derivative ≠ 0 := by
  have hres := resultant_ne_zero (f.map (algebraMap R K))
    (f.map (algebraMap R K)).derivative hf
  rw [derivative_map] at hres
  simp only [natDegree_map_eq_of_injective (IsFractionRing.injective R K),
    resultant_map_map] at hres
  exact fun h ↦ hres (by simp [h])

variable [Algebra R K] [IsFractionRing R K]

/-- Fraction-field separability gives a nonzero derivative resultant in the original domain.
No ring-level Bezout identity or restriction on the characteristic is assumed. -/
theorem resultant_derivative_ne_zero_of_separable_map_fractionField (f : (Polynomial R))
    (hsep : (f.map (algebraMap R K)).Separable) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 := by
  have hdeg : (f.map (algebraMap R K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R K) f
  have hne := resultant_derivative_ne_zero_of_separable _ hsep
  rw [hdeg, derivative_map, resultant_map_map] at hne
  exact fun hz => hne (by rw [hz, map_zero])

/-- Over a GCD ring `R` with fraction field `K`, an irreducible polynomial `f : (Polynomial R)` with
nonzero derivative becomes separable over `K`. The embedding into `K` makes `R` a domain.

A nonzero derivative forces `0 < f.natDegree`, so `f` is primitive (`Irreducible.isPrimitive`),
and Gauss's lemma (`IsPrimitive.irreducible_iff_irreducible_map_fraction_map`) makes `f`
irreducible over `K`. An irreducible polynomial over a field is separable exactly when its
derivative is nonzero. The hypothesis `hder` is needed: over `𝔽₂[t]`, `Y ^ 2 - t` is
irreducible and has derivative `0`. `IsGCDMonoid R` is the hypothesis of Mathlib's Gauss lemma
for primitive, not necessarily monic, polynomials. -/
theorem separable_map_of_irreducible_of_derivative_ne_zero [IsGCDMonoid R]
    (f : (Polynomial R)) (hirr : Irreducible f) (hder : f.derivative ≠ 0) :
    (f.map (algebraMap R K)).Separable := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain (algebraMap R K)
  have hdeg : f.natDegree ≠ 0 := fun h ↦ hder (by
    rw [eq_C_of_natDegree_eq_zero h, derivative_C])
  have hmap : Irreducible (f.map (algebraMap R K)) :=
    ((hirr.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map).mp hirr
  refine (separable_iff_derivative_ne_zero hmap).mpr ?_
  rw [derivative_map]
  exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hder

/-- Over a GCD domain `R`, an irreducible polynomial `f : (Polynomial R)` with nonzero derivative has a
nonzero padded derivative resultant: `resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0`.

This combines `separable_map_of_irreducible_of_derivative_ne_zero` over `FractionRing R` with
`resultant_derivative_ne_zero_of_separable_map_fractionField`. Both hypotheses are needed.
Irreducibility: `Y ^ 2` over `ℚ[t]` has nonzero derivative `2 * Y` and a common root `0` with
it. Nonzero derivative: `Y ^ 2 - t` over `𝔽₂[t]` is irreducible and its derivative is `0`, so the
resultant vanishes. The degree `0 < f.natDegree` is not a separate hypothesis, because a constant
has derivative `0`. The derivative may have degree below `f.natDegree - 1`. The theorem applies
with `R = (Polynomial F)` for a field `F`, which is the bivariate case. -/
theorem resultant_derivative_ne_zero_of_irreducible [IsDomain R] [IsGCDMonoid R]
    (f : (Polynomial R)) (hirr : Irreducible f) (hder : f.derivative ≠ 0) :
    resultant f f.derivative f.natDegree (f.natDegree - 1) ≠ 0 :=
  resultant_derivative_ne_zero_of_separable_map_fractionField (K := FractionRing R) f
    (separable_map_of_irreducible_of_derivative_ne_zero f hirr hder)

end Polynomial
