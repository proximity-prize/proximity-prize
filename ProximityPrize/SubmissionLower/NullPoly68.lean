import ProximityPrize.SubmissionLower.Degree68
import ProximityPrize.SubmissionLower.NullFinite68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/RingTheory/Nullstellensatz/AffineHilbertPolynomial.lean for the lower benchmark.

noncomputable section

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Finite σ]

/-- For a finite-dimensional coordinate quotient, the zero locus of `I` over any field extension
`K` has at most `(affineHilbertPolynomial I).coeff 0` points.

The finite-dimensional hypothesis is needed: over `k = K = ZMod 2` in one variable, the zero
ideal has a zero locus of two points, while its affine Hilbert polynomial `MvPolynomial.X + 1` has constant
coefficient `1`. -/
theorem ncard_zeroLocus_le_coeff_zero_affineHilbertPolynomial (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    ((zeroLocus K I).ncard : ℚ) ≤ (affineHilbertPolynomial I).coeff 0 := by
  rw [affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero]
  exact_mod_cast ncard_zeroLocus_le_finrank_quotient I

/-- A coordinate quotient of Krull dimension zero has a finite zero locus over any field extension
`K`, with at most `(affineHilbertPolynomial I).coeff 0` points. Krull dimension zero makes the
finite-type quotient finite-dimensional (`Module.finite_iff_krullDimLE_zero`). -/
theorem finite_zeroLocus_and_ncard_le_affineHilbertPolynomial (I : Ideal (MvPolynomial σ k))
    [Ring.KrullDimLE 0 (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).Finite ∧
      ((zeroLocus K I).ncard : ℚ) ≤ (affineHilbertPolynomial I).coeff 0 := by
  have : Module.Finite k (MvPolynomial σ k ⧸ I) :=
    (Module.finite_iff_krullDimLE_zero k _).mpr inferInstance
  exact ⟨finite_zeroLocus_of_finite_quotient I,
    ncard_zeroLocus_le_coeff_zero_affineHilbertPolynomial I⟩

/-- For a finite-dimensional coordinate quotient, the zero locus of `I` over any field extension
`K` has at most `affineDegree I` points. The affine degree is then the constant value of the
affine Hilbert polynomial (`affineDegree_of_natDegree_eq_zero`), and the bound is
`ncard_zeroLocus_le_coeff_zero_affineHilbertPolynomial`. The finite-dimensional hypothesis is
needed: over `ZMod 2` in one variable the zero ideal has two zeros and affine degree `1`. -/
theorem ncard_zeroLocus_le_affineDegree (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    ((zeroLocus K I).ncard : ℚ) ≤ affineDegree I := by
  rw [affineDegree_of_natDegree_eq_zero (natDegree_affineHilbertPolynomial_eq_zero_iff.mpr ‹_›)]
  exact ncard_zeroLocus_le_coeff_zero_affineHilbertPolynomial I

/-- If the affine Hilbert polynomial of `I` has natural degree zero, the zero locus of `I` over any
field extension `K` is finite with at most `affineDegree I` points. Natural degree zero makes the
quotient finite-dimensional (`natDegree_affineHilbertPolynomial_eq_zero_iff`). -/
theorem finite_zeroLocus_and_ncard_le_affineDegree (I : Ideal (MvPolynomial σ k))
    (hdeg : (affineHilbertPolynomial I).natDegree = 0) :
    (zeroLocus K I).Finite ∧ ((zeroLocus K I).ncard : ℚ) ≤ affineDegree I :=
  have := natDegree_affineHilbertPolynomial_eq_zero_iff.mp hdeg
  ⟨finite_zeroLocus_of_finite_quotient I, ncard_zeroLocus_le_affineDegree I⟩

end MvPolynomial
