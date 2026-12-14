import ProximityPrize.SubmissionLower.FiniteQuotient68
import ProximityPrize.SubmissionLower.ZeroBase68
import ProximityPrize.Benchmark.TargetLower
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/RingTheory/Nullstellensatz/FiniteQuotient.lean for the lower benchmark.

noncomputable section

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Evaluate the coordinate quotient at one of its zeros. -/
def zeroLocusPointHom (I : Ideal (MvPolynomial σ k)) (x : zeroLocus K I) :
    (MvPolynomial σ k ⧸ I) →ₐ[k] K :=
  Ideal.Quotient.liftₐ I (aeval x.val) x.property

/-- A point is determined by its homomorphism on the coordinate quotient. -/
theorem zeroLocusPointHom_injective (I : Ideal (MvPolynomial σ k)) :
    Function.Injective (zeroLocusPointHom (K := K) I) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hi := DFunLike.congr_fun h (Ideal.Quotient.mk I (MvPolynomial.X i))
  change aeval x.val (MvPolynomial.X i) = aeval y.val (MvPolynomial.X i) at hi
  simpa only [aeval_X] using hi

/-- A finite-dimensional coordinate quotient has finitely many extension-field zeros. -/
theorem finite_zeroLocus_of_finite_quotient (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] : (zeroLocus K I).Finite := by
  have : Finite (zeroLocus K I) := Finite.of_injective
    (zeroLocusPointHom I) (zeroLocusPointHom_injective I)
  exact Set.toFinite _

/-- The number of distinct zeros is at most the dimension of the actual coordinate quotient.

The finite-dimensional hypothesis already implies finiteness by
`finite_zeroLocus_of_finite_quotient`, so the left side is the genuine finite cardinality rather
than the default value of `Set.ncard` for an infinite set. -/
theorem ncard_zeroLocus_le_finrank_quotient (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).ncard ≤ Module.finrank k (MvPolynomial σ k ⧸ I) := by
  have h := Nat.card_le_card_of_injective (zeroLocusPointHom (K := K) I)
    (zeroLocusPointHom_injective I)
  exact h.trans (card_algHom_le_finrank k (MvPolynomial σ k ⧸ I) K)

/-- In finitely many variables, a coordinate quotient of Krull dimension zero has finitely many
zeros over every field extension, and at most `Module.finrank k (MvPolynomial σ k ⧸ I)` of them.

The quotient is a finite-type `k`-algebra, so Krull dimension zero makes it finite-dimensional
(`Module.finite_iff_krullDimLE_zero`). Finiteness of `σ` is needed for that step: with infinitely
many variables the residue field `MvPolynomial ℕ k ⧸ I` of a maximal ideal can be an infinite
extension of `k`. For `I = ⊤` both sides are zero. -/
theorem finite_zeroLocus_and_ncard_le_of_krullDimLE_zero [Finite σ]
    (I : Ideal (MvPolynomial σ k)) [Ring.KrullDimLE 0 (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).Finite ∧
      (zeroLocus K I).ncard ≤ Module.finrank k (MvPolynomial σ k ⧸ I) := by
  have : Module.Finite k (MvPolynomial σ k ⧸ I) :=
    (Module.finite_iff_krullDimLE_zero k _).mpr inferInstance
  exact ⟨finite_zeroLocus_of_finite_quotient I, ncard_zeroLocus_le_finrank_quotient I⟩

end MvPolynomial

end
