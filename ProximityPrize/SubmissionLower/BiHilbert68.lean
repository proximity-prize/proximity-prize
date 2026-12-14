import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Bidegree68
import ProximityPrize.SubmissionLower.Purity68
set_option Elab.async false
/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
-- Adapted from ArkLib/ToMathlib/RingTheory/MvPolynomial/AffineHilbertBidegree.lean
noncomputable section

open Filter

namespace MvPolynomial

variable {k σ : Type*} [Field k]

/-- The image in `MvPolynomial (Option σ) k ⧸ I` of the polynomials of bidegree at most
`(a, b)`. -/
def quotientBidegreeLE (I : Ideal (MvPolynomial (Option σ) k)) (a b : ℕ) :
    Submodule k (MvPolynomial (Option σ) k ⧸ I) :=
  (restrictBidegree σ k a b).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- A class lies in `quotientBidegreeLE I a b` exactly when it has a representative of bidegree
at most `(a, b)`. -/
theorem mem_quotientBidegreeLE {I : Ideal (MvPolynomial (Option σ) k)} {a b : ℕ}
    {x : MvPolynomial (Option σ) k ⧸ I} :
    x ∈ quotientBidegreeLE I a b ↔
      ∃ p ∈ restrictBidegree σ k a b, Ideal.Quotient.mk I p = x :=
  Iff.rfl

/-- With finitely many variables, `quotientBidegreeLE I a b` is finite-dimensional. -/
instance quotientBidegreeLE.moduleFinite [Finite σ] (I : Ideal (MvPolynomial (Option σ) k))
    (a b : ℕ) : Module.Finite k (quotientBidegreeLE I a b) := by
  unfold quotientBidegreeLE
  infer_instance

/-- The affine Hilbert function at `N` of the pullback of `I` along `bidegreeMap σ k a b` is at
most the dimension of `quotientBidegreeLE I (a * N) (b * N)`: the induced map of quotients is
injective and sends total degree `N` to bidegree `(a * N, b * N)`. -/
theorem affineHilbertFunction_comap_bidegreeMap_le [Finite σ]
    (I : Ideal (MvPolynomial (Option σ) k)) (a b N : ℕ) :
    affineHilbertFunction (I.comap (bidegreeMap σ k a b)) N ≤
      Module.finrank k (quotientBidegreeLE I (a * N) (b * N)) := by
  let g := Ideal.quotientMapₐ I (bidegreeMap σ k a b) le_rfl
  let L : quotientDegreeLE (I.comap (bidegreeMap σ k a b)) N →ₗ[k]
      quotientBidegreeLE I (a * N) (b * N) :=
    (g.toLinearMap.domRestrict _).codRestrict _ fun x ↦ by
      obtain ⟨p, hp, hpx⟩ := mem_quotientDegreeLE.mp x.2
      rw [LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply, ← hpx]
      exact ⟨_, bidegreeMap_mem_restrictBidegree hp, rfl⟩
  exact LinearMap.finrank_le_finrank_of_injective (f := L) fun x y hxy ↦
    Subtype.ext (Ideal.quotientMap_injective (congrArg Subtype.val hxy))

/-- For positive `a` and `b`, pulling an ideal back along `bidegreeMap σ k a b` preserves the
natural degree of the affine Hilbert polynomial. -/
theorem natDegree_affineHilbertPolynomial_comap_bidegreeMap [Finite σ] {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (I : Ideal (MvPolynomial (Option σ) k)) :
    (affineHilbertPolynomial (I.comap (bidegreeMap σ k a b))).natDegree =
      (affineHilbertPolynomial I).natDegree :=
  natDegree_affineHilbertPolynomial_comap_of_surjective _ (bidegreeMap_surjective ha hb) I

end MvPolynomial
