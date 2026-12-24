-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart016
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertAlgHom

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable [Finite σ] {w : σ → ℕ}
theorem finite_pull (hw : ∀ i, 0 < w i) (c : σ → k) : (pull w c).toRingHom.Finite := by
  let φ := (pull w c).toRingHom
  have hC (a : k) : φ (C a) = C a := (pull w c).commutes a
  have hX (i : σ) : φ (X i) = C (c i) + X i ^ w i := by simp [φ,pull]
  have ht : φ.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R) ?_
    rw [show φ.comp (algebraMap k R) = (algebraMap k R) from RingHom.ext hC]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  apply RingHom.Finite.of_isIntegral_of_finiteType _ ht
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact hC a ▸ φ.isIntegralElem_map
  | add a b ha hb => exact RingHom.IsIntegralElem.add φ ha hb
  | mul_X a i ha =>
    refine RingHom.IsIntegralElem.mul φ ha ?_
    refine ⟨_,Polynomial.monic_X_pow_sub_C (X i - C (c i)) (hw i).ne',?_⟩
    change Polynomial.eval₂RingHom φ (X i) _ = _
    rw [map_sub,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C,
      map_sub,hX,hC]
    abel
theorem down_dim (P : Ideal R) (hw : ∀ i, 0 < w i) (c : σ → k) :
    dim (downstairs w c P) = dim P := by
  let J := downstairs w c P
  let g : R ⧸ J →ₐ[k] R ⧸ P := Ideal.quotientMapₐ P (pull w c) le_rfl
  have hg (p : R) : g (Ideal.Quotient.mk J p) = Ideal.Quotient.mk P (pull w c p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · change g.toRingHom.Finite
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk J)
    exact (RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := P))).comp (finite_pull hw c)
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change (pull w c) (u-v) ∈ P
    rwa [map_sub]
end Koala73.Geometry
end
end
