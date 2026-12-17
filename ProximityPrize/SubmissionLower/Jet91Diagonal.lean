import ProximityPrize.SubmissionLower.Jet91Basis
import ProximityPrize.SubmissionLower.Jet91PolarBase

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial Finset PolyCycle91
open K1_13_6 K1_13_6_2
open K1_13_6_2_4_1 (Grade positiveDiagonal)

theorem sum_eq (C : Fin 5 → Wide) (t : Grade) :
    sum91 C t = Plus (Plus (Plus (Plus (Scale (t 0) (C 0)) (Scale (t 1) (C 1)))
      (Scale (t 2) (C 2))) (Scale (t 3) (C 3))) (Scale (t 4) (C 4)) := by
  simp only [sum91,Fin.sum_univ_five,Plus,Scale,Shape.plus,Shape.scale,Nat.add_assoc]

theorem valid_sum {A : Shape} {C : Fin 5 → Wide} (hc : ∀ i, Valid A (C i)) (t : Grade) :
    Valid A (sum91 C t) := by
  rw [sum_eq]
  repeat' first | apply valid_plus | apply valid_scale | apply hc

theorem form_unit (A : Shape) (a : GeoJets5) (C : Fin 5 → Wide) (i : Fin 5) :
    1 ∈ forms A a C i := one_mem _ _ _

theorem diagonal_span {A : Shape} {a : GeoJets5} (ha : Base A a)
    {C : Fin 5 → Wide} (hc : ∀ i, Valid A (C i)) (t : Grade) :
    Submodule.span GeoField (diagonalProducts (forms A a C) t) =
       Submodule.span GeoField (band A a (Scale 2 (sum91 C t))) := by
  rw [diagonal_eq _ (form_unit A a C),Fin.prod_univ_five,sum_eq]
  simp only [← Submodule.span_mul_span, ← Submodule.span_pow,forms]
  simp only [pow_eq ha (hc _)]
  rw [mult_eq ha, mult_eq ha, mult_eq ha, mult_eq ha]
  all_goals repeat' first | apply valid_plus | apply valid_scale | apply hc

theorem span_hilbert (S : Set GeoJets5) (h0 : 1 ∈ S) (n : ℕ) :
    affineHilbertFunction (Ideal.comap (diagonalMap S) ⊥) n =
      Module.finrank GeoField ((Submodule.span GeoField S)^n : Submodule GeoField GeoJets5) := by
  classical
  let φ := diagonalMap S
  let j := Ideal.kerLiftAlg φ
  let V := quotientDegreeLE (RingHom.ker φ) n
  have he : V.map j.toLinearMap = (restrictTotalDegree S GeoField n).map φ.toLinearMap := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨P,hP,rfl⟩ := mem_quotientDegreeLE.mp hv
      exact ⟨P,(mem_restrictTotalDegree _ _ _).mpr hP,rfl⟩
    · rintro ⟨P,hP,rfl⟩
      exact ⟨_,mk_mem_quotientDegreeLE ((mem_restrictTotalDegree _ _ _).mp hP),rfl⟩
  rw [← RingHom.ker_eq_comap_bot]
  change Module.finrank GeoField V = _
  rw [(Submodule.equivMapOfInjective j.toLinearMap (Ideal.kerLiftAlg_injective φ) V).finrank_eq,he]
  exact congrArg (fun M : Submodule GeoField GeoJets5 => Module.finrank GeoField M)
    ((affine_image S h0 n).trans (Submodule.span_pow (R:=GeoField) S n).symm)

theorem ambient_coeff {A : Shape} {a : GeoJets5} (ha : Base A a) (hn : a ≠ 0)
    {C : Fin 5 → Wide} (hc : ∀ i, Valid A (C i)) (t : Grade) :
    (affineHilbertPolynomial (Ideal.comap (diagonalMap (diagonalProducts (forms A a C) t))
      (⊥ : Ideal GeoJets5))).coeff 5 = geom91 A (sum91 C t) / 60 := by
  let S := diagonalProducts (forms A a C) t
  have h0 : 1 ∈ S := ⟨fun _ _ => 1, fun i _ => form_unit A a C i, by simp⟩
  let I := Ideal.comap (diagonalMap S) (⊥ : Ideal GeoJets5)
  have he : affineHilbertPolynomial I = latticePolynomial A (sum91 C t) := by
    apply Polynomial.eq_of_eventually_atTop_eval_natCast_eq
    filter_upwards [eventually_eval_affineHilbertPolynomial I] with n he
    rw [he,latticePolynomial_eval A _ (valid_sum hc t)]
    unfold I S
    rw [span_hilbert _ h0, diagonal_span ha hc, pow_eq ha (valid_sum hc t),
      span_count ha hn]
  change (affineHilbertPolynomial I).coeff 5 = _
  rw [he,latticePolynomial_coeff,geom91]
  ring

theorem ambient_product {A : Shape} {a : GeoJets5} (ha : Base A a) (hn : a ≠ 0)
    {C : Fin 5 → Wide} (hc : ∀ i, Valid A (C i)) :
    1920 * mixedDegree (forms A a C) ⊥ univ =
    ∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
       geom91 A (sum91 C (positiveDiagonal J)) := by
  simp only [mixedDegree, Finset.card_univ, Fintype.card_fin, ambient_coeff ha hn hc,
    ← mul_div_assoc, ← Finset.sum_div]
  ring

end Jet91
