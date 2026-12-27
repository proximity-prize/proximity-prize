import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.RatFunc.AsPolynomial
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Aster71.RegularMotion
open Polynomial
variable {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ]
variable {z x y : Φ} {D : Derivation ℤ Φ Φ}
local notation "ι" => algebraMap K Φ


/-- Over a chart containing the invariant parameter, a reduced presentation of y
also has its inverse denominator on the chart. -/
theorem regular_at (B : Subring Φ) (hz : Transcendental K z) (hz' : z ∈ B) (hd : D z = 0)
    (hK : ∀ a : K, ι a ∈ B) (hdK : ∀ a : K, D (ι a) ∈ B)
    (hy : y ∈ IntermediateField.adjoin K {z}) (hB : y ∈ B) : D y ∈ B := by
  have hp (f : K[X]) : aeval z f ∈ B ∧ D (aeval z f) ∈ B := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add,map_add]
      exact ⟨add_mem hf.1 hg.1,add_mem hf.2 hg.2⟩
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      refine ⟨mul_mem (hK a) (pow_mem hz' n),?_⟩
      rw [D.leibniz,D.leibniz_pow,hd,smul_zero,smul_zero,smul_zero,zero_add,smul_eq_mul]
      exact mul_mem (pow_mem hz' n) (hdK a)
  obtain ⟨R,hR⟩ := Plane.transfer_rat hz
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hy
  let f := aeval (RatFunc.X : RatFunc K) r / aeval (RatFunc.X : RatFunc K) s
  have hf : R f = y := by
    rw [he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  have h₁ : aeval z f.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
  have h₂ : y=aeval z f.num/aeval z f.denom := by
    rw [←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
    simpa only [RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
  have h₃ : (aeval z f.denom)⁻¹ ∈ B := by
    obtain ⟨u,v,huv⟩ := f.isCoprime_num_denom
    have hc := congrArg (aeval z (R:=K)) huv
    rw [map_add,map_mul,map_mul,map_one,←(eq_div_iff h₁).mp h₂,←mul_assoc,←add_mul] at hc
    rw [inv_eq_of_mul_eq_one_left hc]
    exact add_mem (mul_mem (hp u).1 hB) (hp v).1
  rw [h₂,div_eq_mul_inv,D.leibniz,D.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem (hp _).1 (mul_mem (neg_mem (pow_mem h₃ 2)) (hp _).2))
    (mul_mem h₃ (hp _).2)

theorem regular_valuation (B : ValuationSubring Φ) (hz : Transcendental K z) (hd : D z = 0)
    (hK : ∀ a : K, ι a ∈ B) (hdK : ∀ a : K, D (ι a) ∈ B)
    (hy : y ∈ IntermediateField.adjoin K {z}) (hB : y ∈ B) : D y ∈ B := by
  rcases B.mem_or_inv_mem z with h|h
  · exact regular_at B.toSubring hz h hd hK hdK hy hB
  have ht : Transcendental K z⁻¹ := fun hx => hz (IsAlgebraic.inv_iff.mp hx)
  have he : IntermediateField.adjoin K {z} ≤ IntermediateField.adjoin K {z⁻¹} := by
    apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using (IntermediateField.adjoin K {z⁻¹}).inv_mem
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton z⁻¹))
  exact regular_at B.toSubring ht h (by rw [D.leibniz_inv,hd,smul_zero]) hK hdK (he hy) hB

theorem integral_from_places {R : Type} [CommRing R] [Algebra R Φ] {w : Φ}
    (h : ∀ B : ValuationSubring Φ, (∀ a, algebraMap R Φ a ∈ B) → w ∈ B) :
    IsIntegral R w := by
  let S := (integralClosure R Φ).toSubring
  haveI : IsIntegrallyClosedIn S Φ := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R Φ) Φ)
  change w ∈ S
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R:=S), Subring.mem_iInf]
  intro B
  exact h B.1 (fun a => B.2 (show algebraMap R Φ a ∈ S from isIntegral_algebraMap))

/-- The derivative of an element integral over the affine line stays integral when the
coefficient field moves polynomially on that line and the parameter is constant. -/
theorem derivative_integral {R : Type} [CommRing R] [Algebra R Φ]
    (hz : Transcendental K z) (hd : D z = 0)
    (hK : ∀ a : K, IsIntegral R (ι a)) (hdK : ∀ a : K, IsIntegral R (D (ι a)))
    (hy : y ∈ IntermediateField.adjoin K {z}) (hB : IsIntegral R y) :
    IsIntegral R (D y) := by
  apply integral_from_places
  intro V hV
  have hmem {a : Φ} (ha : IsIntegral R a) : a ∈ V := by
    let j : R →+* V := (algebraMap R Φ).codRestrict V hV
    letI : Algebra R V := j.toAlgebra
    haveI : IsScalarTower R V Φ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Subring.isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn V Φ) (ha.tower_top (A:=V))
  exact regular_valuation V hz hd (fun a => hmem (hK a)) (fun a => hmem (hdK a)) hy (hmem hB)

theorem squared_divisibility (hz : Transcendental K z) (hd : D z = 0)
    (hx : Transcendental K x) (hD : ∀ a : K, D (ι a) ∈ Algebra.adjoin K {x})
    (hy : y ∈ IntermediateField.adjoin K {z}) (hny : y ≠ 0)
    {A B C Δ : K[X]} (he : y^2 = aeval x Δ)
    (hu : aeval x A = y * (aeval x B * D y + aeval x C)) :
    Δ ∣ A^2 := by
  letI : Algebra K[X] Φ := (aeval x (R:=K)).toRingHom.toAlgebra
  have int (p : K[X]) : IsIntegral K[X] (aeval x p) :=
    isIntegral_algebraMap (R:=K[X]) (A:=Φ) (x:=p)
  have hc : IsIntegral K[X] y := IsIntegral.of_pow (n:=2) (by decide) (by rw [he];exact int Δ)
  have hw : IsIntegral K[X] (D y) := by
    refine derivative_integral hz hd (fun a => ?_) (fun a => ?_) hy hc
    · simpa only [aeval_C] using int (Polynomial.C a)
    have h := hD a
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨p,hp⟩ := h
    exact hp ▸ int p
  let F : Φ := (aeval x B * D y + aeval x C)^2
  have hf : IsIntegral K[X] F := (((int B).mul hw).add (int C)).pow 2
  have heq : aeval x (A^2) = aeval x Δ * F := by rw [map_pow,hu,mul_pow,he]
  obtain ⟨j,hj⟩ := Plane.transfer_rat hx
  letI : Algebra (RatFunc K) Φ := j.toRingHom.toAlgebra
  have hmap (p : K[X]) : j (algebraMap K[X] (RatFunc K) p) = aeval x p := by
    rw [←RatFunc.aeval_X_left_eq_algebraMap,←hj,aeval_algHom_apply]
  haveI : IsScalarTower K[X] (RatFunc K) Φ :=
    IsScalarTower.of_algebraMap_eq fun p => (hmap p).symm
  let e := algebraMap K[X] (RatFunc K) (A^2) / algebraMap K[X] (RatFunc K) Δ
  have he' : j e = F := by
    unfold e
    rw [map_div₀,hmap,hmap,heq,mul_div_cancel_left₀]
    exact he ▸ pow_ne_zero 2 hny
  have hi : IsIntegral K[X] e := by
    apply IsIntegral.tower_bot (B:=Φ) (A:=RatFunc K) j.injective
    change IsIntegral K[X] (j e)
    rwa [he']
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨q,(transcendental_iff_injective.mp hx) ?_⟩
  rw [map_mul,heq,←he',←hq,hmap]

end Aster71.RegularMotion
end

