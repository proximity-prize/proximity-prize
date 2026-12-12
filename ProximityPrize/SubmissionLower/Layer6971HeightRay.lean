import ProximityPrize.SubmissionLower.Layer6971HeightElim
import ProximityPrize.SubmissionLower.Z6969Pack0836

set_option Elab.async false
section
namespace Koala6971.HeightRay
open Koala6971.HeightContact
open Koala6971.HeightElim
open Low6969Fat (seedResultant27)
noncomputable section
open K1_13 Polynomial
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped BigOperators
set_option maxRecDepth 4000
private def rayAt20598 (v : Fin 3 → GenericX) : Lower →+* (Polynomial GenericX) :=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)
private theorem ray_monomialAt20598 (v : Fin 3 → GenericX) (a : Fin 3 →₀ ℕ) (c : GenericX) :
    rayAt20598 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)) := by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [rayAt20598, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, mul_pow,
    Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, ← mul_assoc]
  simp only [map_mul, map_prod, map_pow]
private theorem ray_coeffAt20598 (v : Fin 3 → GenericX) (Q : Lower) (j : ℕ) :
    (rayAt20598 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray_monomialAt20598, coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : a.degree = j
    · simp [h]
    · simp [h, Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add, coeff_add, hQ, hR, map_add, map_add]
private theorem line_translationAt20598 (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX) :
    ((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (rayAt20598 v) := by
  let e := (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left := (compRingHom (Polynomial.X + C (C z))).comp ((mapRingHom ((rayAt20598 v).comp (K1_13_4.translate y))).comp e)
  let right := (mapRingHom (rayAt20598 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [left, right, e, K1_13_4.translate, rayAt20598]
    · intro i
      cases i <;>
        simp [left, right, e, K1_13_4.translate, rayAt20598, atPoint]
  exact DFunLike.congr_fun he F
private theorem line_orderAt20598 (cap : ℕ) (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX)
    (d : ℕ) (hF : OrderAtHeight cap F z y d) :
    ∀ i j, (3*cap) * i + 48651 * j < d →
      ((((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0 := by
  intro i j h
  change ((((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translationAt20598, coeff_map, ray_coeffAt20598]
  suffices hc : MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc, map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem : a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support := by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]
    exact ha
  have hb := hF _ hmem
  have hweight : weightAt cap (a.optionElim i) = (3*cap) * i + 48651 * j := by
    change (3*cap) * a.optionElim i none + 48651 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim, hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h
private theorem order_of_raysAt20598 (Q : Lower) (y : Fin 3 → GenericX) (d : ℕ)
    (h : ∀ v, Polynomial.X ^ d ∣ rayAt20598 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d := by
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm : MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, ← ray_coeffAt20598]
    exact (X_pow_dvd_iff (n := d) (f := rayAt20598 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc := congrArg (fun P : Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc
private theorem line_resultantAt20598 (F G : GenericRow) (y v : Fin 3 → GenericX) :
    resultant ((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y)))
      ((asSeedPoly G).map ((rayAt20598 v).comp (K1_13_4.translate y))) 24400 35200 =
        rayAt20598 v (K1_13_4.translate y (seedResultant27 F G)) := by
  unfold seedResultant27
  rw [resultant_map_map, RingHom.comp_apply]
def DeterminantBound (h a b D : ℕ) : Prop :=
  ∀ F G : Polynomial (Polynomial GenericX),
    (∀ i l : ℕ, (3*h)*i+48651*l<a → (F.coeff i).coeff l=0) →
    (∀ i l : ℕ, (3*h)*i+48651*l<b → (G.coeff i).coeff l=0) →
    (Polynomial.X : Polynomial GenericX)^D ∣ resultant F G 24400 35200

theorem resultant_orderAt20598 {cap a b D : ℕ} (bound : DeterminantBound cap a b D) (F G : GenericRow) (z : GenericX)
    (y : Fin 3 → GenericX) (hF : (asSeedPoly F).natDegree ≤ 24400)
    (hG : (asSeedPoly G).natDegree ≤ 35200) (h : PairAt cap a b F G z y) :
    LowerOrder (seedResultant27 F G) y D := by
  apply order_of_raysAt20598
  intro v
  rw [← line_resultantAt20598 F G y v]
  rw [← P3_6_4.resultant_taylor_formal _ _ (C z) (natDegree_map_le.trans hF) (natDegree_map_le.trans hG)]
  exact bound _ _ (line_orderAt20598 cap F z y v _ h.1) (line_orderAt20598 cap G z y v _ h.2)
end
end Koala6971.HeightRay
end


#print axioms Koala6971.HeightRay.resultant_orderAt20598
