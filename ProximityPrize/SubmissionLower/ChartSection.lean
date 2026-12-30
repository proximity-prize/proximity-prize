import ProximityPrize.SubmissionLower.SliceParameterRing
import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.LegacyPart144

set_option linter.all false
set_option Elab.async false

section UnitChartSection
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_4_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial BigOperators
private def abscissa : FX := algebraMap (Polynomial L) FX Polynomial.X
private def coefficientsAtX (n : ℕ) : (Polynomial (ParameterRing n)) →+* ParameterGeometry n :=
  Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C abscissa)
def equationAtX {n : ℕ} (f : FamilyEquation n) : (Polynomial (ParameterGeometry n)) :=
  f.map (coefficientsAtX n)
def chartResultant {n : ℕ} (f : FamilyEquation n) (g : ℕ) : ParameterGeometry n :=
  (equationAtX f).resultant (equationAtX f).derivative g (g - 1)
private theorem coefficient_degree {n : ℕ} {f : FamilyEquation n} {g : ℕ}
    (hf : FamilyDegree f g) (j : ℕ) : ((equationAtX f).coeff j).totalDegree ≤ 1 := by
  rw [equationAtX, Polynomial.coeff_map, (f.coeff j).as_sum_range_C_mul_X_pow, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  rw [map_mul, map_pow]
  simp only [coefficientsAtX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X]
  rw [← map_pow MvPolynomial.C]
  have hm : (MvPolynomial.map (algebraMap L FX) ((f.coeff j).coeff i)).totalDegree ≤
      ((f.coeff j).coeff i).totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap L FX) ((f.coeff j).coeff i))
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact hm.trans (hf.2 j i))
theorem chartResultant_degree {n : ℕ} {f : FamilyEquation n} {g : ℕ}
    (hf : FamilyDegree f g) (hg : 0 < g) : (chartResultant f g).totalDegree ≤ taylorPower g := by
  classical
  let F := equationAtX f
  have hd (i : ℕ) : (F.derivative.coeff i).totalDegree ≤ 1 := by
    have hcast : ((i : ParameterGeometry n) + 1) = MvPolynomial.C ((i : FX) + 1) := by simp
    rw [Polynomial.coeff_derivative, hcast]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      simpa only [MvPolynomial.totalDegree_C, add_zero] using coefficient_degree hf (i + 1))
  let M := Polynomial.sylvester F F.derivative g (g - 1)
  have hentry (i j : Fin (g + (g - 1))) : (M i j).totalDegree ≤ 1 := by
    cases j using Fin.addCases with
    | left j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hd _
      · simp
    | right j =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact coefficient_degree hf _
      · simp
  change M.det.totalDegree ≤ _
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ParameterGeometry n) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : FX) := by simp
  rw [hsign]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (g + (g - 1)), 1 := Finset.sum_le_sum (fun i _ => hentry (σ i) i)
    _ = taylorPower g := by simp [taylorPower]; omega
private theorem embed_abscissa (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
    extendX C₀ abscissa = insertX C₀ Polynomial.X := by
  unfold extendX abscissa IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertX]
private theorem embed_constant (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (a : L) :
    extendX C₀ (algebraMap L FX a) = insertConstant C₀ (constToSeed C₀ a) := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold extendX IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertConstant, insertX]
theorem chartEvaluation {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    ((chartBaseMap A).comp (parameterInclusion n)).comp (coefficientsAtX n) =
      (insertX C₀).comp
        (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate)) := by
  apply Polynomial.ringHom_ext
  · have hc : ((chartBaseMap A).comp (parameterInclusion n)).comp
        (MvPolynomial.map (algebraMap L FX)) =
        (insertConstant C₀).comp (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [chartBaseMap, parameterInclusion, embed_constant]
      · intro i
        simp [chartBaseMap, parameterInclusion]
    intro a
    simpa only [RingHom.comp_apply, coefficientsAtX, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C, insertConstant] using
      DFunLike.congr_fun hc a
  · simpa [coefficientsAtX, chartBaseMap, parameterInclusion] using embed_abscissa C₀
private def chartPointEval {n : ℕ} (t : Fin n → L) : ParameterGeometry n →+* FX :=
  MvPolynomial.eval (algebraMap L FX ∘ t)
private theorem liftEvaluation {n : ℕ} (t : Fin n → L) :
    (chartPointEval t).comp (coefficientsAtX n) =
      (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom (MvPolynomial.eval t)) := by
  apply Polynomial.ringHom_ext
  · have hc : (chartPointEval t).comp (MvPolynomial.map (algebraMap L FX)) =
        (algebraMap L FX).comp (MvPolynomial.eval t) := by
      apply MvPolynomial.ringHom_ext <;> simp [chartPointEval]
    intro a
    simp only [RingHom.comp_apply, coefficientsAtX, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    calc
      _ = algebraMap L FX (MvPolynomial.eval t a) := DFunLike.congr_fun hc a
      _ = _ := by rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]; rfl
  · simp [chartPointEval, coefficientsAtX, abscissa]
theorem resultant_at_mark {n : ℕ} (f : FamilyEquation n) (g : ℕ) (z : K) (t : Fin n → L) :
    MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g)) =
      chartPointEval t (chartResultant f g) := by
  change MvPolynomial.eval (baseMark z t) (MvPolynomial.rename Sum.inr (chartResultant f g)) = _
  rw [MvPolynomial.eval_rename]
  rfl
theorem simple_of_resultant {n : ℕ} {f : FamilyEquation n} {g : ℕ}
    (hf : FamilyDegree f g) (hg : 0 < g) {z : K} {t : Fin n → L} {S : (Polynomial K)}
    (hr : (specialize f t).eval (liftPoly S) = 0)
    (hres : MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g)) ≠ 0) :
    (specialize f t).derivative.eval (liftPoly S) ≠ 0 := by
  rw [resultant_at_mark] at hres
  have hmap : (equationAtX f).map (chartPointEval t) =
      (specialize f t).map (algebraMap (Polynomial L) FX) := by
    rw [equationAtX, specialize, Polynomial.map_map, Polynomial.map_map, liftEvaluation]
  have hdeg : (equationAtX f).natDegree ≤ g := Polynomial.natDegree_map_le.trans hf.1
  have hroot : ((equationAtX f).map (chartPointEval t)).eval (atX S) = 0 := by
    rw [hmap, atX, Polynomial.eval_map_apply, hr, map_zero]
  have hsimple := Polynomial.eval_derivative_map_ne_zero_of_resultant_derivative_padded_ne_zero
    (chartPointEval t) (equationAtX f) hdeg hg hres _ hroot
  intro h
  apply hsimple
  rw [hmap, Polynomial.derivative_map, atX, Polynomial.eval_map_apply, h, map_zero]
end
end K1_14_2_4_1
end
section
namespace K1_14_2_4_1_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped BigOperators Polynomial
def coefficientIdeal {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) : Ideal (ParameterRing n) :=
  RingHom.ker (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate)
def seedDegree {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) : ℕ :=
  letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let F := IntermediateField.adjoin L (Set.range A.coordinate)
  Module.finrank F (ConstantSeedField C₀)
abbrev extendedIdeal {k σ : Type*} [Field k] (E : Type*) [Field E] [Algebra k E]
    (I : Ideal (MvPolynomial σ k)) : Ideal (MvPolynomial σ E) :=
  I.map (MvPolynomial.map (algebraMap k E))
abbrev cutQuotient {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) :=
  MvPolynomial σ k ⧸ (I ⊔ Ideal.span {f})
def coefficientCut (n : ℕ) : MvPolynomial (Fin n) (SliceField n) :=
  (∑ i : Fin n, MvPolynomial.C (sliceVariable (some i)) * MvPolynomial.X i) -
    MvPolynomial.C (sliceVariable (n := n) none)
def ordinateForm {n : ℕ} (f : FamilyEquation n) : MvPolynomial (Fin n) SeedField :=
  (equationAtX f).eval₂ (MvPolynomial.map (algebraMap FX SeedField))
    (MvPolynomial.C (generic 1))
abbrev CoefficientSection {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :=
  cutQuotient (extendedIdeal (SliceField n) (coefficientIdeal A)) (coefficientCut n)
abbrev OrdinateSection {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :=
  cutQuotient (extendedIdeal SeedField (coefficientIdeal A)) (ordinateForm A.equation)
structure RegularLinearCut {k σ : Type*} [Field k] (I : Ideal (MvPolynomial σ k))
    (f : MvPolynomial σ k) : Prop where
  degree : f.totalDegree ≤ 1
  regular : IsLeftRegular (Ideal.Quotient.mk I f)
  boundary : ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
    ∀ x ∈ MvPolynomial.quotientDegreeLE I (d + 1),
      Ideal.Quotient.mk I f * x ∈ MvPolynomial.quotientDegreeLE I (d + 1) →
        x ∈ MvPolynomial.quotientDegreeLE I d
theorem coefficient_representation {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) (i : Fin n) :
    ∃ j k, (A.equation.coeff j).coeff k - MvPolynomial.X i ∈ coefficientIdeal A := by
  obtain ⟨j, k, hi⟩ := A.coordinates_are_coefficients i
  refine ⟨j, k, ?_⟩
  have h := congrArg (fun F : (Polynomial ((Polynomial (ConstantSeedField C₀)))) => (F.coeff j).coeff k)
    A.generic_eq
  simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom] at h
  change MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
    ((A.equation.coeff j).coeff k - MvPolynomial.X i) = 0
  rw [map_sub, MvPolynomial.eval₂Hom_X']
  exact sub_eq_zero.mpr (h.trans hi.symm)
theorem coefficient_normalization {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    ∃ ℓ : Fin n → L,
      (∑ i, MvPolynomial.C (ℓ i) * MvPolynomial.X i) - 1 ∈ coefficientIdeal A := by
  obtain ⟨ℓ, hℓ⟩ := A.normalized
  refine ⟨ℓ, ?_⟩
  change MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
    ((∑ i, MvPolynomial.C (ℓ i) * MvPolynomial.X i) - 1) = 0
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    map_one, sub_eq_zero]
  exact hℓ
end
end K1_14_2_4_1_3
end
section
namespace K1_14_2_4_1_3
noncomputable section
open Algebra MvPolynomial K1_14 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
private theorem dim_of_field {k σ E : Type} [Field k] [Finite σ] [Field E] [Algebra k E]
    (f : MvPolynomial σ k →ₐ[k] E) (hE : trdeg k E ≤ 1) :
    (affineHilbertPolynomial (RingHom.ker f.toRingHom)).natDegree ≤ 1 := by
  let I := RingHom.ker f.toRingHom
  let : I.IsPrime := RingHom.ker_isPrime f.toRingHom
  let ι : (MvPolynomial σ k ⧸ I) →ₐ[k] E :=
    ⟨RingHom.kerLift f.toRingHom, fun r => f.commutes r⟩
  have hi : Function.Injective ι := RingHom.kerLift_injective f.toRingHom
  obtain ⟨d, u, hu, hfin⟩ := exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
  have h := (trdeg_le_of_injective (ι.comp u) (hi.comp hu)).trans hE
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin] at h
  rw [natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu, Nat.card_fin]
  exact_mod_cast h
private theorem trdeg_fraction (k B : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] : trdeg k (FractionRing B) = trdeg k B := by
  let : Algebra.IsAlgebraic B (FractionRing B) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).mpr inferInstance
  rw [← trdeg_add_eq k B, trdeg_eq_zero (R := B), add_zero]
private theorem trdeg_of_normalization {k B : Type} [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] {d : ℕ} (u : MvPolynomial (Fin d) k →ₐ[k] B)
    (hu : Function.Injective u) (hfin : u.Finite) : trdeg k B = d := by
  let P := MvPolynomial (Fin d) k
  let : Algebra P B := u.toRingHom.toAlgebra
  let : IsScalarTower k P B := IsScalarTower.of_algHom u
  let : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).mpr hu
  let : Module.Finite P B := hfin
  rw [← trdeg_add_eq k P, trdeg_eq_zero (R := P), add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin]
private theorem seed_trdeg (C₀ : ConstantSeeds) [hC : Fact (Irreducible C₀)] :
    trdeg L (ConstantSeedField C₀) ≤ 1 := by
  let B := ConstantSeedRing C₀
  obtain ⟨d, u, hu, hfin⟩ := exists_finite_inj_algHom_of_fg L B
  have hdim : (affineHilbertPolynomial (constantIdeal C₀)).natDegree ≤ 1 := by
    simpa using natDegree_affineHilbertPolynomial_le_of_mem (I := constantIdeal C₀)
      hC.out.ne_zero (Ideal.mem_span_singleton_self C₀)
  rw [natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,
    Nat.card_fin] at hdim
  rw [trdeg_fraction L B, trdeg_of_normalization u hu hfin]
  exact_mod_cast hdim
private theorem extend_constant (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (a : L) :
    extendX C₀ (algebraMap L FX a) = algebraMap L (ConstantSeedX C₀) a := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold extendX IsFractionRing.map
  rw [IsLocalization.map_eq]
  rw [IsScalarTower.algebraMap_apply L (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)]
  simp only [Polynomial.coe_mapRingHom, Polynomial.algebraMap_apply, Polynomial.map_C]
  rfl
private theorem graph_dim {k F E Q σ : Type} [Field k] [Field F] [Field E] [Field Q]
    [Finite σ] [Algebra k F] [Algebra k E] [Algebra k Q] [Algebra E Q]
    [IsScalarTower k E Q] (i : F →ₐ[k] Q) (f : MvPolynomial σ F →+* Q)
    (hf : ∀ a, f (MvPolynomial.C a) = i a)
    (hF : trdeg k F = 1) (hQ : trdeg E Q = 1) (hE : trdeg k E ≤ 1) :
    (affineHilbertPolynomial (RingHom.ker f)).natDegree ≤ 1 := by
  let : Algebra F Q := i.toRingHom.toAlgebra
  let : IsScalarTower k F Q := IsScalarTower.of_algHom i
  let φ : MvPolynomial σ F →ₐ[F] Q := ⟨f, hf⟩
  apply dim_of_field φ
  apply (Cardinal.add_le_add_iff_of_lt_aleph0 (γ := 1) (by simp)).mp
  calc
    trdeg F Q + 1 = trdeg k Q := by rw [add_comm, ← hF, trdeg_add_eq k F]
    _ = trdeg k E + 1 := by rw [← trdeg_add_eq k E, hQ]
    _ ≤ 1 + 1 := add_le_add_left hE 1
theorem chart_dimension {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) :
    (affineHilbertPolynomial (chartBase A)).natDegree ≤ 1 ∧
      (affineHilbertPolynomial (coefficientIdeal A)).natDegree ≤ 1 := by
  let E := ConstantSeedField C₀
  let Q := ConstantSeedX C₀
  have hFX : trdeg L FX = 1 := (trdeg_fraction L (Polynomial L)).trans Polynomial.trdeg_of_isDomain
  have hX : trdeg E Q = 1 := (trdeg_fraction E (Polynomial E)).trans Polynomial.trdeg_of_isDomain
  let i : FX →ₐ[L] Q := ⟨extendX C₀, extend_constant C₀⟩
  let u : ParameterRing n →ₐ[L] E :=
    ⟨MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate, MvPolynomial.eval₂Hom_C _ _⟩
  exact ⟨graph_dim i (chartBaseMap A) (MvPolynomial.eval₂Hom_C _ _) hFX hX (seed_trdeg C₀),
    dim_of_field u (seed_trdeg C₀)⟩
end
end K1_14_2_4_1_3
end
section
namespace K1_14_2_4_1_3
noncomputable section
open MvPolynomial
variable {k σ : Type*} [Field k]
private theorem strict_mul {I : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}
    (h : RegularLinearCut I f) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → ∀ x : MvPolynomial σ k ⧸ I,
      Ideal.Quotient.mk I f * x ∈ quotientDegreeLE I (d + 1) →
        x ∈ quotientDegreeLE I d := by
  obtain ⟨N, hN⟩ := h.boundary
  refine ⟨N, ?_⟩
  intro d hd x hfx
  have shrink : ∀ r, x ∈ quotientDegreeLE I (d + r) → x ∈ quotientDegreeLE I d := by
    intro r
    induction r with
    | zero => exact id
    | succ r ih =>
        intro hx
        apply ih
        exact hN (d + r) (by omega) x hx
          (quotientDegreeLE_mono I (by omega) hfx)
  obtain ⟨r, hr⟩ := exists_mem_quotientDegreeLE I x
  exact shrink r (quotientDegreeLE_mono I (by omega) hr)
variable [Finite σ]
private theorem hilbertFunction_cut {I : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}
    (h : RegularLinearCut I f) {d : ℕ}
    (hs : ∀ x : MvPolynomial σ k ⧸ I,
      Ideal.Quotient.mk I f * x ∈ quotientDegreeLE I (d + 1) →
        x ∈ quotientDegreeLE I d) :
    affineHilbertFunction (I ⊔ Ideal.span {f}) (d + 1) + affineHilbertFunction I d =
      affineHilbertFunction I (d + 1) := by
  let J := I ⊔ Ideal.span {f}
  have hIJ : I ≤ J := le_sup_left
  let U := quotientDegreeLE I d
  let V := quotientDegreeLE I (d + 1)
  let W := quotientDegreeLE J (d + 1)
  let π : V →ₗ[k] W :=
    ((Ideal.Quotient.factorₐ k hIJ).toLinearMap.domRestrict V).codRestrict W (fun z => by
      obtain ⟨p, hp, hz⟩ := mem_quotientDegreeLE.mp z.property
      change Ideal.Quotient.factor hIJ z.val ∈ W
      rw [← hz, Ideal.Quotient.factor_mk]
      exact mk_mem_quotientDegreeLE hp)
  let μ : U →ₗ[k] V :=
    ((LinearMap.mulLeft k (Ideal.Quotient.mk I f)).domRestrict U).codRestrict V (fun x => by
      change Ideal.Quotient.mk I f * x.val ∈ V
      have hm := mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I := I) h.degree) x.property
      simpa only [V, Nat.add_comm 1 d] using hm)
  have hπ : Function.Surjective π := by
    intro z
    obtain ⟨p, hp, hz⟩ := mem_quotientDegreeLE.mp z.property
    exact ⟨⟨Ideal.Quotient.mk I p, mk_mem_quotientDegreeLE hp⟩, Subtype.ext hz⟩
  have hμ : Function.Injective μ := by
    intro x y hxy
    exact Subtype.ext (h.regular (congrArg (fun z : V => z.val) hxy))
  have hexact : LinearMap.range μ = LinearMap.ker π := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I f * x.val) = 0
      rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)), zero_mul]
    · intro hz
      obtain ⟨p, hp, hpz⟩ := mem_quotientDegreeLE.mp z.property
      have hz' := congrArg (fun w : W => w.val) (LinearMap.mem_ker.mp hz)
      change Ideal.Quotient.factor hIJ z.val = 0 at hz'
      rw [← hpz, Ideal.Quotient.factor_mk] at hz'
      have hm : p ∈ Ideal.span {f} ⊔ I := sup_comm I (Ideal.span {f}) ▸
        (Ideal.Quotient.eq_zero_iff_mem.mp hz' : p ∈ J)
      obtain ⟨a, b, hb, he⟩ := Ideal.mem_span_singleton_sup.mp hm
      have he' : Ideal.Quotient.mk I f * Ideal.Quotient.mk I a = z.val := by
        rw [← hpz, ← he, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero,
          mul_comm]
      have ha : Ideal.Quotient.mk I a ∈ U := hs _ (he'.symm ▸ z.property)
      exact ⟨⟨Ideal.Quotient.mk I a, ha⟩, Subtype.ext he'⟩
  have hrank := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top, ← hexact,
    LinearMap.finrank_range_of_inj hμ] at hrank
  exact hrank
theorem length_of_regularLinearCut {I : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}
    (hdim : (affineHilbertPolynomial I).natDegree ≤ 1) (h : RegularLinearCut I f) :
    Module.Finite k (cutQuotient I f) ∧
      (Module.finrank k (cutQuotient I f) : ℚ) = (affineHilbertPolynomial I).coeff 1 := by
  let J := I ⊔ Ideal.span {f}
  have hJdim : (affineHilbertPolynomial J).natDegree ≤
      (affineHilbertPolynomial I).natDegree - 1 :=
    (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le h.regular h.degree).1
  have hfinite : Module.Finite k (cutQuotient I f) :=
    (natDegree_affineHilbertPolynomial_eq_zero_iff (I := J)).mp (by omega)
  let : Module.Finite k (MvPolynomial σ k ⧸ J) := hfinite
  refine ⟨hfinite, ?_⟩
  obtain ⟨N, hN⟩ := strict_mul h
  obtain ⟨N₁, hN₁⟩ := exists_eval_affineHilbertPolynomial I
  obtain ⟨N₂, hN₂⟩ := exists_affineHilbertFunction_eq_finrank J
  let d := N + N₁ + N₂
  have hd : N ≤ d := by dsimp [d]; omega
  have hd₁ : N₁ ≤ d := by dsimp [d]; omega
  have hd₂ : N₂ ≤ d + 1 := by dsimp [d]; omega
  have hsum := hilbertFunction_cut h (hN d hd)
  rw [show I ⊔ Ideal.span {f} = J from rfl, hN₂ _ hd₂] at hsum
  have hsumQ : (Module.finrank k (cutQuotient I f) : ℚ) +
      (affineHilbertPolynomial I).eval (d : ℚ) =
      (affineHilbertPolynomial I).eval ((d + 1 : ℕ) : ℚ) := by
    rw [hN₁ d hd₁, hN₁ (d + 1) (by omega)]
    exact_mod_cast hsum
  have he (x : ℚ) : (affineHilbertPolynomial I).eval x =
      (affineHilbertPolynomial I).coeff 1 * x + (affineHilbertPolynomial I).coeff 0 := by
    nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hdim]
    simp
  simp only [he, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hsumQ
  linarith
end
end K1_14_2_4_1_3
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5
noncomputable section
open K1 K1_14 K1_14_2_4_1 MvPolynomial
open scoped TensorProduct
private theorem interpolate {F A ι : Type} [Field F] [CommRing A] [Algebra F A]
    [Fintype ι] [DecidableEq ι] (f : ι → A →ₐ[F] F) (hf : Function.Injective f) :
    ∃ r : ι → A, ∀ i j, f j (r i) = if i = j then 1 else 0 := by
  classical
  have hsep (i j : ι) : ∃ x : A, f i x = 1 ∧ (i ≠ j → f j x = 0) := by
    by_cases h : i = j
    · exact ⟨1, map_one _, fun hn => (hn h).elim⟩
    · have hd : ∃ y : A, f i y ≠ f j y := by
        by_contra! hn
        exact h (hf (AlgHom.ext hn))
      obtain ⟨y, hy⟩ := hd
      let d := f i y - f j y
      have hd₀ : d ≠ 0 := sub_ne_zero.mpr hy
      refine ⟨algebraMap F A d⁻¹ * (y - algebraMap F A (f j y)), ?_, ?_⟩
      · simpa only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] using
          inv_mul_cancel₀ hd₀
      · intro _
        simp
  choose s hs using hsep
  refine ⟨fun i => ∏ k ∈ Finset.univ.erase i, s i k, ?_⟩
  intro i j
  rw [map_prod]
  split_ifs with hij
  · subst j
    exact Finset.prod_eq_one fun k _ => (hs i k).1
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      ((hs i j).2 hij)
private theorem independent_powers {F A ι : Type} [Field F] [CommRing A] [Algebra F A]
    [IsDomain A] [Fintype ι] [DecidableEq ι] (f : ι → A →ₐ[F] F) (r : ι → A)
    (hr : ∀ i j, f j (r i) = if i = j then 1 else 0)
    (a : A) (ha : a ≠ 0) (hf : ∀ i, f i a = 0) (k : ℕ) :
    LinearIndependent F (fun ij : Fin (k + 1) × ι => a ^ (ij.1 : ℕ) * r ij.2) := by
  induction k with
  | zero =>
    refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i, j⟩ => ?_
    have hi : i = 0 := Fin.eq_zero _
    subst i
    have hh := congrArg (f j) hc
    simpa [Fintype.sum_prod_type, hr, eq_comm] using hh
  | succ k ih =>
    refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i, j⟩ => ?_
    have hsplit :
        (∑ u : ι, c (0, u) • r u) +
            a * (∑ ij : Fin (k + 1) × ι, c (ij.1.succ, ij.2) • (a ^ (ij.1 : ℕ) * r ij.2)) = 0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at hc
      simpa only [Fintype.sum_prod_type, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
        pow_succ', Finset.mul_sum, mul_smul_comm, mul_assoc] using hc
    have hc₀ (u : ι) : c (0, u) = 0 := by
      have hh := congrArg (f u) hsplit
      simpa [hf, hr, eq_comm] using hh
    have htail : (∑ ij : Fin (k + 1) × ι,
        c (ij.1.succ, ij.2) • (a ^ (ij.1 : ℕ) * r ij.2)) = 0 := by
      have hz := hsplit
      simp only [hc₀, zero_smul, Finset.sum_const_zero, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left ha
    refine Fin.cases (hc₀ j) (fun i => ?_) i
    exact Fintype.linearIndependent_iff.mp ih (fun ij => c (ij.1.succ, ij.2)) htail (i, j)
theorem exists_independent_mark_powers {n : ℕ} (B : Ideal (ChartBaseRing n)) [B.IsPrime]
    (q : ParameterGeometry n) (hq : parameterInclusion n q ∉ B)
    (V : Finset K) (pt : K → Fin 2 ⊕ Fin n → FX) (hinj : Set.InjOn pt (V : Set K))
    (hpt : ∀ γ ∈ V, pt γ ∈ zeroLocus FX B ∧ aeval (pt γ) (parameterInclusion n q) = 0) :
    ∃ r : (↥V) → Base B, ∀ k,
      LinearIndependent (SlopeField n) (fun ij : Fin (k + 1) × (↥V) =>
        extendBase B ((Ideal.Quotient.mk B (parameterInclusion n q)) ^ (ij.1 : ℕ) * r ij.2)) := by
  classical
  let pts : (↥V) → zeroLocus FX B := fun i => ⟨pt i.1, (hpt i.1 i.2).1⟩
  let e := zeroLocusPointHom B ∘ pts
  have he : Function.Injective e := (zeroLocusPointHom_injective B).comp (fun i j h =>
    Subtype.ext (hinj i.2 j.2 (congrArg Subtype.val h)))
  obtain ⟨r, hr⟩ := interpolate e he
  refine ⟨r, fun k => ?_⟩
  let a := Ideal.Quotient.mk B (parameterInclusion n q)
  have ha : a ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hq
  have hz (i : (↥V)) : e i a = 0 := (hpt i.1 i.2).2
  exact Module.Flat.linearIndependent_one_tmul (S := SlopeField n)
    (independent_powers e r hr a ha hz k)
theorem parameterEval_map {n : ℕ} (B : Ideal (ChartBaseRing n)) (q : ParameterGeometry n) :
    parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) q) =
      extendBase B (Ideal.Quotient.mk B (parameterInclusion n q)) := by
  let f : ParameterGeometry n →+* ExtendedBase B :=
    (parameterEval B).toRingHom.comp (MvPolynomial.map (algebraMap FX (SlopeField n)))
  let g : ParameterGeometry n →+* ExtendedBase B :=
    (extendBase B).toRingHom.comp ((Ideal.Quotient.mk B).comp (parameterInclusion n))
  have h : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) (MvPolynomial.C x)) =
        extendBase B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.C x)))
      rw [MvPolynomial.map_C, MvPolynomial.rename_C, parameterEval, MvPolynomial.aeval_C]
      change algebraMap (SlopeField n) (ExtendedBase B) (algebraMap FX (SlopeField n) x) =
        extendBase B (algebraMap FX (Base B) x)
      rw [AlgHom.commutes]
      rfl
    · intro i
      change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n))
        (MvPolynomial.X i)) =
        extendBase B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.X i)))
      rw [MvPolynomial.map_X, MvPolynomial.rename_X, parameterEval, MvPolynomial.aeval_X]
  exact DFunLike.congr_fun h q
theorem parameterClass_mem {n d : ℕ} (B : Ideal (ChartBaseRing n)) (q : ParameterGeometry n)
    (h : q.totalDegree ≤ d) :
    extendBase B (Ideal.Quotient.mk B (parameterInclusion n q)) ∈ parameterDegreeLE B d := by
  refine ⟨MvPolynomial.map (algebraMap FX (SlopeField n)) q, ?_, parameterEval_map B q⟩
  exact (mem_restrictTotalDegree _ _ _).2 (le_trans (by
    rw [totalDegree_eq, totalDegree_eq]
    exact Finset.sup_mono (support_map_subset _ _)) h)
theorem map_powerSpan_le {F A : Type} [Field F] [CommRing A] [Algebra F A]
    (a b : A) {W U : Submodule F A} (h : W.map (LinearMap.mulLeft F b) ≤ U) (k : ℕ) :
    (powerSpan a W k).map (LinearMap.mulLeft F b) ≤ powerSpan a U k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change (W ⊔ (powerSpan a W k).map (LinearMap.mulLeft F a)).map (LinearMap.mulLeft F b) ≤
      U ⊔ (powerSpan a U k).map (LinearMap.mulLeft F a)
    rw [Submodule.map_sup, ← Submodule.map_comp]
    refine sup_le (h.trans le_sup_left) ?_
    rw [show (LinearMap.mulLeft F b).comp (LinearMap.mulLeft F a) =
        (LinearMap.mulLeft F a).comp (LinearMap.mulLeft F b) by
      ext y
      exact mul_left_comm b a y, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans le_sup_right
end
end K1_14_2_4_1_5
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5
noncomputable section
open K1 K1_14 K1_14_2_4_1 MvPolynomial
def c1 : Prop :=
  ∀ (n : ℕ) (B : Ideal (ChartBaseRing n)), B.IsPrime →
    (affineHilbertPolynomial B).natDegree ≤ 1 →
    ∃ D : ℕ, ∀ k : ℕ, parameterDegreeLE B (D + k) ≤
      powerSpan (F := SlopeField n) (genericLinear B) (parameterDegreeLE B D) k
def c2 : Prop :=
  ∀ (n H : ℕ) (B : Ideal (ChartBaseRing n)), B.IsPrime → BaseHeight B H →
    ∀ W : Submodule (SlopeField n) (ExtendedBase B), Module.Finite (SlopeField n) W →
    ∃ C : ℕ, ∀ k : ℕ,
      Module.finrank (SlopeField n) (powerSpan (F := SlopeField n) (genericLinear B) W k) ≤ C + k * H
set_option maxHeartbeats 1000000 in
theorem of_children (h₁ : c1) (h₂ : c2) : K1_14_2_4_1.c5 := by
  classical
  intro n H B hB hH q hq V pt hinj hpt
  let : B.IsPrime := hB
  obtain ⟨D, hD⟩ := h₁ n B hB hH.dimension
  obtain ⟨r, hr⟩ := exists_independent_mark_powers B q hq V pt hinj hpt
  let mulMark (j : ↥V) : ExtendedBase B →ₗ[SlopeField n] ExtendedBase B :=
    LinearMap.mulLeft (SlopeField n) (extendBase B (r j))
  let pieces (j : ↥V) : Submodule (SlopeField n) (ExtendedBase B) :=
    (parameterDegreeLE B D).map (mulMark j)
  let W := iSup pieces
  have piece_finite (j : ↥V) : Module.Finite (SlopeField n) (pieces j) := by
    dsimp only [pieces]
    infer_instance
  let : ∀ j, Module.Finite (SlopeField n) (pieces j) := piece_finite
  let : Module.Finite (SlopeField n) W := Submodule.finite_iSup pieces
  obtain ⟨C, hC⟩ := h₂ n H B hB hH W inferInstance
  have hcount (k : ℕ) : (k + 1) * V.card ≤ C + (k * q.totalDegree) * H := by
    let S := powerSpan (F := SlopeField n) (genericLinear B) W (k * q.totalDegree)
    let v (ij : Fin (k + 1) × (↥V)) :=
      extendBase B ((Ideal.Quotient.mk B (parameterInclusion n q)) ^ (ij.1 : ℕ) * r ij.2)
    have hmem (ij : Fin (k + 1) × (↥V)) : v ij ∈ S := by
      obtain ⟨i, j⟩ := ij
      have hdeg : (q ^ (i : ℕ)).totalDegree ≤ D + k * q.totalDegree :=
        ((totalDegree_pow q (i : ℕ)).trans
          (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))).trans (Nat.le_add_left _ _)
      have hp := hD (k * q.totalDegree) (parameterClass_mem B _ hdeg)
      have hj : pieces j ≤ W := le_iSup pieces j
      have hm : (powerSpan (F := SlopeField n) (genericLinear B) (parameterDegreeLE B D)
          (k * q.totalDegree)).map (mulMark j) ≤ S :=
        map_powerSpan_le (F := SlopeField n) (A := ExtendedBase B) (genericLinear B)
          (extendBase B (r j)) (W := parameterDegreeLE B D) (U := W) hj (k * q.totalDegree)
      apply hm
      refine Submodule.mem_map.mpr ⟨_, hp, ?_⟩
      simp only [mulMark, v, LinearMap.mulLeft_apply, map_mul, map_pow]
      exact mul_comm _ _
    let w : Fin (k + 1) × (↥V) → S := fun ij => ⟨v ij, hmem ij⟩
    have hw : LinearIndependent (SlopeField n) w :=
      LinearIndependent.of_comp S.subtype (hr k)
    have h := hw.fintype_card_le_finrank
    exact (by simpa [S, Fintype.card_prod] using h.trans (hC (k * q.totalDegree)))
  by_contra! hn
  have hbad := Nat.mul_le_mul_left (C + 1) (Nat.succ_le_of_lt hn)
  have ht := hbad.trans (hcount C)
  rw [Nat.mul_succ, Nat.mul_assoc, Nat.succ_mul C (q.totalDegree * H)] at ht
  omega
end
end K1_14_2_4_1_5
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5_2
open scoped Polynomial
noncomputable abbrev polynomialAction {F A : Type} [Field F] [CommRing A] [Algebra F A]
    (a : A) : Algebra (Polynomial F) A := (Polynomial.aeval (R := F) a).toRingHom.toAlgebra
end K1_14_2_4_1_5_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_5_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_5
open scoped Polynomial TensorProduct
private def slopeInclusion (n : ℕ) : ParameterGeometry n →+* SourceRing n :=
  (MvPolynomial.rename some).toRingHom
private def slopeToSlice (n : ℕ) : SlopeField n →+* SliceField n :=
  IsFractionRing.lift (K := SlopeField n) (g := (algebraMap (SourceRing n) (SliceField n)).comp (slopeInclusion n))
    ((IsFractionRing.injective (SourceRing n) (SliceField n)).comp (MvPolynomial.rename_injective _ (Option.some_injective (Fin n))))
def offsetEval (n : ℕ) : (Polynomial (SlopeField n)) →+* SliceField n :=
  Polynomial.eval₂RingHom (slopeToSlice n) (sliceVariable (n := n) none)
abbrev offsetAlgebra (n : ℕ) : Algebra (Polynomial (SlopeField n)) (SliceField n) :=
  (offsetEval n).toAlgebra
attribute [local instance] offsetAlgebra
local instance (priority := 2000) offsetModule (n : ℕ) :
    Module (Polynomial (SlopeField n)) (SliceField n) :=
  @Algebra.toModule _ _ _ _ (offsetAlgebra n)
private def sourceToPolynomial (n : ℕ) : SourceRing n →+* (Polynomial (SlopeField n)) :=
  (Polynomial.mapRingHom (algebraMap (ParameterGeometry n) (SlopeField n))).comp
    (MvPolynomial.optionEquivLeft FX (Fin n)).toRingEquiv.toRingHom
private theorem sourceToPolynomial_injective (n : ℕ) :
    Function.Injective (sourceToPolynomial n) :=
  (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    (MvPolynomial.optionEquivLeft FX (Fin n)).injective
private theorem offset_source (n : ℕ) :
    (offsetEval n).comp (sourceToPolynomial n) = algebraMap (SourceRing n) (SliceField n) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [sourceToPolynomial, offsetEval, slopeToSlice, slopeInclusion,
      RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  · intro i
    cases i <;> simp [sourceToPolynomial, offsetEval, slopeToSlice, slopeInclusion,
      RingHom.comp_apply, IsFractionRing.lift_algebraMap, sliceVariable]
private def sliceToFraction (n : ℕ) : SliceField n →+* FractionRing (Polynomial (SlopeField n)) :=
  IsFractionRing.lift (K := SliceField n)
    (g := (algebraMap (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))).comp
      (sourceToPolynomial n))
    ((IsFractionRing.injective (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))).comp
      (sourceToPolynomial_injective n))
private theorem offset_injective (n : ℕ) : Function.Injective (offsetEval n) := by
  let m := algebraMap (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))
  have he : (sliceToFraction n).comp (offsetEval n) = m := by
    apply Polynomial.ringHom_ext
    · have hc : (sliceToFraction n).comp (slopeToSlice n) = m.comp Polynomial.C := by
        apply IsFractionRing.ringHom_ext (A := ParameterGeometry n)
        intro c
        simp only [RingHom.comp_apply, slopeToSlice, IsFractionRing.lift_algebraMap,
          sliceToFraction]
        change m (sourceToPolynomial n (MvPolynomial.rename some c)) =
          m (Polynomial.C (algebraMap (ParameterGeometry n) (SlopeField n) c))
        have h : (MvPolynomial.optionEquivLeft FX (Fin n)) (MvPolynomial.rename some c) =
            Polynomial.C c := by
          have hcomp : (MvPolynomial.optionEquivLeft FX (Fin n)).toAlgHom.comp
              (MvPolynomial.rename some) = Polynomial.CAlgHom (R := FX) := by
            apply MvPolynomial.algHom_ext
            intro i
            simp
          exact DFunLike.congr_fun hcomp c
        change m (Polynomial.map (algebraMap (ParameterGeometry n) (SlopeField n))
          (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.rename some c))) = _
        rw [h, Polynomial.map_C]
      intro c
      simpa [offsetEval, RingHom.comp_apply] using DFunLike.congr_fun hc c
    · simp only [RingHom.comp_apply, offsetEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        sliceVariable, sliceToFraction, IsFractionRing.lift_algebraMap]
      change m (Polynomial.map (algebraMap (ParameterGeometry n) (SlopeField n))
        (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.X none))) = m Polynomial.X
      rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X]
  intro x y h
  have h' := congrArg (sliceToFraction n) h
  change ((sliceToFraction n).comp (offsetEval n)) x =
    ((sliceToFraction n).comp (offsetEval n)) y at h'
  rw [he] at h'
  exact IsFractionRing.injective (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n))) h'
private theorem fractionField_of_fractions {R E : Type} [CommRing R] [Field E]
    (f : R →+* E) (hf : Function.Injective f)
    (h : ∀ z : E, ∃ x y : R, z = f x / f y) :
    @IsFractionRing R _ E _ f.toAlgebra := by
  let : Algebra R E := f.toAlgebra
  let : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr hf
  exact IsFractionRing.of_field R E h
theorem offset_isFractionRing (n : ℕ) :
    @IsFractionRing (Polynomial (SlopeField n)) _ (SliceField n) _ (offsetAlgebra n) := by
  apply fractionField_of_fractions (offsetEval n) (offset_injective n)
  intro x
  obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (SourceRing n) x
  use sourceToPolynomial n r, sourceToPolynomial n s
  change _ = ((offsetEval n).comp (sourceToPolynomial n)) r /
    ((offsetEval n).comp (sourceToPolynomial n)) s
  rw [offset_source]
theorem offsetEval_X (n : ℕ) : offsetEval n Polynomial.X = sliceVariable (n := n) none :=
  Polynomial.eval₂_X _ _
private theorem slopeToSlice_some {n : ℕ} (i : Fin n) :
    slopeToSlice n (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) =
      sliceVariable (some i) := by
  simp [slopeToSlice, slopeInclusion, IsFractionRing.lift_algebraMap, sliceVariable]
private theorem slopeToSlice_commutes (n : ℕ) (x : FX) :
    slopeToSlice n (algebraMap FX (SlopeField n) x) = algebraMap FX (SliceField n) x := by
  change slopeToSlice n (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.C x)) =
    algebraMap (SourceRing n) (SliceField n) (MvPolynomial.C x)
  simp [slopeToSlice, slopeInclusion, IsFractionRing.lift_algebraMap]
local instance {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    Algebra (Polynomial (SlopeField n)) (ExtendedBase B) :=
  polynomialAction (genericLinear B)
local instance (priority := 2000) graphModule {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    Module (Polynomial (SlopeField n)) (ExtendedBase B) :=
  @Algebra.toModule _ _ _ _
    (show Algebra (Polynomial (SlopeField n)) (ExtendedBase B) from polynomialAction (genericLinear B))
abbrev LocalizedBase {n : ℕ} (B : Ideal (ChartBaseRing n)) :=
  SliceField n ⊗[(Polynomial (SlopeField n))] ExtendedBase B
private abbrev coordInto {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    Base B →+* LocalizedBase B :=
  (Algebra.TensorProduct.includeRight (A := SliceField n)).toRingHom.comp
    (extendBase B).toRingHom
private theorem scalarInto {n : ℕ} (B : Ideal (ChartBaseRing n)) (c : SlopeField n) :
    (1 : SliceField n) ⊗ₜ[(Polynomial (SlopeField n))] algebraMap (SlopeField n) (ExtendedBase B) c =
      algebraMap (SliceField n) (LocalizedBase B) (slopeToSlice n c) := by
  have h := Algebra.TensorProduct.tmul_one_eq_one_tmul
    (A := SliceField n) (B := ExtendedBase B) (Polynomial.C c)
  change offsetEval n (Polynomial.C c) ⊗ₜ[(Polynomial (SlopeField n))] (1 : ExtendedBase B) =
    1 ⊗ₜ[(Polynomial (SlopeField n))] Polynomial.aeval (genericLinear B) (Polynomial.C c) at h
  rw [offsetEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.aeval_C] at h
  exact h.symm
private abbrev sectionIdeal {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    Ideal (MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n)) :=
  B.map (MvPolynomial.map (algebraMap FX (SliceField n))) ⊔ Ideal.span {baseCut n}
private def sectionEval {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) →ₐ[SliceField n] LocalizedBase B :=
  MvPolynomial.aeval (fun i => coordInto B (Ideal.Quotient.mk B (MvPolynomial.X i)))
private theorem sectionEval_map {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    (sectionEval B).toRingHom.comp (MvPolynomial.map (algebraMap FX (SliceField n))) =
      (coordInto B).comp (Ideal.Quotient.mk B) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change sectionEval B (MvPolynomial.map (algebraMap FX (SliceField n)) (MvPolynomial.C c)) =
      coordInto B (Ideal.Quotient.mk B (MvPolynomial.C c))
    have hc : Ideal.Quotient.mk B (MvPolynomial.C c) = algebraMap FX (Base B) c := rfl
    rw [MvPolynomial.map_C, hc]
    change sectionEval B (MvPolynomial.C (algebraMap FX (SliceField n) c)) =
      (1 : SliceField n) ⊗ₜ[(Polynomial (SlopeField n))] extendBase B (algebraMap FX (Base B) c)
    have hscalar : extendBase B (algebraMap FX (Base B) c) =
        algebraMap (SlopeField n) (ExtendedBase B) (algebraMap FX (SlopeField n) c) := by
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul
        (A := SlopeField n) (B := Base B) c).symm
    rw [sectionEval, MvPolynomial.aeval_C, hscalar, scalarInto, slopeToSlice_commutes]
  · intro i
    change sectionEval B (MvPolynomial.map (algebraMap FX (SliceField n)) (MvPolynomial.X i)) =
      coordInto B (Ideal.Quotient.mk B (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
    exact MvPolynomial.aeval_X _ _
private theorem sectionEval_cut {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    sectionEval B (baseCut n) = 0 := by
  let incl : ExtendedBase B →ₐ[(Polynomial (SlopeField n))] LocalizedBase B :=
    Algebra.TensorProduct.includeRight
  have h₀ : incl (genericLinear B) =
      algebraMap (SliceField n) (LocalizedBase B) (sliceVariable (n := n) none) := by
    have h := Algebra.TensorProduct.tmul_one_eq_one_tmul
      (A := SliceField n) (B := ExtendedBase B) (Polynomial.X : (Polynomial (SlopeField n)))
    change (offsetEval n Polynomial.X) ⊗ₜ[(Polynomial (SlopeField n))] (1 : ExtendedBase B) =
      1 ⊗ₜ[(Polynomial (SlopeField n))] Polynomial.aeval (genericLinear B) Polynomial.X at h
    rw [offsetEval_X, Polynomial.aeval_X] at h
    exact h.symm
  have hi (i : Fin n) :
      incl (algebraMap (SlopeField n) (ExtendedBase B)
        (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i))) =
      algebraMap (SliceField n) (LocalizedBase B) (sliceVariable (some i)) := by
    rw [← slopeToSlice_some i]
    exact scalarInto B _
  simp only [baseCut, sectionEval, map_sub, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  apply sub_eq_zero.mpr
  rw [← h₀]
  change _ = incl (∑ i : Fin n,
    (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) •
      extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
  rw [map_sum]
  simp only [Algebra.smul_def, map_mul, hi]
  rfl
def sectionToLocalized {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    BaseSection B →ₐ[SliceField n] LocalizedBase B :=
  Ideal.Quotient.liftₐ (sectionIdeal B) (sectionEval B) <| by
    change sectionIdeal B ≤ RingHom.ker (sectionEval B).toRingHom
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro p hp
      change ((sectionEval B).toRingHom.comp (MvPolynomial.map
        (algebraMap FX (SliceField n)))) p = 0
      rw [sectionEval_map]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    · intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact sectionEval_cut B
theorem sectionToLocalized_surjective {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    Function.Surjective (sectionToLocalized B) := by
  let f := sectionToLocalized B
  let incl : ExtendedBase B →ₐ[(Polynomial (SlopeField n))] LocalizedBase B :=
    Algebra.TensorProduct.includeRight
  have hcoord (b : Base B) : coordInto B b ∈ f.range := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨Ideal.Quotient.mk (sectionIdeal B)
      (MvPolynomial.map (algebraMap FX (SliceField n)) p), ?_⟩
    exact DFunLike.congr_fun (sectionEval_map B) p
  have hincl (x : ExtendedBase B) : incl x ∈ f.range := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact f.range.add_mem hx hy
    | tmul c b =>
      have h : (c ⊗ₜ[FX] b : ExtendedBase B) =
          algebraMap (SlopeField n) (ExtendedBase B) c * extendBase B b := by
        change _ = (c ⊗ₜ[FX] (1 : Base B)) * (1 ⊗ₜ[FX] b)
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h, map_mul]
      apply f.range.mul_mem _ (hcoord b)
      rw [show incl (algebraMap (SlopeField n) (ExtendedBase B) c) = _ from scalarInto B c]
      exact f.range.algebraMap_mem _
  intro z
  change z ∈ f.range
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact f.range.add_mem hx hy
  | tmul s x =>
    have h : (s ⊗ₜ[(Polynomial (SlopeField n))] x : LocalizedBase B) =
        algebraMap (SliceField n) (LocalizedBase B) s * incl x := by
      change _ = (s ⊗ₜ[(Polynomial (SlopeField n))] (1 : ExtendedBase B)) *
        (1 ⊗ₜ[(Polynomial (SlopeField n))] x)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h]
    exact f.range.mul_mem (f.range.algebraMap_mem _) (hincl x)
end
end K1_14_2_4_1_5_2
end
section
set_option autoImplicit false
namespace K1_14_6_1
noncomputable section
open K1 K1_14
open scoped Polynomial
private abbrev Dual := TrivSqZeroExt FX FX
private abbrev incl := algebraMap (Polynomial L) FX
private def polyJet : (Polynomial L) →+* Dual where
  toFun g := (incl g, incl g.derivative)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' g h := by
    apply TrivSqZeroExt.ext
    · change incl (g + h) = incl g + incl h
      exact map_add _ _ _
    · change incl ((g + h).derivative) = incl g.derivative + incl h.derivative
      rw [map_add, map_add]
  map_mul' g h := by
    apply TrivSqZeroExt.ext
    · change incl (g * h) = incl g * incl h
      exact map_mul _ _ _
    · change incl ((g * h).derivative) =
        incl g * incl h.derivative + incl g.derivative * incl h
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, add_comm]
private theorem polyJet_fst (g : (Polynomial L)) : (polyJet g).fst = incl g := rfl
def rationalJet : FX →+* Dual :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial L)) (g := polyJet)
    (fun g => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      (isUnit_iff_ne_zero.mpr (by
        rw [polyJet_fst]
        simpa only [map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne (mem_nonZeroDivisors_iff_ne_zero.mp g.2))))
theorem rationalJet_incl (g : (Polynomial L)) : rationalJet (incl g) = polyJet g := by
  exact IsLocalization.lift_eq _ _
private theorem rationalJet_fst (a : FX) : (rationalJet a).fst = a := by
  have h : (TrivSqZeroExt.fstHom FX FX FX).toRingHom.comp rationalJet = RingHom.id FX := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L))
    apply RingHom.ext
    intro g
    exact congrArg TrivSqZeroExt.fst (rationalJet_incl g)
  exact RingHom.congr_fun h a
def Dx : FX →+ FX :=
  (TrivSqZeroExt.sndHom (R := FX) (M := FX)).toAddMonoidHom.comp rationalJet.toAddMonoidHom
theorem Dx_mul (a b : FX) : Dx (a * b) = a * Dx b + Dx a * b := by
  change (rationalJet (a * b)).snd = _
  rw [map_mul]
  change (rationalJet a).fst * Dx b + Dx a * (rationalJet b).fst = _
  rw [rationalJet_fst, rationalJet_fst]
theorem Dx_atX (g : (Polynomial K)) : Dx (atX g) = atX g.derivative := by
  change (rationalJet (incl (liftPoly g))).snd = _
  rw [rationalJet_incl]
  change incl (liftPoly g).derivative = incl (liftPoly g.derivative)
  rw [liftPoly, Polynomial.derivative_map, liftPoly]
theorem Dx_pow (a : FX) (n : ℕ) : Dx (a ^ n) = (n : FX) * a ^ (n - 1) * Dx a := by
  cases n with
  | zero =>
    change (rationalJet (a ^ 0)).snd = _
    simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ a (n + 1), Dx_mul, ih]
      push_cast
      simp only [pow_succ a n]
      ring
open MvPolynomial
end
end K1_14_6_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5_2
noncomputable section
open K1_14_2_4_1_5
open scoped Polynomial TensorProduct
variable {F A : Type} [Field F] [CommRing A] [Algebra F A]
private def boundedProducts {ι : Type} (a : A) (w : ι → A) (d : ℕ) :
    Submodule F A :=
  Submodule.span F (Set.range fun ij : Fin d × ι => a ^ (ij.1 : ℕ) * w ij.2)
private instance {ι : Type} [Finite ι] (a : A) (w : ι → A) (d : ℕ) :
    Module.Finite F (boundedProducts (F := F) a w d) :=
  Module.Finite.span_of_finite F (Set.finite_range _)
private theorem eval_mem_bounded {ι : Type} (a : A) (w : ι → A)
    {d : ℕ} (i : ι) (p : (Polynomial F)) (hp : p.degree < d) :
    Polynomial.aeval a p * w i ∈ boundedProducts (F := F) a w d := by
  let L : Polynomial.degreeLT F d →ₗ[F] A :=
    (LinearMap.mulRight F (w i)).comp
      ((Polynomial.aeval a).toLinearMap.comp (Polynomial.degreeLT F d).subtype)
  let x : Polynomial.degreeLT F d := ⟨p, Polynomial.mem_degreeLT.mpr hp⟩
  change L x ∈ boundedProducts (F := F) a w d
  rw [← (Polynomial.degreeLT.basis F d).sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨j, i⟩, ?_⟩
  simp [L]
private theorem powerSpan_le_bounded {ι : Type} (a : A) (w : ι → A)
    (W : Submodule F A) (hW : W = Submodule.span F (Set.range w)) (k : ℕ) :
    powerSpan a W k ≤ boundedProducts a w (k + 1) := by
  have hbase (d : ℕ) (hd : 0 < d) : W ≤ boundedProducts a w d := by
    rw [hW]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨⟨0, hd⟩, i⟩, by simp⟩
  induction k with
  | zero => exact hbase 1 (by decide)
  | succ k ih =>
    change W ⊔ (powerSpan a W k).map (LinearMap.mulLeft F a) ≤ boundedProducts a w (k + 1 + 1)
    refine sup_le (hbase _ (by omega)) ((Submodule.map_mono ih).trans ?_)
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, i⟩, rfl⟩
    change a * (a ^ (j : ℕ) * w i) ∈ boundedProducts (F := F) a w (k + 1 + 1)
    rw [← mul_assoc, ← pow_succ']
    apply Submodule.subset_span
    exact ⟨⟨j.succ, i⟩, rfl⟩
private theorem growth_of_relations (a : A) (W : Submodule F A)
    {m r : ℕ} (w : Fin m → A) (v : Fin r → A)
    (hW : W = Submodule.span F (Set.range w))
    (b : (Polynomial F)) (hb : b ≠ 0) (q : Fin m → Fin r → (Polynomial F))
    (hrel : ∀ i, Polynomial.aeval a b * w i = ∑ j, Polynomial.aeval a (q i j) * v j) :
    ∃ C : ℕ, ∀ k : ℕ, Module.finrank F (powerSpan a W k) ≤ C + k * r := by
  classical
  let D := Finset.univ.sup (fun ij : Fin m × Fin r => (q ij.1 ij.2).natDegree)
  have hD (i : Fin m) (j : Fin r) : (q i j).natDegree ≤ D :=
    Finset.le_sup (s := Finset.univ) (f := fun ij : Fin m × Fin r => (q ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j))
  refine ⟨(b.natDegree + 1) * m + (D + 1) * r, fun k => ?_⟩
  let U := boundedProducts (F := F) a w (b.natDegree + 1)
  let V := boundedProducts (F := F) a v (k + D + 1)
  have hUV : boundedProducts a w (k + 1) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l, i⟩, rfl⟩
    let p : (Polynomial F) := Polynomial.X ^ (l : ℕ)
    have hrem : (p % b).degree < b.natDegree + 1 :=
      (Polynomial.degree_mod_lt p hb).trans (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
    have hl : (p / b).natDegree ≤ k := Polynomial.natDegree_le_of_degree_le
      ((Polynomial.degree_div_le p b).trans
        (Polynomial.degree_X_pow_le _ |>.trans (by exact_mod_cast Nat.le_of_lt_succ l.isLt)))
    have hquot (j : Fin r) : (p / b * q i j).degree < k + D + 1 := by
      have h := (Polynomial.natDegree_mul_le (p := p / b) (q := q i j)).trans
        (Nat.add_le_add hl (hD i j))
      exact (Polynomial.degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    have hsplit : a ^ (l : ℕ) * w i =
        (∑ j, Polynomial.aeval a (p / b * q i j) * v j) +
          Polynomial.aeval a (p % b) * w i := by
      have h := congrArg (fun x : (Polynomial F) => Polynomial.aeval a x * w i)
        (EuclideanDomain.div_add_mod p b).symm
      change Polynomial.aeval a p * w i = _ at h
      rw [Polynomial.aeval_X_pow] at h
      simp only [map_add, map_mul, add_mul] at h ⊢
      rw [h, mul_comm (Polynomial.aeval a b) (Polynomial.aeval a (p / b)),
        mul_assoc, hrel i, Finset.mul_sum]
      simp only [mul_assoc]
    change a ^ (l : ℕ) * w i ∈ U ⊔ V
    rw [hsplit]
    exact (U ⊔ V).add_mem
      ((show V ≤ U ⊔ V from le_sup_right) (V.sum_mem fun j _ => eval_mem_bounded a v j _ (hquot j)))
      ((show U ≤ U ⊔ V from le_sup_left) (eval_mem_bounded a w i _ hrem))
  have bound (d e : ℕ) (u : Fin e → A) :
      Module.finrank F (boundedProducts (F := F) a u d) ≤ d * e := by
    let gen : Fin d × Fin e → A := fun ij => a ^ (ij.1 : ℕ) * u ij.2
    change (Set.range gen).finrank F ≤ d * e
    have hc : Fintype.card (Fin d × Fin e) = d * e := by simp [Fintype.card_prod]
    exact hc ▸ finrank_range_le_card (R := F) gen
  have h := (Submodule.finrank_mono ((powerSpan_le_bounded a w W hW k).trans hUV)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add (bound _ _ w) (bound _ _ v)))
  simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
theorem growth_of_localized (a : A) (W : Submodule F A) [Module.Finite F W]
    (E : Type) [Field E] [Algebra (Polynomial F) E] [IsFractionRing (Polynomial F) E]
    (hfinite : letI : Algebra (Polynomial F) A := polynomialAction a; Module.Finite E (E ⊗[(Polynomial F)] A)) :
    letI : Algebra (Polynomial F) A := polynomialAction a
    ∃ C : ℕ, ∀ k : ℕ, Module.finrank F (powerSpan a W k) ≤
      C + k * Module.finrank E (E ⊗[(Polynomial F)] A) := by
  classical
  let : Algebra (Polynomial F) A := polynomialAction a
  let : Module.Finite E (E ⊗[(Polynomial F)] A) := hfinite
  let R := (Polynomial F)
  let S := nonZeroDivisors R
  let T := E ⊗[R] A
  let f : A →ₗ[R] T := TensorProduct.mk R E A 1
  let : IsLocalizedModule S f := IsLocalization.tensorProduct_isLocalizedModule S E
  let bW := Module.finBasis F W
  let w := W.subtype ∘ bW
  have hW : W = Submodule.span F (Set.range w) := by
    rw [show Set.range w = W.subtype '' Set.range bW from Set.range_comp _ _,
      ← Submodule.map_span, bW.span_eq, Submodule.map_subtype_top]
  let bT := Module.finBasis E T
  obtain ⟨s, hs⟩ := IsLocalizedModule.exist_integer_multiples_of_finite S f bT
  choose v hv using hs
  let c (ij : Fin (Module.finrank F W) × Fin (Module.finrank E T)) :=
    bT.repr (f (w ij.1)) ij.2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite S c
  choose g hg using hd
  have hlift (i : Fin (Module.finrank F W)) :
      f ((s.val * d.val) • w i) = f (∑ j, g (i,j) • v j) := by
    calc
      _ = s.val • (d.val • f (w i)) := by rw [map_smul, mul_smul]
      _ = s.val • (d.val • ∑ j, c (i,j) • bT j) := by rw [← bT.sum_repr (f (w i))]
      _ = ∑ j, g (i,j) • f (v j) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← smul_assoc d.val (c (i,j)) (bT j), ← hg (i,j), algebraMap_smul E,
          smul_comm s.val (g (i,j)), ← hv j]
      _ = _ := by simp
  choose t ht using fun i => IsLocalizedModule.exists_of_eq (S := S) (f := f) (hlift i)
  let e := ∏ i, t i
  let b := e.val * (s.val * d.val)
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp
    (show b ∈ S from mul_mem e.property (mul_mem s.property d.property))
  refine growth_of_relations a W w v hW b hb (fun i j => e.val * g (i,j)) ?_
  intro i
  change b • w i = ∑ j, (e.val * g (i,j)) • v j
  have he (x : A) : e.val • x = (∏ j ∈ Finset.univ.erase i, t j).val • (t i).val • x := by
    rw [← mul_smul]
    congr 1
    exact congrArg Subtype.val (Finset.prod_erase_mul Finset.univ t (Finset.mem_univ i)).symm
  rw [show b = e.val * (s.val * d.val) from rfl, mul_smul]
  simp only [mul_smul, ← Finset.smul_sum]
  rw [he, he]
  exact congrArg _ (by simpa only [Submonoid.smul_def, mul_smul] using ht i)
end
end K1_14_2_4_1_5_2
end
section
set_option autoImplicit false
namespace K1_14_6_1
noncomputable section
open K1 K1_14 MvPolynomial
open scoped Polynomial BigOperators
local notation "Y" => MvPolynomial.X (R := FX) (none : Option (Fin 2))
local notation "Pdy" => pderiv (R := FX) (none : Option (Fin 2))
abbrev derivativeAt (S : (Polynomial K)) (n : ℕ) : FX :=
  atX (((Polynomial.derivative (R := K))^[n]) S)
end
end K1_14_6_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_2
noncomputable section
open K1 K1_14 K1_14_2_4 K1_14_6_1 MvPolynomial
open scoped Polynomial
variable {n : ℕ}
abbrev markEval (t : Fin n → L) (S : (Polynomial K)) : SourceRing n →+* FX :=
  MvPolynomial.eval (markedPoint t S)
abbrev ordinate : SourceRing n := MvPolynomial.X none
abbrev separant (P : SourceRing n) : SourceRing n := pderiv none P
private theorem Dx_constant (a : L) : Dx (algebraMap L FX a) = 0 := by
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (n := p) (by decide)
  rw [map_pow, Dx_pow, CharP.cast_eq_zero FX p, zero_mul, zero_mul]
def partialX : SourceRing n →+ SourceRing n :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom Dx).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
theorem coeff_partialX (P : SourceRing n) (m : Option (Fin n) →₀ ℕ) :
    (partialX P).coeff m = Dx (P.coeff m) := rfl
private theorem partialX_C (a : FX) : partialX (C a : SourceRing n) = C (Dx a) := by
  classical
  ext m
  by_cases h : (0 : Option (Fin n) →₀ ℕ) = m <;> simp [coeff_partialX, coeff_C, h]
private theorem partialX_mul_X (Q : SourceRing n) (i : Option (Fin n)) :
    partialX (Q * MvPolynomial.X i) = partialX Q * MvPolynomial.X i := by
  classical
  ext m
  simp only [coeff_partialX, coeff_mul_X']
  split <;> simp
private theorem Dx_eval (t : Fin n → L) (S : (Polynomial K)) (P : SourceRing n) :
    Dx (markEval t S P) = markEval t S (partialX P) +
      atX S.derivative * markEval t S (separant P) := by
  classical
  let ev := markEval t S
  change Dx (ev P) = ev (partialX P) + atX S.derivative * ev (pderiv none P)
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev, partialX_C]
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, mul_add]
    ring
  | mul_X P i hP =>
    have hi : Dx (markedPoint t S i) =
        atX S.derivative * ev (pderiv none (MvPolynomial.X i)) := by
      cases i with
      | none => simp [markedPoint, ev, Dx_atX]
      | some j => simp [markedPoint, ev, pderiv_X, Dx_constant]
    simp only [map_mul, Dx_mul, hP, partialX_mul_X, pderiv_mul, map_add]
    rw [show ev (MvPolynomial.X i) = markedPoint t S i by simp [ev], hi]
    ring
def tangent (f P : SourceRing n) : SourceRing n :=
  separant f * partialX P - partialX f * separant P
def cleared (f : SourceRing n) : ℕ → SourceRing n
  | 0 => -partialX f
  | i + 1 => separant f * tangent f (cleared f i) -
      C ((2*i+1 : ℕ) : FX) * tangent f (separant f) * cleared f i
private theorem eval_tangent (f P : SourceRing n) (t : Fin n → L) (S : (Polynomial K))
    (hf : markEval t S f = 0) :
    markEval t S (tangent f P) = markEval t S (separant f) * Dx (markEval t S P) := by
  have h := Dx_eval t S f
  rw [hf, map_zero] at h
  rw [Dx_eval, tangent, map_sub, map_mul, map_mul]
  linear_combination -markEval t S (separant P) * (Eq.symm h)
private theorem cleared_product_rule (m : ℕ) (a v : FX) :
    a * (a * Dx (a^m * v)) - (m : FX) * (a * Dx a) * (a^m * v) =
      a^(m+2) * Dx v := by
  cases m with
  | zero => simp [pow_two, mul_assoc]
  | succ m =>
    rw [Dx_mul, Dx_pow, Nat.succ_sub_one, pow_add a (m+1) 2, pow_succ' a m]
    ring
theorem eval_cleared (f : SourceRing n) (t : Fin n → L) (S : (Polynomial K))
    (hf : markEval t S f = 0) (i : ℕ) :
    markEval t S (cleared f i) = markEval t S (separant f) ^ (2*i+1) * derivativeAt S (i+1) := by
  induction i with
  | zero =>
    have h := Dx_eval t S f
    rw [hf, map_zero] at h
    simp only [cleared, map_neg, Nat.mul_zero, Nat.zero_add, pow_one]
    change -markEval t S (partialX f) = markEval t S (separant f) * atX S.derivative
    linear_combination -(Eq.symm h)
  | succ i ih =>
    rw [cleared, map_sub, map_mul, map_mul, map_mul, eval_C, eval_tangent _ _ _ _ hf,
      eval_tangent _ _ _ _ hf, ih, cleared_product_rule,
      show 2*(i+1)+1 = 2*i+1+2 by omega, Dx_atX]
    congr 1
    exact congrArg atX (Function.iterate_succ_apply' _ _ _).symm
end
end K1_14_2_4_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_2
noncomputable section
open K1 K1_14 K1_14_2_4 MvPolynomial
open scoped Polynomial BigOperators
variable {n : ℕ}
private abbrev incl := algebraMap (Polynomial L) FX
abbrev center : FX := incl Polynomial.X
private def atCenter (n : ℕ) : Polynomial (ParameterRing n) →+* MvPolynomial (Fin n) FX :=
  Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (C center)
abbrev flatten (f : FamilyEquation n) : SourceRing n :=
  (optionEquivLeft FX (Fin n)).symm (f.map (atCenter n))
private theorem eval_atCenter (t : Fin n → L) :
    (MvPolynomial.eval (fun j => algebraMap L FX (t j))).comp (atCenter n) =
      incl.comp (Polynomial.mapRingHom (MvPolynomial.eval t)) := by
  apply Polynomial.ringHom_ext
  · intro q
    change MvPolynomial.eval (fun j => algebraMap L FX (t j))
      ((Polynomial.C q).eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)) =
        incl ((Polynomial.C q).map (MvPolynomial.eval t))
    rw [Polynomial.eval₂_C, Polynomial.map_C, MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp (algebraMap L FX) t q).symm.trans
      (IsScalarTower.algebraMap_apply L (Polynomial L) FX _)
  · change MvPolynomial.eval (fun j => algebraMap L FX (t j))
      (Polynomial.X.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)) =
        incl (Polynomial.X.map (MvPolynomial.eval t))
    rw [Polynomial.eval₂_X, eval_C, Polynomial.map_X]
theorem eval_flatten (t : Fin n → L) (S : (Polynomial K)) (f : FamilyEquation n) :
    markEval t S (flatten f) = incl ((specialize f t).eval (liftPoly S)) := by
  change MvPolynomial.eval (markedPoint t S) (flatten f) = _
  rw [show markedPoint t S = fun i => i.elim (atX S) (fun j => algebraMap L FX (t j)) by
    funext i
    cases i <;> rfl]
  rw [optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, Polynomial.eval_map,
    Polynomial.eval₂_map, eval_atCenter, specialize, Polynomial.eval_map, Polynomial.hom_eval₂]
  rfl
theorem eval_separant (t : Fin n → L) (S : (Polynomial K)) (f : FamilyEquation n) :
    markEval t S (separant (flatten f)) =
      incl ((specialize f t).derivative.eval (liftPoly S)) := by
  have h : separant (flatten f) = flatten f.derivative := by
    apply (optionEquivLeft FX (Fin n)).injective
    rw [optionEquivLeft_pderiv_none, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      Polynomial.derivative_map]
  rw [h, eval_flatten, specialize, specialize, Polynomial.derivative_map]
abbrev box (n a b : ℕ) := restrictBidegree (Fin n) FX a b
private theorem atCenter_degree (P : Polynomial (ParameterRing n))
    (hP : ∀ j, (P.coeff j).totalDegree ≤ 1) : (atCenter n P).totalDegree ≤ 1 := by
  change (P.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)).totalDegree ≤ 1
  rw [Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_pow (C : FX →+* MvPolynomial (Fin n) FX), totalDegree_C, add_zero]
  refine le_trans ?_ (hP j)
  exact Finset.sup_mono (support_map_subset (algebraMap L FX) (P.coeff j))
theorem flatten_bound {f : FamilyEquation n} {g : ℕ} (hf : FamilyDegree f g) :
    flatten f ∈ box n g 1 := by
  rw [mem_restrictBidegree]
  intro m hm
  have hc : m.some ∈ ((f.map (atCenter n)).coeff (m none)).support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    have h := optionEquivLeft_coeff_coeff FX (flatten f) (m none) m.some
    simp only [AlgEquiv.apply_symm_apply, Finsupp.optionElim_some] at h
    exact h.trans_ne hm
  have hc' : (f.map (atCenter n)).coeff (m none) ≠ 0 := by
    intro h
    simp [h] at hc
  refine ⟨(Polynomial.le_natDegree_of_ne_zero hc').trans (Polynomial.natDegree_map_le.trans hf.1),
    (le_totalDegree hc).trans ?_⟩
  rw [Polynomial.coeff_map]
  exact atCenter_degree _ (hf.2 (m none))
private theorem partialX_bound {P : SourceRing n} {a b : ℕ}
    (hP : P ∈ box n a b) : partialX P ∈ box n a b := by
  rw [mem_restrictBidegree] at hP ⊢
  intro m hm
  apply hP m
  contrapose! hm
  rw [notMem_support_iff] at hm ⊢
  rw [coeff_partialX, hm, map_zero]
theorem separant_bound {P : SourceRing n} {a b : ℕ}
    (hP : P ∈ box n a b) : separant P ∈ box n (a-1) b := by
  rw [mem_restrictBidegree_iff_weightedTotalDegree_le] at hP ⊢
  exact ⟨(weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hP.1 1),
    (weightedTotalDegree_pderiv_le _ _ _).trans hP.2⟩
private theorem tangent_bound {f P : SourceRing n} {g b a c : ℕ}
    (hf : f ∈ box n g b) (hP : P ∈ box n a c) (hg : 0 < g) :
    tangent f P ∈ box n (a+(g-1)) (c+b) := by
  have h1 := mul_mem_restrictBidegree (separant_bound hf) (partialX_bound hP)
  unfold tangent
  apply (box _ _ _).sub_mem
  · simpa only [Nat.add_comm] using h1
  · by_cases ha : a = 0
    · have hzero : P.degreeOf none = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply degreeOf_le_iff.mpr
        intro m hm
        simpa only [ha] using ((mem_restrictBidegree.mp hP) m hm).1
      rw [show separant P = 0 from pderiv_eq_zero_of_degreeOf_eq_zero hzero, mul_zero]
      exact (box _ _ _).zero_mem
    · have h2 := mul_mem_restrictBidegree (partialX_bound hf) (separant_bound hP)
      rwa [show g+(a-1) = a+(g-1) by omega, Nat.add_comm b c] at h2
theorem cleared_bound {f : SourceRing n} {g b : ℕ} (hg : 0 < g)
    (hf : f ∈ box n g b) (i : ℕ) :
    cleared f i ∈ box n (1+(2*i+1)*(g-1)) ((2*i+1)*b) := by
  induction i with
  | zero =>
    have h := (box _ _ _).neg_mem (partialX_bound hf)
    simpa only [cleared, Nat.mul_zero, Nat.zero_add, Nat.one_mul, show 1+(g-1) = g by omega]
      using h
  | succ i ih =>
    have ha := separant_bound hf
    have h1 := mul_mem_restrictBidegree ha (tangent_bound hf ih hg)
    have h2 := mul_mem_restrictBidegree (tangent_bound hf ha hg) ih
    have h2' := (box _ _ _).smul_mem (((2*i+1 : ℕ) : FX)) h2
    rw [cleared]
    apply (box _ _ _).sub_mem
    · convert h1 using 2 <;> ring
    · rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul]
      convert h2' using 2 <;> ring
theorem box_pow {P : SourceRing n} {a b : ℕ} (hP : P ∈ box n a b) (i : ℕ) :
    P ^ i ∈ box n (i*a) (i*b) := by
  induction i with
  | zero =>
    simp only [pow_zero, Nat.zero_mul, mem_restrictBidegree]
    simp [support_one]
  | succ i ih =>
    simpa only [pow_succ, Nat.succ_mul] using mul_mem_restrictBidegree ih hP
theorem ordinate_mem : ordinate (n := n) ∈ box n 1 0 := by
  classical
  rw [mem_restrictBidegree, MvPolynomial.support_X]
  intro m hm
  rw [Finset.mem_singleton] at hm
  subst m
  simp
end
end K1_14_2_4_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5_2
open K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_5
open scoped Polynomial
theorem proof : K1_14_2_4_1_5.c2 := by
  intro n H B _ hH W hW
  let : Algebra (Polynomial (SlopeField n)) (ExtendedBase B) := polynomialAction (genericLinear B)
  let : Algebra (Polynomial (SlopeField n)) (SliceField n) := offsetAlgebra n
  let := offset_isFractionRing n
  let := hH.finite
  let := hW
  let f := (sectionToLocalized B).toLinearMap
  have hf : Function.Surjective f := sectionToLocalized_surjective B
  have hfinite : Module.Finite (SliceField n) (LocalizedBase B) := Module.Finite.of_surjective f hf
  have hlen : Module.finrank (SliceField n) (LocalizedBase B) ≤ H :=
    (LinearMap.finrank_le_finrank_of_surjective hf).trans hH.length
  obtain ⟨C, hC⟩ := growth_of_localized (genericLinear B) W (SliceField n) hfinite
  exact ⟨C, fun k => (hC k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hlen) C)⟩
end K1_14_2_4_1_5_2
end
section
set_option autoImplicit false
namespace K1_14_2_3
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
def rootImage (I : Ideal Ambient) : Ideal RootAmbient := I.comap rootIncl
def seedImage (I : Ideal Ambient) : Ideal Seeds := (rootImage I).comap rootSeeds
def constantCoefficients : L →+* FX :=
  (algebraMap (Polynomial L) FX).comp (Polynomial.C : L →+* (Polynomial L))
def DefinedOverConstants (P : Ideal Seeds) : Prop :=
  ∃ C : MvPolynomial (Fin 2) L, Irreducible C ∧
    P = Ideal.span {MvPolynomial.map constantCoefficients C}
def SeedSlice (I : Ideal Ambient) : Prop :=
  I.IsPrime ∧ ringKrullDim (CoordinateRing I) = 1 ∧
  Module.Finite SeedField (JetSeedSection I) ∧
  0 < Module.finrank SeedField (JetSeedSection I)
def seedLength (I : Ideal Ambient) : ℕ := Module.finrank SeedField (JetSeedSection I)
def yLength (I : Ideal Ambient) : ℕ := Module.finrank SeedField (JetYSection I)
end
end K1_14_2_3
end
end
end UnitChartSection

section UnitLegacyPart136
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
end UnitLegacyPart136

section UnitLegacyPart145
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_13_5_5_2
noncomputable section
open K1_13 MvPolynomial
open scoped Polynomial TensorProduct nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section ScalarExtension
variable {F E σ : Type*} [Field F] [Field E] [Algebra F E]
private def quotientTensor (I : Ideal (MvPolynomial σ F)) :
    E ⊗[F] (MvPolynomial σ F ⧸ I) ≃ₐ[E]
      MvPolynomial σ E ⧸ I.map (MvPolynomial.map (algebraMap F E)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) F E
  let ι : MvPolynomial σ F →ₐ[F] E ⊗[F] MvPolynomial σ F := Algebra.TensorProduct.includeRight
  have hcomp : e.toRingHom.comp ι.toRingHom = MvPolynomial.map (algebraMap F E) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[F] p) = _
    simp [e]
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := F) E _ E I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  exact ((Ideal.map_map (I := I) ι.toRingHom e.toRingHom).trans
    (congrArg (fun f => I.map f) hcomp)).symm
private theorem quotientTensor_tmul_one (I : Ideal (MvPolynomial σ F)) (p : MvPolynomial σ F) :
    quotientTensor (E := E) I (1 ⊗ₜ[F] (Ideal.Quotient.mk I p)) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap F E) p) := by
  simp [quotientTensor]
theorem hilbertFunction_map (I : Ideal (MvPolynomial σ F)) (n : ℕ) :
    affineHilbertFunction (I.map (MvPolynomial.map (algebraMap F E))) n =
      affineHilbertFunction I n := by
  let e := (quotientTensor (E := E) I).toLinearEquiv
  let V := quotientDegreeLE I n
  have h : (V.baseChange E).map e.toLinearMap =
      quotientDegreeLE (I.map (MvPolynomial.map (algebraMap F E))) n := by
    dsimp only [V, quotientDegreeLE, restrictTotalDegree]
    simp only [restrictSupport_eq_span, Submodule.map_span, Submodule.baseChange_span,
      Set.image_image]
    congr 1
    apply Set.image_congr
    intro m hm
    change quotientTensor (E := E) I (1 ⊗ₜ[F] (Ideal.Quotient.mk I (monomial m 1))) =
      Ideal.Quotient.mk _ (monomial m 1)
    rw [quotientTensor_tmul_one, MvPolynomial.map_monomial, map_one]
  rw [affineHilbertFunction, ← h,
    ← (Submodule.equivMapOfInjective e.toLinearMap e.injective (V.baseChange E)).finrank_eq,
    ← (Submodule.toBaseChange.toLinearEquiv E V).finrank_eq, Module.finrank_baseChange]
  rfl
theorem hilbertPolynomial_map [Finite σ] (I : Ideal (MvPolynomial σ F)) :
    affineHilbertPolynomial (I.map (MvPolynomial.map (algebraMap F E))) =
      affineHilbertPolynomial I := by
  obtain ⟨n, hn⟩ := exists_eval_affineHilbertPolynomial I
  symm
  apply eq_affineHilbertPolynomial_of_eval_eq (N₀ := n)
  intro m hm
  rw [hilbertFunction_map]
  exact hn m hm
end ScalarExtension
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end K1_13_5_5_2
end
section
namespace K1_14_2_4_1_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 MvPolynomial
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    (affineHilbertPolynomial (coefficientIdeal A)).natDegree ≤ 1 →
    RegularLinearCut (extendedIdeal (SliceField n) (coefficientIdeal A)) (coefficientCut n) ∧
      RegularLinearCut (extendedIdeal SeedField (coefficientIdeal A)) (ordinateForm A.equation)
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    Module.Finite (SliceField n) (CoefficientSection A) →
    Module.Finite (SliceField n) (BaseSection (chartBase A)) ∧
      Module.finrank (SliceField n) (BaseSection (chartBase A)) ≤
        seedDegree A * Module.finrank (SliceField n) (CoefficientSection A)
def c3 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    0 < g → Module.Finite SeedField (RootYSection J) →
    Module.Finite SeedField (OrdinateSection A) →
    seedDegree A * Module.finrank SeedField (OrdinateSection A) ≤
      Module.finrank SeedField (RootYSection J)
theorem of_children (h1 : c1) (h2 : c2) (h3 : c3) : K1_14_2_4_1.c3 := by
  intro C₀ _ J g H n R A hg hroot hH
  obtain ⟨hdBase, hdCoeff⟩ := chart_dimension A
  obtain ⟨hparam, hord⟩ := h1 C₀ J g n R A hdCoeff
  have hp : affineHilbertPolynomial (extendedIdeal (SliceField n) (coefficientIdeal A)) =
      affineHilbertPolynomial (coefficientIdeal A) :=
    K1_13_5_5_2.hilbertPolynomial_map _
  have hy : affineHilbertPolynomial (extendedIdeal SeedField (coefficientIdeal A)) =
      affineHilbertPolynomial (coefficientIdeal A) :=
    K1_13_5_5_2.hilbertPolynomial_map _
  have hpdim : (affineHilbertPolynomial (extendedIdeal (SliceField n) (coefficientIdeal A))).natDegree
      ≤ 1 := by rwa [hp]
  have hydim : (affineHilbertPolynomial (extendedIdeal SeedField (coefficientIdeal A))).natDegree
      ≤ 1 := by rwa [hy]
  obtain ⟨hpf, hplen⟩ := length_of_regularLinearCut hpdim hparam
  obtain ⟨hyf, hylen⟩ := length_of_regularLinearCut hydim hord
  have hlen : Module.finrank (SliceField n) (CoefficientSection A) =
      Module.finrank SeedField (OrdinateSection A) := by
    rw [hp] at hplen
    rw [hy] at hylen
    exact_mod_cast hplen.trans hylen.symm
  obtain ⟨hfin, hbudget⟩ := h2 C₀ J g n R A hpf
  refine ⟨hdBase, hfin, hbudget.trans ?_⟩
  rw [hlen]
  exact (h3 C₀ J g n R A hg hroot hyf).trans hH
end
end K1_14_2_4_1_3
end
section
set_option maxHeartbeats 600000
namespace K1_14_2_4_1_3_2
noncomputable section
section OffsetLocalization
set_option linter.unusedSectionVars false
open MvPolynomial
open scoped nonZeroDivisors
abbrev WeightRing (k : Type*) [CommRing k] (n : ℕ) :=
  MvPolynomial (Option (Fin n)) k
variable {k σ S : Type*} [CommRing k] {n : ℕ}
variable [CommRing S] [Algebra k S] [Algebra (WeightRing k n) S]
variable [IsScalarTower k (WeightRing k n) S] [IsFractionRing (WeightRing k n) S]
abbrev WeightedRing (I : Ideal (MvPolynomial σ k)) :=
  MvPolynomial (Fin n) (MvPolynomial σ k ⧸ I)
def weightedOffset (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    WeightedRing (n := n) I :=
  ∑ i, MvPolynomial.X i * C (Ideal.Quotient.mk I (MvPolynomial.X (j i)))
def substitute (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    WeightRing k n →+* WeightedRing (n := n) I :=
  eval₂Hom (C.comp ((Ideal.Quotient.mk I).comp C)) (fun i =>
    i.elim (weightedOffset I j) MvPolynomial.X)
abbrev substitutedDenominators (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    Submonoid (WeightedRing (n := n) I) :=
  (WeightRing k n)⁰ |>.map (substitute I j).toMonoidHom
abbrev LocalizedWeights (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :=
  Localization (M := WeightedRing (n := n) I) (substitutedDenominators I j)
instance localizedWeightsCommRing (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    CommRing (LocalizedWeights I j) :=
  @OreLocalization.instCommRing (WeightedRing (n := n) I) inferInstance
    (substitutedDenominators I j) inferInstance
private def locScalars (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    S →+* LocalizedWeights I j :=
  IsLocalization.lift (M := (WeightRing k n)⁰)
    (g := (algebraMap _ (LocalizedWeights I j)).comp (substitute I j))
    (fun y => IsLocalization.map_units (M := substitutedDenominators I j)
      (LocalizedWeights I j) ⟨substitute I j y, y, y.property, rfl⟩)
instance localizedWeightsAlgebra (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    Algebra S (LocalizedWeights I j) := (locScalars I j).toAlgebra
theorem localizedWeights_scalar (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ)
    (r : WeightRing k n) :
    algebraMap S (LocalizedWeights I j) (algebraMap (WeightRing k n) S r) =
      algebraMap (WeightedRing (n := n) I) (LocalizedWeights I j) (substitute I j r) :=
  IsLocalization.lift_eq _ _
abbrev weight (i : Option (Fin n)) : S :=
  algebraMap (WeightRing k n) S (MvPolynomial.X i)
def genericCut (j : Fin n → σ) : MvPolynomial σ S :=
  (∑ i, C (weight (k := k) (S := S) (some i)) * MvPolynomial.X (j i)) - C (weight (k := k) (S := S) (n := n) none)
abbrev cutIdeal (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    Ideal (MvPolynomial σ S) :=
  I.map (MvPolynomial.map (algebraMap k S)) ⊔ Ideal.span {genericCut (k := k) j}
abbrev GenericSection (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :=
  MvPolynomial σ S ⧸ cutIdeal (S := S) I j
private def coordToSection (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    (MvPolynomial σ k ⧸ I) →+* GenericSection (S := S) I j :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap k S)))
    (fun _p hp => Ideal.Quotient.eq_zero_iff_mem.mpr
      (show _ ∈ cutIdeal (S := S) I j from
        (le_sup_left : I.map _ ≤ cutIdeal (S := S) I j) (Ideal.mem_map_of_mem _ hp)))
private def weightsToSection (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    WeightedRing (n := n) I →+* GenericSection (S := S) I j :=
  eval₂Hom (coordToSection I j) (fun i => algebraMap S _ (weight (k := k) (some i)))
private theorem weightsToSection_compat (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    (weightsToSection (S := S) I j).comp (substitute I j) =
      (algebraMap S (GenericSection (S := S) I j)).comp (algebraMap (WeightRing k n) S) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, substitute, eval₂Hom_C, weightsToSection,
      coordToSection, Ideal.Quotient.lift_mk, MvPolynomial.map_C]
    change _ = algebraMap S (GenericSection (S := S) I j)
      (algebraMap (WeightRing k n) S (algebraMap k (WeightRing k n) a))
    rw [← IsScalarTower.algebraMap_apply k (WeightRing k n) S]
    rfl
  · intro i
    cases i with
    | some i => simp [substitute, weightsToSection]
    | none =>
      have hz : Ideal.Quotient.mk (cutIdeal (S := S) I j) (genericCut (k := k) j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right : Ideal.span {genericCut (k := k) j} ≤ cutIdeal (S := S) I j)
          (Ideal.mem_span_singleton_self _))
      simp only [genericCut, map_sub, map_sum, map_mul, sub_eq_zero] at hz
      simp only [RingHom.comp_apply, substitute, eval₂Hom_X', Option.elim_none,
        weightedOffset, weightsToSection, map_sum, map_mul, eval₂Hom_C, coordToSection,
        Ideal.Quotient.lift_mk, MvPolynomial.map_X]
      exact hz
private def localizedToSection (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    LocalizedWeights I j →+* GenericSection (S := S) I j :=
  IsLocalization.lift (M := substitutedDenominators I j)
    (g := weightsToSection (S := S) I j) (by
      rintro ⟨_, r, hr, rfl⟩
      have h := DFunLike.congr_fun (weightsToSection_compat (S := S) I j) r
      change weightsToSection I j (substitute I j r) =
        algebraMap S _ (algebraMap (WeightRing k n) S r) at h
      change IsUnit (weightsToSection (S := S) I j (substitute I j r))
      rw [h]
      exact (IsLocalization.map_units S (⟨r, hr⟩ : (WeightRing k n)⁰)).map (algebraMap S _))
private theorem localizedToSection_scalar (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    (localizedToSection (S := S) I j).comp (algebraMap S (LocalizedWeights I j)) =
      algebraMap S (GenericSection (S := S) I j) := by
  apply IsLocalization.ringHom_ext (M := (WeightRing k n)⁰)
  apply RingHom.ext
  intro r
  have h := DFunLike.congr_fun (weightsToSection_compat (S := S) I j) r
  simpa [RingHom.comp_apply, localizedWeights_scalar, localizedToSection,
    IsLocalization.lift_eq] using h
private def polynomialToLocalized (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    MvPolynomial σ S →+* LocalizedWeights I j :=
  eval₂Hom (algebraMap S _) (fun i => algebraMap (WeightedRing (n := n) I) _
    (C (Ideal.Quotient.mk I (MvPolynomial.X i))))
private theorem polynomialToLocalized_coeff (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    (polynomialToLocalized (S := S) I j).comp (MvPolynomial.map (algebraMap k S)) =
      (algebraMap (WeightedRing (n := n) I) _).comp (C.comp (Ideal.Quotient.mk I)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, polynomialToLocalized, eval₂Hom_C]
    rw [IsScalarTower.algebraMap_apply k (WeightRing k n) S, localizedWeights_scalar]
    simp [substitute]
  · simp [polynomialToLocalized]
private def sectionToLocalized (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    GenericSection (S := S) I j →+* LocalizedWeights I j :=
  Ideal.Quotient.lift _ (polynomialToLocalized (S := S) I j) (by
    apply show cutIdeal (S := S) I j ≤ RingHom.ker (polynomialToLocalized (S := S) I j) from ?_
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro r hr
      change (polynomialToLocalized (S := S) I j).comp (MvPolynomial.map (algebraMap k S)) r = 0
      rw [polynomialToLocalized_coeff]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    · intro r hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      change polynomialToLocalized (S := S) I j (genericCut (k := k) j) = 0
      rw [genericCut, map_sub, sub_eq_zero]
      rw [map_sum (polynomialToLocalized (S := S) I j)]
      simp only [map_mul]
      simp only [polynomialToLocalized, eval₂Hom_C, eval₂Hom_X', weight,
        localizedWeights_scalar, substitute, Option.elim_none, Option.elim_some,
        weightedOffset, map_sum, map_mul])
private theorem localized_left_inv (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    (sectionToLocalized (S := S) I j).comp (localizedToSection (S := S) I j) =
      RingHom.id (LocalizedWeights I j) := by
  apply IsLocalization.ringHom_ext (M := substitutedDenominators I j)
  simp only [RingHom.comp_assoc, localizedToSection, IsLocalization.lift_comp,
    RingHom.id_comp]
  apply MvPolynomial.ringHom_ext
  · intro r
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h := DFunLike.congr_fun (polynomialToLocalized_coeff (S := S) I j) p
    simp only [weightsToSection, coordToSection, RingHom.comp_apply,
      eval₂Hom_C, Ideal.Quotient.lift_mk]
    change polynomialToLocalized (S := S) I j (MvPolynomial.map (algebraMap k S) p) = _
    exact h
  · intro i
    simp only [RingHom.comp_apply, weightsToSection, eval₂Hom_X']
    change polynomialToLocalized (S := S) I j (C (weight (k := k) (some i))) =
      algebraMap (WeightedRing (n := n) I) _ (MvPolynomial.X i)
    simp [polynomialToLocalized, localizedWeights_scalar, substitute]
private theorem localized_right_inv (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    (localizedToSection (S := S) I j).comp (sectionToLocalized (S := S) I j) =
      RingHom.id (GenericSection (S := S) I j) := by
  apply RingHom.ext
  intro r
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h : (localizedToSection (S := S) I j).comp (polynomialToLocalized (S := S) I j) =
      Ideal.Quotient.mk (cutIdeal (S := S) I j) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change localizedToSection (S := S) I j (polynomialToLocalized I j (C a)) =
        algebraMap S (GenericSection (S := S) I j) a
      simpa only [polynomialToLocalized, eval₂Hom_C, RingHom.comp_apply] using
        DFunLike.congr_fun (localizedToSection_scalar (S := S) I j) a
    · intro i
      simp [polynomialToLocalized, localizedToSection, IsLocalization.lift_eq,
        weightsToSection, coordToSection]
  exact DFunLike.congr_fun h p
def genericSectionEquiv (I : Ideal (MvPolynomial σ k)) (j : Fin n → σ) :
    GenericSection (S := S) I j ≃ₐ[S] LocalizedWeights I j where
  __ := RingEquiv.ofRingHom (sectionToLocalized (S := S) I j) (localizedToSection (S := S) I j)
    (localized_left_inv I j) (localized_right_inv I j)
  commutes' a := by
    change polynomialToLocalized (S := S) I j (C a) = _
    simp [polynomialToLocalized]
end OffsetLocalization
section RationalWeights
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open MvPolynomial
open scoped Polynomial nonZeroDivisors
abbrev RationalWeightRing (E : Type) [Field E] (n : ℕ) :=
  MvPolynomial (Fin n) (FractionRing (Polynomial E))
abbrev RationalWeightField (E : Type) [Field E] (n : ℕ) :=
  FractionRing (RationalWeightRing E n)
def abscissaMap {E F : Type} [Field E] [Field F] (f : E →+* F) :
    FractionRing (Polynomial E) →+* FractionRing (Polynomial F) :=
  IsFractionRing.map (j := Polynomial.mapRingHom f) (Polynomial.map_injective f f.injective)
theorem abscissaMap_comp {E F G : Type} [Field E] [Field F] [Field G]
    (f : E →+* F) (g : F →+* G) :
    (abscissaMap g).comp (abscissaMap f) = abscissaMap (g.comp f) := by
  apply IsFractionRing.ringHom_ext (A := (Polynomial E))
  intro p
  simp [abscissaMap, IsFractionRing.map, IsLocalization.map_eq, Polynomial.map_map]
abbrev rationalConstant {E : Type} [Field E] (a : E) : FractionRing (Polynomial E) :=
  algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C a)
def parameterEval {E : Type} [Field E] {n : ℕ} (f : L →+* E) (a : Fin n → E) :
    SourceRing n →+* RationalWeightRing E n :=
  eval₂Hom (C.comp (abscissaMap f))
    (fun i => i.elim (∑ j, MvPolynomial.X j * C (rationalConstant (a j))) MvPolynomial.X)
theorem parameterEval_comp {E F : Type} [Field E] [Field F] {n : ℕ}
    (f : L →+* E) (g : E →+* F) (a : Fin n → E) :
    (MvPolynomial.map (abscissaMap g)).comp (parameterEval f a) =
      parameterEval (g.comp f) (g ∘ a) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, parameterEval, eval₂Hom_C, MvPolynomial.map_C]
    exact congrArg C (DFunLike.congr_fun (abscissaMap_comp f g) r)
  · intro i
    cases i with
    | some i => simp [parameterEval]
    | none =>
      simp only [RingHom.comp_apply, parameterEval, eval₂Hom_X', Option.elim_none,
        map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, abscissaMap,
        IsFractionRing.map, IsLocalization.map_eq, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Function.comp_apply]
abbrev CoefficientField {E : Type} [Field E] [Algebra L E] {n : ℕ} (a : Fin n → E) :=
  IntermediateField.adjoin L (Set.range a)
def coefficientTuple {E : Type} [Field E] [Algebra L E] {n : ℕ} (a : Fin n → E) :
    Fin n → CoefficientField a :=
  fun i => ⟨a i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
abbrev coefficientParameter {E : Type} [Field E] [Algebra L E] {n : ℕ} (a : Fin n → E) :=
  parameterEval (algebraMap L (CoefficientField a)) (coefficientTuple a)
theorem coefficientParameter_injective {E : Type} [Field E] [Algebra L E] {n : ℕ}
    (a : Fin n → E) (h : Function.Injective (parameterEval (algebraMap L E) a)) :
    Function.Injective (coefficientParameter a) := by
  let F := CoefficientField a
  let g : F →+* E := F.val.toRingHom
  have he : (MvPolynomial.map (abscissaMap g)).comp (coefficientParameter a) =
      parameterEval (algebraMap L E) a := by
    rw [coefficientParameter, parameterEval_comp]
    rfl
  have hi : Function.Injective ((MvPolynomial.map (abscissaMap g)).comp (coefficientParameter a)) :=
    he.symm ▸ h
  intro x y hxy
  apply hi
  exact congrArg (MvPolynomial.map (abscissaMap g)) hxy
abbrev sliceAlgebra {E : Type} [Field E] {n : ℕ} (f : SourceRing n →+* RationalWeightRing E n)
    (hf : Function.Injective f) : Algebra (SliceField n) (RationalWeightField E n) :=
  (IsFractionRing.map (j := f) hf).toAlgebra
theorem sliceAlgebra_apply {E : Type} [Field E] {n : ℕ} (f : SourceRing n →+* RationalWeightRing E n)
    (hf : Function.Injective f) (r : SourceRing n) :
    @algebraMap (SliceField n) (RationalWeightField E n) _ _ (sliceAlgebra f hf)
        (algebraMap (SourceRing n) (SliceField n) r) =
      algebraMap (RationalWeightRing E n) (RationalWeightField E n) (f r) :=
  IsLocalization.map_eq (M := (SourceRing n)⁰) (T := (RationalWeightRing E n)⁰)
    (g := f) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf) r
end RationalWeights
section SeedGraph
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open MvPolynomial
open scoped nonZeroDivisors
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
variable {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n)
private def graphWeights :
    WeightedRing (n := n) (chartBase A) →+* RationalWeightRing (ConstantSeedField C₀) n :=
  MvPolynomial.map (RingHom.kerLift (chartBaseMap A))
private theorem graphWeights_injective : Function.Injective (graphWeights A) :=
  MvPolynomial.map_injective _ (RingHom.kerLift_injective (chartBaseMap A))
private theorem graphWeights_X (i : Fin n) :
    graphWeights A (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _
private theorem graphWeights_C (p : ChartBaseRing n) :
    graphWeights A (C (Ideal.Quotient.mk (chartBase A) p)) = C (chartBaseMap A p) :=
  MvPolynomial.map_C _ _
private theorem graph_substitute :
    (graphWeights A).comp (substitute (chartBase A) Sum.inr) =
      parameterEval (constToSeed C₀) A.coordinate := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, substitute, parameterEval, eval₂Hom_C, graphWeights_C,
      chartBaseMap]
    rfl
  · intro i
    cases i with
    | some i =>
      simp only [RingHom.comp_apply, substitute, parameterEval, eval₂Hom_X', Option.elim_some,
        graphWeights_X]
    | none =>
      simp only [RingHom.comp_apply, substitute, parameterEval, eval₂Hom_X', Option.elim_none,
        weightedOffset]
      rw [map_sum (graphWeights A)]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, graphWeights_X, graphWeights_C]
      simp only [chartBaseMap, eval₂Hom_X', Sum.elim_inr, Function.comp_apply]
      rfl
private def graphEquiv :
    BaseSection (chartBase A) ≃ₐ[SliceField n] LocalizedWeights (chartBase A) Sum.inr :=
  genericSectionEquiv (k := FX) (S := SliceField n) (chartBase A) Sum.inr
theorem graph_subsingleton (h : ¬ Function.Injective
    (parameterEval (constToSeed C₀) A.coordinate)) :
    Subsingleton (BaseSection (chartBase A)) := by
  classical
  have hker : ¬ ∀ p : SourceRing n,
      parameterEval (constToSeed C₀) A.coordinate p = 0 → p = 0 :=
    fun hk => h ((injective_iff_map_eq_zero _).mpr hk)
  obtain ⟨p, hp⟩ := not_forall.mp hker
  obtain ⟨hz, hp⟩ := not_imp.mp hp
  have hsub : substitute (chartBase A) Sum.inr p = 0 := by
    apply graphWeights_injective A
    rw [map_zero, ← RingHom.comp_apply, graph_substitute, hz]
  let d : substitutedDenominators (chartBase A) Sum.inr :=
    ⟨substitute (chartBase A) Sum.inr p, p, mem_nonZeroDivisors_iff_ne_zero.mpr hp, rfl⟩
  have hu := IsLocalization.map_units (M := substitutedDenominators (chartBase A) Sum.inr)
    (LocalizedWeights (chartBase A) Sum.inr) d
  change IsUnit (algebraMap _ _ (substitute (chartBase A) Sum.inr p)) at hu
  rw [hsub, map_zero] at hu
  let : Subsingleton (LocalizedWeights (chartBase A) Sum.inr) :=
    subsingleton_iff_zero_eq_one.mp (isUnit_zero_iff.mp hu)
  exact (graphEquiv A).injective.subsingleton
theorem graph_embedding (h : Function.Injective
    (parameterEval (constToSeed C₀) A.coordinate)) :
    letI := sliceAlgebra (parameterEval (constToSeed C₀) A.coordinate) h
    ∃ f : BaseSection (chartBase A) →ₐ[SliceField n]
      RationalWeightField (ConstantSeedField C₀) n, Function.Injective f := by
  let := sliceAlgebra (parameterEval (constToSeed C₀) A.coordinate) h
  let B := WeightedRing (n := n) (chartBase A)
  let T := LocalizedWeights (chartBase A) Sum.inr
  let E := RationalWeightField (ConstantSeedField C₀) n
  let M := substitutedDenominators (chartBase A) Sum.inr
  let q : B →+* E := (algebraMap (RationalWeightRing (ConstantSeedField C₀) n) E).comp
    (graphWeights A)
  have hq : Function.Injective q := by
    intro x y hxy
    apply graphWeights_injective A
    exact IsFractionRing.injective (RationalWeightRing (ConstantSeedField C₀) n) E hxy
  have hu (p : M) : IsUnit (q p) := by
    obtain ⟨d, hd, hd'⟩ := p.property
    change substitute (chartBase A) Sum.inr d = (p : B) at hd'
    rw [← hd']
    change IsUnit ((algebraMap (RationalWeightRing (ConstantSeedField C₀) n) E)
      (graphWeights A (substitute (chartBase A) Sum.inr d)))
    have hs : graphWeights A (substitute (chartBase A) Sum.inr d) =
        parameterEval (constToSeed C₀) A.coordinate d :=
      DFunLike.congr_fun (graph_substitute A) d
    rw [hs]
    suffices hn : algebraMap (RationalWeightRing (ConstantSeedField C₀) n) E
        (parameterEval (constToSeed C₀) A.coordinate d) ≠ 0 from hn.isUnit
    intro hz
    apply (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    apply h
    apply IsFractionRing.injective (RationalWeightRing (ConstantSeedField C₀) n) E
    simpa only [map_zero] using hz
  let e : T →+* E := IsLocalization.lift hu
  have he : Function.Injective e := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    exact ⟨fun hxy => by
      obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq (M := M) hxy
      exact (hu d).mul_left_cancel (by rw [← map_mul, ← map_mul, hd]),
      fun hxy => congrArg (algebraMap B T) (hq hxy)⟩
  have hc : e.comp (algebraMap (SliceField n) T) = algebraMap (SliceField n) E := by
    apply IsLocalization.ringHom_ext (M := (SourceRing n)⁰)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply]
    have hs := localizedWeights_scalar (S := SliceField n) (chartBase A) Sum.inr p
    rw [hs]
    have hl : e (algebraMap B T (substitute (chartBase A) Sum.inr p)) =
        q (substitute (chartBase A) Sum.inr p) :=
      IsLocalization.lift_eq hu _
    rw [hl, sliceAlgebra_apply]
    exact congrArg (algebraMap (RationalWeightRing (ConstantSeedField C₀) n) E)
      (DFunLike.congr_fun (graph_substitute A) p)
  let φ : T →ₐ[SliceField n] E := ⟨e, DFunLike.congr_fun hc⟩
  exact ⟨φ.comp (graphEquiv A).toAlgHom, he.comp (graphEquiv A).injective⟩
end SeedGraph
end
end K1_14_2_4_1_3_2
end
section
set_option maxHeartbeats 600000
namespace K1_14_2_4_1_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_3
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n)
    (h : Function.Injective (parameterEval (constToSeed C₀) A.coordinate)),
    letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    letI := sliceAlgebra (coefficientParameter A.coordinate)
      (coefficientParameter_injective A.coordinate h)
    Module.Finite (SliceField n) (CoefficientSection A) →
    ∃ f : CoefficientSection A →ₐ[SliceField n]
      RationalWeightField (CoefficientField A.coordinate) n, Function.Surjective f
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n)
    (h : Function.Injective (parameterEval (constToSeed C₀) A.coordinate)),
    letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    letI := sliceAlgebra (coefficientParameter A.coordinate)
      (coefficientParameter_injective A.coordinate h)
    letI := sliceAlgebra (parameterEval (constToSeed C₀) A.coordinate) h
    ∃ i : RationalWeightField (CoefficientField A.coordinate) n →ₐ[SliceField n]
        RationalWeightField (ConstantSeedField C₀) n,
      letI := i.toRingHom.toAlgebra
      Module.Finite (RationalWeightField (CoefficientField A.coordinate) n)
          (RationalWeightField (ConstantSeedField C₀) n) ∧
        Module.finrank (RationalWeightField (CoefficientField A.coordinate) n)
          (RationalWeightField (ConstantSeedField C₀) n) ≤ seedDegree A
private theorem transfer_rank {S B C F E : Type} [Field S] [CommRing B] [CommRing C]
    [Field F] [Field E] [Algebra S B] [Algebra S C] [aF : Algebra S F] [aE : Algebra S E]
    (hC : Module.Finite S C) (f : C →ₐ[S] F) (hf : Function.Surjective f)
    (j : B →ₐ[S] E) (hj : Function.Injective j) (i : F →ₐ[S] E) {d : ℕ}
    (hi : letI := i.toRingHom.toAlgebra
      Module.Finite F E ∧ Module.finrank F E ≤ d) :
    Module.Finite S B ∧ Module.finrank S B ≤ d * Module.finrank S C := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower S F E := IsScalarTower.of_algHom i
  have : Module.Finite S C := hC
  have : Module.Finite S F := Module.Finite.of_surjective f.toLinearMap hf
  have : Module.Finite F E := hi.1
  have : Module.Finite S E := Module.Finite.trans F E
  refine ⟨Module.Finite.of_injective j.toLinearMap hj, ?_⟩
  calc
    Module.finrank S B ≤ Module.finrank S E := j.toLinearMap.finrank_le_finrank_of_injective hj
    _ = Module.finrank S F * Module.finrank F E := (Module.finrank_mul_finrank S F E).symm
    _ ≤ d * Module.finrank S C := by
      rw [mul_comm (Module.finrank S F)]
      exact Nat.mul_le_mul hi.2 (f.toLinearMap.finrank_le_finrank_of_surjective hf)
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_4_1_3.c2 := by
  intro C₀ _ J g n R A hfinite
  classical
  by_cases h : Function.Injective (parameterEval (constToSeed C₀) A.coordinate)
  · let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    let coeffScalars := sliceAlgebra (coefficientParameter A.coordinate)
      (coefficientParameter_injective A.coordinate h)
    let seedScalars := sliceAlgebra (parameterEval (constToSeed C₀) A.coordinate) h
    obtain ⟨f, hf⟩ := h1 C₀ J g n R A h hfinite
    obtain ⟨i, hi⟩ := h2 C₀ J g n R A h
    obtain ⟨j, hj⟩ := graph_embedding A h
    exact transfer_rank (S := SliceField n) (B := BaseSection (chartBase A))
      (C := CoefficientSection A) (F := RationalWeightField (CoefficientField A.coordinate) n)
      (E := RationalWeightField (ConstantSeedField C₀) n)
      (aF := coeffScalars) (aE := seedScalars) hfinite f hf j hj i hi
  · have : Subsingleton (BaseSection (chartBase A)) := graph_subsingleton A h
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
end
end K1_14_2_4_1_3_2
end
section
namespace K1_14_2_4_1_3_2_2
noncomputable section
open Algebra MvPolynomial K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_3 K1_14_2_4_1_3_2
open scoped Polynomial BigOperators nonZeroDivisors
set_option maxHeartbeats 600000
private theorem trdeg_fraction (k B : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] : trdeg k (FractionRing B) = trdeg k B := by
  let : Algebra.IsAlgebraic B (FractionRing B) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).mpr inferInstance
  rw [← trdeg_add_eq k B, trdeg_eq_zero (R := B), add_zero]
private theorem trdeg_normalization {k B : Type} [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] {d : ℕ} (u : MvPolynomial (Fin d) k →ₐ[k] B)
    (hu : Function.Injective u) (hfin : u.Finite) : trdeg k B = d := by
  let P := MvPolynomial (Fin d) k
  let : Algebra P B := u.toRingHom.toAlgebra
  let : IsScalarTower k P B := IsScalarTower.of_algHom u
  let : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).mpr hu
  let : Module.Finite P B := hfin
  rw [← trdeg_add_eq k P, trdeg_eq_zero (R := P), add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin]
private theorem seed_trdeg (C₀ : ConstantSeeds) [hC : Fact (Irreducible C₀)] :
    trdeg L (ConstantSeedField C₀) ≤ 1 := by
  let B := ConstantSeedRing C₀
  obtain ⟨d, u, hu, hfin⟩ := exists_finite_inj_algHom_of_fg L B
  have hdim : (affineHilbertPolynomial (constantIdeal C₀)).natDegree ≤ 1 := by
    simpa using natDegree_affineHilbertPolynomial_le_of_mem (I := constantIdeal C₀)
      hC.out.ne_zero (Ideal.mem_span_singleton_self C₀)
  rw [natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,
    Nat.card_fin] at hdim
  rw [trdeg_fraction L B, trdeg_normalization u hu hfin]
  exact_mod_cast hdim
private theorem abscissaMap_constant {F E : Type} [Field F] [Field E] (f : F →+* E)
    (a : F) : abscissaMap f (rationalConstant a) = rationalConstant (f a) := by
  simp [abscissaMap, IsFractionRing.map, IsLocalization.map_eq]
private theorem coefficient_trdeg {E : Type} [Field E] [Algebra L E] {n : ℕ}
    (a : Fin n → E) (h : Function.Injective (parameterEval (algebraMap L E) a)) :
    1 ≤ trdeg L (CoefficientField a) := by
  classical
  apply Cardinal.one_le_iff_ne_zero.mpr
  intro hz
  let : Algebra.IsAlgebraic L (CoefficientField a) := trdeg_eq_zero_iff.mp hz
  have he : CoefficientField a = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  have ha (j : Fin n) : ∃ b : L, algebraMap L E b = a j := by
    have hm : a j ∈ CoefficientField a := IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
    rw [he, IntermediateField.mem_bot] at hm
    exact hm
  choose b hb using ha
  have hrel : (MvPolynomial.X none : SourceRing n) =
      ∑ j : Fin n, MvPolynomial.X (some j) * C (rationalConstant (b j)) := by
    apply h
    simp only [parameterEval, eval₂Hom_X', Option.elim_none, map_sum, map_mul, Option.elim_some,
      eval₂Hom_C, RingHom.comp_apply, abscissaMap_constant, hb]
  have hbad := congrArg (MvPolynomial.eval (fun i : Option (Fin n) => i.elim (1 : FX) (fun _ => 0)))
    hrel
  simp at hbad
private theorem seed_finite (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] {n : ℕ}
    (a : Fin n → ConstantSeedField C₀)
    (h : Function.Injective (parameterEval (constToSeed C₀) a)) :
    letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    Module.Finite (CoefficientField a) (ConstantSeedField C₀) := by
  let standardAlgebra : Algebra L (ConstantSeedField C₀) := inferInstance
  have hstandard : @Algebra.EssFiniteType L (ConstantSeedField C₀) _ _ standardAlgebra := by
    let : Algebra.EssFiniteType (ConstantSeedRing C₀) (ConstantSeedField C₀) :=
      Algebra.EssFiniteType.of_isLocalization _ (ConstantSeedRing C₀)⁰
    exact Algebra.EssFiniteType.comp L (ConstantSeedRing C₀) (ConstantSeedField C₀)
  have halgebra : standardAlgebra = (constToSeed C₀).toAlgebra :=
    Algebra.algebra_ext _ _ fun _ => rfl
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let F := CoefficientField a
  let : FaithfulSMul L F :=
    (faithfulSMul_iff_algebraMap_injective L F).mpr (algebraMap L F).injective
  let : FaithfulSMul F (ConstantSeedField C₀) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (ConstantSeedField C₀)).injective
  have hF : 1 ≤ trdeg L F := coefficient_trdeg a h
  have hE : trdeg L (ConstantSeedField C₀) ≤ 1 :=
    Eq.mp (congrArg (fun alg : Algebra L (ConstantSeedField C₀) =>
      letI := alg
      trdeg L (ConstantSeedField C₀) ≤ 1) halgebra) (seed_trdeg C₀)
  have hsum : trdeg F (ConstantSeedField C₀) + 1 ≤ 0 + 1 := calc
    trdeg F (ConstantSeedField C₀) + 1 ≤ trdeg F (ConstantSeedField C₀) + trdeg L F :=
      add_le_add_right hF _
    _ = trdeg L (ConstantSeedField C₀) := by rw [add_comm, trdeg_add_eq L F]
    _ ≤ 0 + 1 := by simpa using hE
  let : Algebra.IsAlgebraic F (ConstantSeedField C₀) := trdeg_eq_zero_iff.mp
    (le_antisymm ((Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp hsum) bot_le)
  let E := ConstantSeedField C₀
  let : Algebra.EssFiniteType L E :=
    Eq.mp (congrArg (fun alg => @Algebra.EssFiniteType L (ConstantSeedField C₀) _ _ alg)
      halgebra) hstandard
  let : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp L F E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
section RationalExtension
attribute [local instance] Polynomial.algebra MvPolynomial.algebraMvPolynomial
private abbrev abscissaAlgebra {F E : Type} [Field F] [Field E] [Algebra F E] :
    Algebra (FractionRing (Polynomial F)) (FractionRing (Polynomial E)) :=
  FractionRing.liftAlgebra (Polynomial F) (FractionRing (Polynomial E))
attribute [local instance] abscissaAlgebra
private theorem weightRing_injective {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} :
    Function.Injective (algebraMap (RationalWeightRing F n) (RationalWeightField E n)) := by
  have h1 : Function.Injective (algebraMap (RationalWeightRing F n) (RationalWeightRing E n)) := by
    rw [MvPolynomial.algebraMap_def]
    exact MvPolynomial.map_injective _ (algebraMap (FractionRing (Polynomial F))
      (FractionRing (Polynomial E))).injective
  have h2 : Function.Injective (algebraMap (RationalWeightRing E n) (RationalWeightField E n)) :=
    IsFractionRing.injective _ _
  have he : algebraMap (RationalWeightRing F n) (RationalWeightField E n) =
      (algebraMap (RationalWeightRing E n) (RationalWeightField E n)).comp
        (algebraMap (RationalWeightRing F n) (RationalWeightRing E n)) := rfl
  rw [he]
  exact h2.comp h1
private instance weightFaithful {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} :
    FaithfulSMul (RationalWeightRing F n) (RationalWeightField E n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr weightRing_injective
private abbrev weightAlgebra {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} :
    Algebra (RationalWeightField F n) (RationalWeightField E n) :=
  FractionRing.liftAlgebra (RationalWeightRing F n) (RationalWeightField E n)
attribute [local instance] weightAlgebra
private theorem abscissa_algebraMap {F E : Type} [Field F] [Field E] [Algebra F E] :
    algebraMap (FractionRing (Polynomial F)) (FractionRing (Polynomial E)) = abscissaMap (algebraMap F E) := by
  apply IsFractionRing.ringHom_ext (A := (Polynomial F))
  intro p
  change IsFractionRing.lift (FaithfulSMul.algebraMap_injective (Polynomial F) (FractionRing (Polynomial E)))
      (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p) = _
  rw [IsFractionRing.lift_algebraMap, IsScalarTower.algebraMap_apply (Polynomial F) (Polynomial E) (FractionRing (Polynomial E))]
  simp [abscissaMap, IsFractionRing.map, IsLocalization.map_eq]
private def weightEmbedding {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (p : SourceRing n →+* RationalWeightRing F n) (hp : Function.Injective p)
    (q : SourceRing n →+* RationalWeightRing E n) (hq : Function.Injective q)
    (h : (MvPolynomial.map (abscissaMap (algebraMap F E))).comp p = q) :
    letI := sliceAlgebra p hp
    letI := sliceAlgebra q hq
    RationalWeightField F n →ₐ[SliceField n] RationalWeightField E n := by
  let := sliceAlgebra p hp
  let := sliceAlgebra q hq
  let P := RationalWeightRing F n
  let Q := RationalWeightRing E n
  let F' := RationalWeightField F n
  let E' := RationalWeightField E n
  refine ⟨algebraMap F' E', ?_⟩
  suffices he : (algebraMap F' E').comp (algebraMap (SliceField n) F') =
      algebraMap (SliceField n) E' from RingHom.congr_fun he
  apply IsFractionRing.ringHom_ext (A := SourceRing n)
  intro r
  change algebraMap F' E' (algebraMap (SliceField n) F'
    (algebraMap (SourceRing n) (SliceField n) r)) = _
  rw [sliceAlgebra_apply, sliceAlgebra_apply]
  change IsFractionRing.lift (FaithfulSMul.algebraMap_injective P E')
      (algebraMap P F' (p r)) = _
  rw [IsFractionRing.lift_algebraMap, IsScalarTower.algebraMap_apply P Q E']
  rw [MvPolynomial.algebraMap_def, abscissa_algebraMap]
  exact congrArg (algebraMap Q E') (DFunLike.congr_fun h r)
set_option synthInstance.maxHeartbeats 200000 in
private theorem weight_finite_rank {F E : Type} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] (n : ℕ) :
    Module.Finite (RationalWeightField F n) (RationalWeightField E n) ∧
      Module.finrank (RationalWeightField F n) (RationalWeightField E n) =
        Module.finrank F E := by
  have hrX : Module.rank (FractionRing (Polynomial F)) (FractionRing (Polynomial E)) = Module.rank F E :=
    Algebra.IsAlgebraic.rank_fractionRing_polynomial
  let : Module.Finite (FractionRing (Polynomial F)) (FractionRing (Polynomial E)) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [hrX]
    exact Module.rank_lt_aleph0_iff.mpr inferInstance
  have hrW : Module.rank (RationalWeightField F n) (RationalWeightField E n) =
      Module.rank F E := by
    rw [Algebra.IsAlgebraic.rank_fractionRing_mvPolynomial (R := FractionRing (Polynomial F))
      (S := FractionRing (Polynomial E)) (Fin n), Cardinal.lift_id, hrX]
  refine ⟨Module.rank_lt_aleph0_iff.mp ?_, congrArg Cardinal.toNat hrW⟩
  rw [hrW]
  exact Module.rank_lt_aleph0_iff.mpr inferInstance
end RationalExtension
theorem proof : K1_14_2_4_1_3_2.c2 := by
  intro C₀ _ J g n R A h
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let F := CoefficientField A.coordinate
  let E := ConstantSeedField C₀
  let p := coefficientParameter A.coordinate
  let q := parameterEval (constToSeed C₀) A.coordinate
  have hp : Function.Injective p := coefficientParameter_injective A.coordinate h
  have he : (MvPolynomial.map (abscissaMap (algebraMap F E))).comp p = q := by
    change (MvPolynomial.map (abscissaMap (algebraMap F E))).comp
      (coefficientParameter A.coordinate) = q
    rw [coefficientParameter, parameterEval_comp]
    rfl
  let : Module.Finite F E := seed_finite C₀ A.coordinate h
  refine ⟨weightEmbedding p hp q h he, ?_⟩
  have hw := weight_finite_rank (F := F) (E := E) n
  exact ⟨hw.1, hw.2.le⟩
end
end K1_14_2_4_1_3_2_2
end
section
namespace K1_14_2_4_1_3_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_3 MvPolynomial
open scoped Polynomial
private theorem specialize_ordinate {n : ℕ} (P : FamilyEquation n) (t : Fin n → L) :
    MvPolynomial.eval (algebraMap L SeedField ∘ t) (ordinateForm P) =
      ((specialize P t).map (algebraMap (Polynomial L) FX)).eval₂
        (algebraMap FX SeedField) (K1_14_2.generic 1) := by
  let e := MvPolynomial.eval (algebraMap L SeedField ∘ t)
  let m := MvPolynomial.map (algebraMap FX SeedField) (σ := Fin n)
  let v := e.comp m
  let ξ := algebraMap (Polynomial L) FX Polynomial.X
  let α := (algebraMap FX SeedField).comp (algebraMap (Polynomial L) FX)
  have hC : v.comp (MvPolynomial.map (algebraMap L FX)) =
      (algebraMap L SeedField).comp (MvPolynomial.eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [v, e, m, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
        using (IsScalarTower.algebraMap_apply L FX SeedField a).symm
    · intro i
      simp [v, e, m]
  have hX : v.comp (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX))
      (MvPolynomial.C ξ)) = α.comp (Polynomial.mapRingHom (MvPolynomial.eval t)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [show v (MvPolynomial.map (algebraMap L FX) a) =
        algebraMap L SeedField (MvPolynomial.eval t a) from RingHom.congr_fun hC a]
      change algebraMap L SeedField (MvPolynomial.eval t a) =
        algebraMap FX SeedField (algebraMap (Polynomial L) FX (algebraMap L (Polynomial L) (MvPolynomial.eval t a)))
      rw [← IsScalarTower.algebraMap_apply L (Polynomial L) FX, ← IsScalarTower.algebraMap_apply L FX SeedField]
    · simp [v, m, e, ξ, α]
  change e ((equationAtX P).eval₂ m (MvPolynomial.C (K1_14_2.generic 1))) = _
  rw [Polynomial.hom_eval₂]
  rw [show e (MvPolynomial.C (K1_14_2.generic 1)) = K1_14_2.generic 1 by simp [e]]
  change (equationAtX P).eval₂ v (K1_14_2.generic 1) = _
  unfold equationAtX specialize
  rw [Polynomial.eval₂_map]
  change P.eval₂ (v.comp (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX))
    (MvPolynomial.C ξ))) (K1_14_2.generic 1) = _
  rw [hX, Polynomial.eval₂_map, Polynomial.eval₂_map]
private theorem generic_ordinate_injective :
    Function.Injective (Polynomial.eval₂RingHom (algebraMap FX SeedField) (K1_14_2.generic 1)) := by
  let ι := (algebraMap Seeds SeedField).comp (Polynomial.toMvPolynomial (R := FX)
    (1 : Fin 2)).toRingHom
  have he : Polynomial.eval₂RingHom (algebraMap FX SeedField) (K1_14_2.generic 1) = ι := by
    apply Polynomial.ringHom_ext
    · intro a
      change (Polynomial.C a).eval₂ (algebraMap FX SeedField) (K1_14_2.generic 1) =
        algebraMap Seeds SeedField ((Polynomial.toMvPolynomial (1 : Fin 2)) (Polynomial.C a))
      rw [Polynomial.eval₂_C, Polynomial.toMvPolynomial_C]
      exact IsScalarTower.algebraMap_apply FX Seeds SeedField a
    · simp [ι, generic]
  rw [he]
  exact (IsFractionRing.injective Seeds SeedField).comp (Polynomial.toMvPolynomial_injective 1)
theorem ordinate_denominators {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n)
    (q : ParameterRing n) (hq : q ∉ coefficientIdeal A) :
    IsUnit (Ideal.Quotient.mk _
      (MvPolynomial.map (algebraMap L SeedField) q) : OrdinateSection A) := by
  classical
  let I := coefficientIdeal A
  let s := MvPolynomial.map (algebraMap L SeedField) (σ := Fin n)
  let π : MvPolynomial (Fin n) SeedField →+* OrdinateSection A := Ideal.Quotient.mk _
  change IsUnit (π (s q))
  by_contra hn
  obtain ⟨M, hM, hqM⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
  let : M.IsMaximal := hM
  let E := OrdinateSection A ⧸ M
  let ψ : MvPolynomial (Fin n) SeedField →+* E := (Ideal.Quotient.mk M).comp π
  let ρ : ParameterRing n →+* E := ψ.comp s
  let T := RingHom.ker ρ
  let : T.IsPrime := RingHom.ker_isPrime ρ
  have hIT : I ≤ T := by
    intro r hr
    apply RingHom.mem_ker.mpr
    change Ideal.Quotient.mk M (π (s r)) = 0
    rw [show π (s r) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ?_, map_zero]
    apply Ideal.mem_sup_left
    change MvPolynomial.map (algebraMap L SeedField) r ∈
      I.map (MvPolynomial.map (algebraMap L SeedField))
    exact Ideal.mem_map_of_mem _ hr
  have hle : I ⊔ Ideal.span {q} ≤ T :=
    sup_le hIT (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hqM))))
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hd := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hI hq (le_rfl : q.totalDegree ≤ q.totalDegree)).1
  have hdim : (affineHilbertPolynomial I).natDegree ≤ 1 := (chart_dimension A).2
  let : Module.Finite L (ParameterRing n ⧸ (I ⊔ Ideal.span {q})) :=
    natDegree_affineHilbertPolynomial_eq_zero_iff.mp (by omega)
  let B := ParameterRing n ⧸ T
  let : Module.Finite L B := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ L hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
  choose t ht using fun i : Fin n =>
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := B)).2
      (Ideal.Quotient.mk T (MvPolynomial.X i))
  let β := ψ.comp MvPolynomial.C
  have hψ : ψ = β.comp (MvPolynomial.eval (algebraMap L SeedField ∘ t)) := by
    apply MvPolynomial.ringHom_ext
    · simp [β]
    · intro i
      simp only [β, RingHom.comp_apply, MvPolynomial.eval_X, Function.comp_apply]
      have hi : Ideal.Quotient.mk T (MvPolynomial.C (t i)) =
          Ideal.Quotient.mk T (MvPolynomial.X i) := ht i
      have he := congrArg (Ideal.Quotient.lift T ρ (fun _ hx => RingHom.mem_ker.mp hx)) hi
      simpa only [Ideal.Quotient.lift_mk, ρ, s, RingHom.comp_apply,
        MvPolynomial.map_C, MvPolynomial.map_X] using he.symm
  have htI (r : ParameterRing n) (hr : r ∈ I) : MvPolynomial.eval t r = 0 := by
    have hz : ψ (s r) = 0 := RingHom.mem_ker.mp (hIT hr)
    rw [hψ, RingHom.comp_apply, show s r = MvPolynomial.map (algebraMap L SeedField) r from rfl,
      MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at hz
    exact (β.injective.comp (algebraMap L SeedField).injective) (by simpa using hz)
  have hnonzero : specialize A.equation t ≠ 0 := by
    intro hzero
    have htzero : ∀ i, t i = 0 := by
      intro i
      obtain ⟨j, k, h⟩ := coefficient_representation A i
      have hp := congrArg (fun P : (Polynomial ((Polynomial L))) => (P.coeff j).coeff k) hzero
      simp only [specialize, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
        Polynomial.coeff_zero] at hp
      simpa [map_sub, hp] using htI _ h
    obtain ⟨ℓ, hℓ⟩ := coefficient_normalization A
    simpa [htzero] using htI _ hℓ
  have hcut : ψ (ordinateForm A.equation) = 0 := by
    change Ideal.Quotient.mk M (π (ordinateForm A.equation)) = 0
    rw [show π (ordinateForm A.equation) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
      map_zero]
  rw [hψ, RingHom.comp_apply] at hcut
  have hz := β.injective (hcut.trans (map_zero β).symm)
  rw [specialize_ordinate] at hz
  apply hnonzero
  have hi := Polynomial.map_injective (algebraMap (Polynomial L) FX) (IsFractionRing.injective (Polynomial L) FX)
  apply hi
  exact generic_ordinate_injective (by simpa using hz)
end
end K1_14_2_4_1_3_3
end
section
namespace K1_14_2_4_1_3_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_2 K1_14_2_4_1_3
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    0 < g → Module.Finite SeedField (OrdinateSection A) → Nontrivial (OrdinateSection A) →
    (∀ q : ParameterRing n, q ∉ coefficientIdeal A →
      IsUnit (Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap L SeedField) q) : OrdinateSection A)) →
    ∃ e : OrdinateSection A ≃+* SpareField (CoefficientRootField A),
      IsOrdinateMap (coefficientBase A) (coefficientOrdinate A)
        (e.toRingHom.comp (algebraMap SeedField (OrdinateSection A)))
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g : ℕ)
    (R : PrimitiveRoot C₀ J g),
    Module.Finite SeedField (RootYSection J) →
    ∀ b : SeedField →+* SpareField (RootField R),
      IsOrdinateMap (rootBase R) (rootOrdinate R) b →
      ∃ e : RootYSection J ≃+* SpareField (RootField R),
        e.toRingHom.comp (algebraMap SeedField (RootYSection J)) = b
def c3 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g n : ℕ)
    (R : PrimitiveRoot C₀ J g) (A : CoefficientChart R n),
    0 < g → fieldDegree (mapSpare (coefficientRootInclusion A)) = seedDegree A
private theorem section_tower {k U V D E : Type} [Field k] [Field U] [Field V]
    [CommRing D] [CommRing E] [Algebra k D] [Algebra k E]
    (e : D ≃+* U) (e' : E ≃+* V) (f : U →+* V)
    (h : e'.toRingHom.comp (algebraMap k E) =
      f.comp (e.toRingHom.comp (algebraMap k D))) :
    Module.finrank k D * fieldDegree f = Module.finrank k E := by
  let a : k →+* U := e.toRingHom.comp (algebraMap k D)
  let b : k →+* V := f.comp a
  let : Algebra k U := a.toAlgebra
  let : Algebra k V := b.toAlgebra
  let : Algebra U V := f.toAlgebra
  let : IsScalarTower k U V := IsScalarTower.of_algebraMap_eq (R := k) (S := U) (A := V)
    fun _ => rfl
  let eu : D ≃ₐ[k] U := { e with commutes' := fun _ => rfl }
  let ev : E ≃ₐ[k] V := { e' with commutes' := fun x => RingHom.congr_fun h x }
  change Module.finrank k D * Module.finrank U V = Module.finrank k E
  rw [eu.toLinearEquiv.finrank_eq, ev.toLinearEquiv.finrank_eq]
  exact Module.finrank_mul_finrank k U V
theorem of_children (h1 : c1) (h2 : c2) (h3 : c3) :
    K1_14_2_4_1_3.c3 := by
  classical
  intro C₀ _ J g n R A hg hroot hord
  by_cases hne : Nontrivial (OrdinateSection A)
  · obtain ⟨e, ha, hy, hs⟩ := h1 C₀ J g n R A hg hord hne (ordinate_denominators A)
    let U := SpareField (CoefficientRootField A)
    let V := SpareField (RootField R)
    let f : U →+* V := mapSpare (coefficientRootInclusion A)
    let a : SeedField →+* U := e.toRingHom.comp (algebraMap SeedField (OrdinateSection A))
    let b : SeedField →+* V := f.comp a
    have hb : IsOrdinateMap (rootBase R) (rootOrdinate R) b := by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        change f (a (algebraMap FX SeedField x)) = _
        rw [show a (algebraMap FX SeedField x) = _ from ha x]
        exact mapSpare_constant _ _
      · change f (a (K1_14_2.generic 1)) = _
        rw [show a (K1_14_2.generic 1) = _ from hy]
        exact mapSpare_constant _ _
      · change f (a (K1_14_2.generic 0)) = _
        rw [show a (K1_14_2.generic 0) = _ from hs]
        exact mapSpare_variable _
    obtain ⟨e', he'⟩ := h2 C₀ J g R hroot b hb
    have hd : fieldDegree f = seedDegree A := h3 C₀ J g n R A hg
    apply le_of_eq
    rw [← hd, Nat.mul_comm]
    exact section_tower e e' f he'
  · let : Subsingleton (OrdinateSection A) := not_nontrivial_iff_subsingleton.mp hne
    rw [Module.finrank_eq_zero_of_subsingleton, Nat.mul_zero]
    exact Nat.zero_le _
end
end K1_14_2_4_1_3_3
end
section
namespace K1_14_2_4_1_3_3_3
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_2 K1_14_2_4_1_3 K1_14_2_4_1_3_3
open scoped Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g n : ℕ}
variable {R : PrimitiveRoot C₀ J g}
private def seedImage (A : CoefficientChart R n) :
    letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    IntermediateField L (ConstantSeedField C₀) :=
  letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  IntermediateField.adjoin L (Set.range A.coordinate)
private abbrev ImageSeeds (A : CoefficientChart R n) := ↥(seedImage A)
private def imageBase (A : CoefficientChart R n) : L →+* ImageSeeds A :=
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  algebraMap L (ImageSeeds A)
private def chartCoordinate (A : CoefficientChart R n) (i : Fin n) : ImageSeeds A := by
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  exact ⟨A.coordinate i, IntermediateField.subset_adjoin L _ ⟨i, rfl⟩⟩
private def seedMap (A : CoefficientChart R n) :
    SpareField (ImageSeeds A) →+* ConstantSeedX C₀ := by
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  exact mapSpare (seedImage A).val.toRingHom
private def chartEquation (A : CoefficientChart R n) : (Polynomial (SpareField (ImageSeeds A))) :=
  (A.equation.map (Polynomial.mapRingHom
    (MvPolynomial.eval₂Hom (imageBase A) (chartCoordinate A)))).map
      (algebraMap (Polynomial (ImageSeeds A)) (SpareField (ImageSeeds A)))
private theorem chartEquation_map (A : CoefficientChart R n) :
    (chartEquation A).map (seedMap A) =
      Polynomial.C (insertConstant C₀ (A.scale : ConstantSeedField C₀)) * rootEquation R := by
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let u : ParameterRing n →+* ImageSeeds A :=
    MvPolynomial.eval₂Hom (imageBase A) (chartCoordinate A)
  let v : ParameterRing n →+* ConstantSeedField C₀ :=
    MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
  have huv : (seedImage A).val.toRingHom.comp u = v := by
    dsimp only [u, v]
    rw [MvPolynomial.comp_eval₂Hom]
    rfl
  have hm : (seedMap A).comp ((algebraMap (Polynomial (ImageSeeds A)) (SpareField (ImageSeeds A))).comp
      (Polynomial.mapRingHom u)) = (insertX C₀).comp (Polynomial.mapRingHom v) := by
    apply RingHom.ext
    intro p
    change mapSpare (seedImage A).val.toRingHom (algebraMap _ _ (p.map u)) =
      insertX C₀ (p.map v)
    rw [mapSpare_polynomial, Polynomial.map_map, huv]
    rfl
  calc
    (chartEquation A).map (seedMap A) =
        (A.equation.map (Polynomial.mapRingHom v)).map (insertX C₀) := by
      change ((A.equation.map (Polynomial.mapRingHom u)).map
        (algebraMap _ _)).map (seedMap A) = _
      simp only [Polynomial.map_map, hm]
    _ = _ := by
      rw [show A.equation.map (Polynomial.mapRingHom v) = _ from A.generic_eq,
        Polynomial.map_mul, Polynomial.map_C]
      rfl
private theorem chartEquation_irreducible (A : CoefficientChart R n) :
    Irreducible (chartEquation A) := by
  let f := Polynomial.mapRingHom (seedMap A)
  let : IsLocalHom f :=
    ⟨fun p hp => Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
      simpa only [f, Polynomial.coe_mapRingHom, Polynomial.degree_map] using
        (Polynomial.isUnit_iff_degree_eq_zero.mp hp)⟩
  apply Irreducible.of_map (f := f)
  change Irreducible ((chartEquation A).map (seedMap A))
  rw [chartEquation_map, irreducible_isUnit_mul]
  · exact R.irreducible
  · exact (A.scale.isUnit.map (insertConstant C₀)).map Polynomial.C
private theorem rootEquation_degree (R : PrimitiveRoot C₀ J g) :
    (rootEquation R).natDegree = g :=
  (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _).trans R.degree
private theorem chartEquation_degree (A : CoefficientChart R n) :
    (chartEquation A).natDegree = g := by
  rw [← Polynomial.natDegree_map (p := chartEquation A) (seedMap A), chartEquation_map,
    Polynomial.natDegree_C_mul ((A.scale.isUnit.map (insertConstant C₀)).ne_zero),
    rootEquation_degree]
private def rootConstants (A : CoefficientChart R n) :
    SpareField (ImageSeeds A) →+* RootField R :=
  (AdjoinRoot.of (rootEquation R)).comp (seedMap A)
private theorem rootConstants_base (A : CoefficientChart R n) :
    (rootConstants A).comp (mapSpare (imageBase A)) = rootBase R := by
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  change (AdjoinRoot.of (rootEquation R)).comp
    ((mapSpare (seedImage A).val.toRingHom).comp (mapSpare (imageBase A))) = _
  rw [mapSpare_comp]
  rfl
private theorem polynomial_image_mem {E F : Type} [Field E] [Field F]
    (S : Subfield F) (f : (Polynomial E) →+* F) (hc : ∀ a, f (Polynomial.C a) ∈ S)
    (hx : f Polynomial.X ∈ S) (p : (Polynomial E)) : f p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (map_add f p q).symm ▸ S.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact S.mul_mem (hc a) (S.pow_mem hx n)
private theorem rootConstants_mem (A : CoefficientChart R n) (x : SpareField (ImageSeeds A)) :
    rootConstants A x ∈ coefficientRoot A := by
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let : Algebra FX (RootField R) := (rootBase R).toAlgebra
  let B := coefficientRoot A
  have hcoef : (seedImage A).toSubfield ≤ B.toSubfield.comap (seedInRoot R) := by
    change (IntermediateField.adjoin L (Set.range A.coordinate)).toSubfield ≤ _
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · change AdjoinRoot.of (rootEquation R) (spareConstant (ConstantSeedField C₀) (constToSeed C₀ a)) ∈ B
      have ha := B.algebraMap_mem (spareConstant L a)
      change rootBase R (spareConstant L a) ∈ B at ha
      change AdjoinRoot.of (rootEquation R) (mapSpare (constToSeed C₀) (spareConstant L a)) ∈ B at ha
      simpa only [mapSpare_constant] using ha
    · exact IntermediateField.subset_adjoin FX _
        (Set.mem_union_left _ ⟨i, rfl⟩)
  let j : (Polynomial (ImageSeeds A)) →+* RootField R :=
    (rootConstants A).comp (algebraMap _ _)
  have hp : ∀ p, j p ∈ B := by
    apply polynomial_image_mem B.toSubfield j
    · intro a
      change rootConstants A (spareConstant (ImageSeeds A) a) ∈ B
      change AdjoinRoot.of (rootEquation R)
        (mapSpare (seedImage A).val.toRingHom (spareConstant (ImageSeeds A) a)) ∈ B
      rw [mapSpare_constant]
      exact hcoef a.property
    · change rootConstants A (spareVariable (ImageSeeds A)) ∈ B
      have hx := B.algebraMap_mem (spareVariable L)
      change rootBase R (spareVariable L) ∈ B at hx
      have h := RingHom.congr_fun (rootConstants_base A) (spareVariable L)
      simp only [RingHom.comp_apply, mapSpare_variable] at h
      exact (congrArg (fun z : RootField R => z ∈ B) h).mpr hx
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial (ImageSeeds A)) x
  rw [map_div₀]
  exact B.div_mem (hp p) (hp q)
private theorem coefficient_root_degree (A : CoefficientChart R n) :
    ∃ j : SpareField (ImageSeeds A) →+* CoefficientRootField A,
      (coefficientRootInclusion A).comp j = rootConstants A ∧ fieldDegree j = g := by
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let : Algebra FX (RootField R) := (rootBase R).toAlgebra
  let B := coefficientRoot A
  let q := chartEquation A
  let : Fact (Irreducible q) := ⟨chartEquation_irreducible A⟩
  have hdvd : rootEquation R ∣ q.map (seedMap A) := by
    rw [show q.map (seedMap A) = _ from chartEquation_map A]
    exact dvd_mul_left _ _
  let f := AdjoinRoot.map (seedMap A) q (rootEquation R) hdvd
  have hconst (x : SpareField (ImageSeeds A)) : f (AdjoinRoot.of q x) = rootConstants A x :=
    AdjoinRoot.map_of _ _ _ _ _
  have hy : f (AdjoinRoot.root q) = rootOrdinate R := AdjoinRoot.map_root _ _ _ _
  have hf : ∀ w, f w ∈ B := by
    intro w
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
    exact polynomial_image_mem B.toSubfield (f.comp (AdjoinRoot.mk q))
      (fun a => by
        rw [RingHom.comp_apply, AdjoinRoot.mk_C, hconst, IntermediateField.mem_toSubfield]
        exact rootConstants_mem A a)
      (by
        rw [RingHom.comp_apply, AdjoinRoot.mk_X, hy, IntermediateField.mem_toSubfield]
        exact (coefficientOrdinate A).property) p
  have hrange : B.toSubfield ≤ f.fieldRange := by
    change (IntermediateField.adjoin FX
      (Set.range (fun i => seedInRoot R (A.coordinate i)) ∪ {rootOrdinate R})).toSubfield ≤ _
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨x, rfl⟩ | (⟨i, rfl⟩ | hx))
    · change rootBase R x ∈ f.fieldRange
      rw [← rootConstants_base A, RingHom.comp_apply, ← hconst]
      exact f.mem_fieldRange_self _
    · let x := spareConstant (ImageSeeds A) (chartCoordinate A i)
      refine ⟨AdjoinRoot.of q x, ?_⟩
      rw [hconst]
      change AdjoinRoot.of (rootEquation R) (mapSpare (seedImage A).val.toRingHom x) = _
      rw [show x = spareConstant (ImageSeeds A) (chartCoordinate A i) from rfl, mapSpare_constant]
      rfl
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨AdjoinRoot.root q, hy⟩
  let j := (rootConstants A).codRestrict B (rootConstants_mem A)
  refine ⟨j, rfl, ?_⟩
  let : Algebra (SpareField (ImageSeeds A)) (CoefficientRootField A) := j.toAlgebra
  let fB := f.codRestrict B hf
  let fA : AdjoinRoot q →ₐ[SpareField (ImageSeeds A)] CoefficientRootField A :=
    { fB with
      commutes' := fun x => Subtype.ext (hconst x) }
  let e := AlgEquiv.ofBijective fA ⟨fB.injective, fun z => by
    obtain ⟨w, hw⟩ := hrange z.property
    exact ⟨w, Subtype.ext hw⟩⟩
  change Module.finrank (SpareField (ImageSeeds A)) (CoefficientRootField A) = g
  rw [← e.toLinearEquiv.finrank_eq]
  exact finrank_quotient_span_eq_natDegree.trans (chartEquation_degree A)
theorem proof : K1_14_2_4_1_3_3.c3 := by
  intro C₀ _ J g n R A hg
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  have hseed : fieldDegree (seedMap A) = seedDegree A :=
    (degree_mapSpare (seedImage A).val.toRingHom).trans degree_algebraMap
  have hroot : fieldDegree (AdjoinRoot.of (rootEquation R)) = g := by
    rw [← AdjoinRoot.algebraMap_eq, degree_algebraMap]
    exact finrank_quotient_span_eq_natDegree.trans (rootEquation_degree R)
  obtain ⟨j, hj, hd⟩ := coefficient_root_degree A
  have hbig := degree_comp (seedMap A) (AdjoinRoot.of (rootEquation R))
  have hsmall := degree_comp j (coefficientRootInclusion A)
  rw [hroot, hseed] at hbig
  rw [hd, hj] at hsmall
  rw [degree_mapSpare]
  apply Nat.mul_left_cancel hg
  exact hsmall.trans (hbig.symm.trans (Nat.mul_comm _ _))
end
end K1_14_2_4_1_3_3_3
end
section
namespace K1_14_2_4_1_3_3_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_2 K1_14_2_4_1_3
open K1_14_2_4_1_3_3
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g n : ℕ}
  {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n)
def parameterEval : ParameterRing n →+* ConstantSeedField C₀ :=
  MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
instance : (coefficientIdeal A).IsPrime := RingHom.ker_isPrime (parameterEval A)
abbrev CoeffRing := ParameterRing n ⧸ coefficientIdeal A
abbrev CoeffFrac := FractionRing (CoeffRing A)
def toCoeffFrac : ParameterRing n →+* CoeffFrac A :=
  (algebraMap (CoeffRing A) (CoeffFrac A)).comp (Ideal.Quotient.mk _)
private def quotientToSeed : CoeffRing A →+* ConstantSeedField C₀ :=
  RingHom.kerLift (parameterEval A)
def coeffToSeed : CoeffFrac A →+* ConstantSeedField C₀ :=
  IsFractionRing.lift (g := quotientToSeed A) (RingHom.kerLift_injective (parameterEval A))
@[simp] theorem coeffToSeed_toCoeffFrac (q : ParameterRing n) :
    coeffToSeed A (toCoeffFrac A q) = parameterEval A q :=
  IsFractionRing.lift_algebraMap (g := quotientToSeed A)
    (RingHom.kerLift_injective (parameterEval A)) _
def abscissa : FX := algebraMap (Polynomial L) FX Polynomial.X
theorem extend_abscissa : extendX C₀ abscissa = insertX C₀ Polynomial.X := by
  unfold extendX abscissa IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertX]
theorem extend_constant (a : L) :
    extendX C₀ (algebraMap L FX a) = insertConstant C₀ (constToSeed C₀ a) := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold extendX IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertConstant, insertX]
def coefficientCoordinate (i : Fin n) : CoefficientRootField A := by
  letI : Algebra FX (RootField R) := (rootBase R).toAlgebra
  exact ⟨seedInRoot R (A.coordinate i), IntermediateField.subset_adjoin FX _
    (Set.mem_union_left _ (Set.mem_range_self i))⟩
def parameterRoot : ParameterRing n →+* CoefficientRootField A :=
  MvPolynomial.eval₂Hom ((coefficientBase A).comp (algebraMap L FX)) (coefficientCoordinate A)
theorem parameterRoot_inclusion :
    (coefficientRootInclusion A).comp (parameterRoot A) =
      (seedInRoot R).comp (parameterEval A) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [parameterRoot, parameterEval, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    change AdjoinRoot.of _ (extendX C₀ (algebraMap L FX a)) =
      AdjoinRoot.of _ (insertConstant C₀ (constToSeed C₀ a))
    rw [extend_constant]
  · intro i
    simp only [parameterRoot, parameterEval, MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    rfl
theorem parameterRoot_ker : RingHom.ker (parameterRoot A) = coefficientIdeal A := by
  ext q
  rw [RingHom.mem_ker]
  change parameterRoot A q = 0 ↔ parameterEval A q = 0
  rw [← (coefficientRootInclusion A).injective.eq_iff, map_zero,
    ← RingHom.comp_apply, parameterRoot_inclusion, RingHom.comp_apply,
    ← (seedInRoot R).injective.eq_iff, map_zero]
private def quotientToRoot : CoeffRing A →+* CoefficientRootField A :=
  Ideal.Quotient.lift _ (parameterRoot A)
    (fun _ h => RingHom.mem_ker.mp ((parameterRoot_ker A).symm ▸ h))
private theorem quotientToRoot_injective : Function.Injective (quotientToRoot A) := by
      intro a b h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      apply Ideal.Quotient.eq.mpr
      rw [← parameterRoot_ker A, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact h
def coeffToRoot : CoeffFrac A →+* CoefficientRootField A :=
  IsFractionRing.lift (quotientToRoot_injective A)
@[simp] theorem coeffToRoot_toCoeffFrac (q : ParameterRing n) :
    coeffToRoot A (toCoeffFrac A q) = parameterRoot A q :=
  IsFractionRing.lift_algebraMap (g := quotientToRoot A) (quotientToRoot_injective A) _
theorem coeffToRoot_inclusion :
    (coefficientRootInclusion A).comp (coeffToRoot A) = (seedInRoot R).comp (coeffToSeed A) := by
  apply IsFractionRing.ringHom_ext (A := CoeffRing A)
  intro a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  change coefficientRootInclusion A (coeffToRoot A (toCoeffFrac A q)) =
    seedInRoot R (coeffToSeed A (toCoeffFrac A q))
  rw [coeffToRoot_toCoeffFrac, coeffToSeed_toCoeffFrac]
  exact RingHom.congr_fun (parameterRoot_inclusion A) q
abbrev EquationRing := (Polynomial ((Polynomial (CoeffFrac A))))
def primitiveEquation : EquationRing A :=
  A.equation.map (Polynomial.mapRingHom (toCoeffFrac A))
def rawRoot : EquationRing A →+* CoefficientRootField A :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (coeffToRoot A) (coefficientBase A abscissa))
    (coefficientOrdinate A)
private theorem equation_map :
    (primitiveEquation A).map (Polynomial.mapRingHom (coeffToSeed A)) =
      Polynomial.C (Polynomial.C (A.scale : ConstantSeedField C₀)) * R.equation := by
  rw [primitiveEquation, Polynomial.map_map, Polynomial.mapRingHom_comp, ← A.generic_eq]
  congr 2
  exact RingHom.ext (coeffToSeed_toCoeffFrac A)
theorem equation_primitive : (primitiveEquation A).IsPrimitive := by
  let i := Polynomial.mapRingHom (coeffToSeed A)
  have hprim : ((primitiveEquation A).map i).IsPrimitive := by
    rw [show i = Polynomial.mapRingHom (coeffToSeed A) from rfl, equation_map]
    exact Polynomial.isPrimitive_of_dvd R.primitive
      (associated_unit_mul_left _ _ (A.scale.isUnit.map (Polynomial.C.comp Polynomial.C))).dvd
  refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun d hd => ?_
  have hm : IsUnit (i d) :=
    Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim _ (by simpa using map_dvd (Polynomial.mapRingHom i) hd)
  rw [Polynomial.isUnit_iff_degree_eq_zero] at hm ⊢
  simpa only [i, Polynomial.coe_mapRingHom, Polynomial.degree_map_eq_of_injective
    (coeffToSeed A).injective] using hm
private def coeffXToSeedX : FractionRing (Polynomial (CoeffFrac A)) →+* ConstantSeedX C₀ :=
  IsFractionRing.map (j := Polynomial.mapRingHom (coeffToSeed A))
    (Polynomial.map_injective _ (coeffToSeed A).injective)
private theorem coeffXToSeedX_apply (a : (Polynomial (CoeffFrac A))) :
    coeffXToSeedX A (algebraMap _ (FractionRing (Polynomial (CoeffFrac A))) a) =
      insertX C₀ (a.map (coeffToSeed A)) := by
  unfold coeffXToSeedX IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl
private abbrev genericEquation :=
  (primitiveEquation A).map (algebraMap (Polynomial (CoeffFrac A)) (FractionRing (Polynomial (CoeffFrac A))))
private theorem genericEquation_map :
    (genericEquation A).map (coeffXToSeedX A) =
      Polynomial.C (insertConstant C₀ (A.scale : ConstantSeedField C₀)) * rootEquation R := by
  rw [Polynomial.map_map, show (coeffXToSeedX A).comp
    (algebraMap (Polynomial (CoeffFrac A)) (FractionRing (Polynomial (CoeffFrac A)))) =
      (insertX C₀).comp (Polynomial.mapRingHom (coeffToSeed A)) from
    RingHom.ext (coeffXToSeedX_apply A), ← Polynomial.map_map,
    equation_map, Polynomial.map_mul, Polynomial.map_C]
  rfl
private theorem rawRoot_inclusion :
    (coefficientRootInclusion A).comp (rawRoot A) =
      (AdjoinRoot.mk (rootEquation R)).comp
        (Polynomial.mapRingHom ((insertX C₀).comp (Polynomial.mapRingHom (coeffToSeed A)))) := by
  apply Polynomial.ringHom_ext
  · have h : (coefficientRootInclusion A).comp
        (Polynomial.eval₂RingHom (coeffToRoot A) (coefficientBase A abscissa)) =
      (AdjoinRoot.of (rootEquation R)).comp
        ((insertX C₀).comp (Polynomial.mapRingHom (coeffToSeed A))) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C]
        exact RingHom.congr_fun (coeffToRoot_inclusion A) a
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          Polynomial.coe_mapRingHom, Polynomial.map_X]
        exact congrArg (AdjoinRoot.of (rootEquation R)) (extend_abscissa (C₀ := C₀))
    intro a
    simpa only [rawRoot, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_mapRingHom, Polynomial.map_C, AdjoinRoot.of] using RingHom.congr_fun h a
  · simp only [rawRoot, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.coe_mapRingHom, Polynomial.map_X, AdjoinRoot.mk_X]
    rfl
theorem rawRoot_eq_zero (q : EquationRing A) :
    rawRoot A q = 0 ↔ primitiveEquation A ∣ q := by
  let k := algebraMap (Polynomial (CoeffFrac A)) (FractionRing (Polynomial (CoeffFrac A)))
  rw [← (coefficientRootInclusion A).injective.eq_iff, map_zero, ← RingHom.comp_apply,
    rawRoot_inclusion, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    ← show (q.map k).map (coeffXToSeedX A) =
      q.map ((insertX C₀).comp (Polynomial.mapRingHom (coeffToSeed A))) by
        rw [Polynomial.map_map]
        congr 1
        exact RingHom.ext (coeffXToSeedX_apply A)]
  rw [AdjoinRoot.mk_eq_zero]
  have ha : Associated ((genericEquation A).map (coeffXToSeedX A)) (rootEquation R) := by
    rw [genericEquation_map]
    exact associated_unit_mul_left _ _ (A.scale.isUnit.map (Polynomial.C.comp (insertConstant C₀)))
  rw [← ha.dvd_iff_dvd_left, Polynomial.map_dvd_map']
  exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map
    (FractionRing (Polynomial (CoeffFrac A))) (equation_primitive A)).symm
end
end K1_14_2_4_1_3_3_1
end
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace K1_13_6_3_5_2
noncomputable section
open K1_13 K1_13_6 MvPolynomial
open scoped TensorProduct
variable {k E σ ι : Type*} [Field k] [Field E] [Algebra k E]
private abbrev scalarMap : MvPolynomial σ k →+* MvPolynomial σ E :=
  MvPolynomial.map (algebraMap k E)
private def quotientTensor (I : Ideal (MvPolynomial σ k)) :
    E ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[E] MvPolynomial σ E ⧸ I.map scalarMap := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) k E
  let ι' : MvPolynomial σ k →ₐ[k] E ⊗[k] MvPolynomial σ k :=
    Algebra.TensorProduct.includeRight
  have hcomp : e.toRingHom.comp ι'.toRingHom = scalarMap := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[k] p) = _
    simp [e, scalarMap]
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := k) E _ E I).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  exact ((Ideal.map_map (I := I) ι'.toRingHom e.toRingHom).trans
    (congrArg (fun f => I.map f) hcomp)).symm
private theorem quotientTensor_tmul (I : Ideal (MvPolynomial σ k))
    (a : E) (p : MvPolynomial σ k) :
    quotientTensor I (a ⊗ₜ[k] Ideal.Quotient.mk I p) =
      Ideal.Quotient.mk (I.map scalarMap) (MvPolynomial.algebraTensorAlgEquiv k E (a ⊗ₜ[k] p)) := by
  simp only [quotientTensor, AlgEquiv.trans_apply, Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  rfl
private def piece [DecidableEq ι] (b : Module.Basis ι k E) (p : MvPolynomial σ E) (i : ι) :
    MvPolynomial σ k :=
  TensorProduct.equivFinsuppOfBasisLeft b ((MvPolynomial.algebraTensorAlgEquiv k E).symm p) i
private theorem mem_map_iff [DecidableEq ι] (b : Module.Basis ι k E)
    (I : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ E) :
    p ∈ I.map scalarMap ↔ ∀ i, piece b p i ∈ I := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) k E
  let eI : E ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[E] _ := quotientTensor I
  let s := TensorProduct.equivFinsuppOfBasisLeft (N := MvPolynomial σ k ⧸ I) b
  obtain ⟨t, rfl⟩ := e.surjective p
  have hc (i : ι) :
      s (eI.symm (Ideal.Quotient.mk (I.map scalarMap) (e t))) i =
        Ideal.Quotient.mk I (TensorProduct.equivFinsuppOfBasisLeft b t i) := by
    induction t using TensorProduct.inductionOn with
    | tmul a q =>
      rw [← quotientTensor_tmul I a q]
      simp only [eI, AlgEquiv.symm_apply_apply, s,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact (map_smul (Ideal.Quotient.mkₐ k I) _ _).symm
    | add t u ht hu =>
      simp only [map_add, Finsupp.add_apply, ht, hu]
  simp only [piece, show MvPolynomial.algebraTensorAlgEquiv k E = e from rfl,
    AlgEquiv.symm_apply_apply, ← Ideal.Quotient.eq_zero_iff_mem, ← hc]
  constructor
  · intro h i
    simp [h]
  · intro h
    have hz : s (eI.symm (Ideal.Quotient.mk (I.map scalarMap) (e t))) = 0 :=
      Finsupp.ext h
    exact eI.symm.injective (s.injective (hz.trans (by simp)))
private theorem eval_piece [DecidableEq ι] (b : Module.Basis ι k E) (p : MvPolynomial σ E)
    (i : ι) (x : σ → k) :
    eval x (piece b p i) = b.coord i (eval ((algebraMap k E) ∘ x) p) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) k E
  obtain ⟨t, rfl⟩ := e.surjective p
  simp only [piece, show MvPolynomial.algebraTensorAlgEquiv k E = e from rfl,
    AlgEquiv.symm_apply_apply]
  induction t using TensorProduct.inductionOn with
  | tmul a q =>
    simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, e,
      algebraTensorAlgEquiv_tmul, ← aeval_eq_eval, map_smul]
    have he : eval ((algebraMap k E) ∘ x) (scalarMap q) = algebraMap k E (eval x q) := by
      simpa only [scalarMap, eval_map, RingHom.comp_id, eval₂_id] using
        (eval₂_comp_left (algebraMap k E) (RingHom.id k) x q).symm
    rw [show MvPolynomial.map (algebraMap k E) q = scalarMap q from rfl]
    simp only [aeval_eq_eval, he]
    have hs : a • algebraMap k E (eval x q) = eval x q • a := by
      rw [smul_eq_mul, Algebra.smul_def, mul_comm]
    simp only [hs, map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  | add t u ht hu =>
    simp only [map_add, Finsupp.add_apply, ht, hu]
private theorem mem_map_iff_vanishes [Finite σ] [IsAlgClosed k]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (p : MvPolynomial σ E) :
    p ∈ I.map scalarMap ↔
      ∀ x ∈ zeroLocus k I, eval ((algebraMap k E) ∘ x) p = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k E
  rw [mem_map_iff b]
  constructor
  · intro h x hx
    apply b.forall_coord_eq_zero_iff.mp
    intro i
    rw [← eval_piece]
    exact hx _ (h i)
  · intro h i
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) I]
    intro x hx
    change eval x (piece b p i) = 0
    rw [eval_piece, h x hx, map_zero]
theorem isPrime_map [Finite σ] [IsAlgClosed k]
    (I : Ideal (MvPolynomial σ k)) (hI : I.IsPrime) :
    (I.map (MvPolynomial.map (algebraMap k E))).IsPrime := by
  classical
  let b := Module.Basis.ofVectorSpace k E
  apply Ideal.isPrime_iff.mpr
  constructor
  · intro htop
    have hz := (mem_map_iff_vanishes I (1 : MvPolynomial σ E)).mp (by simp [htop])
    apply hI.ne_top
    apply I.eq_top_of_isUnit_mem _ isUnit_one
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) I]
    intro x hx
    exact (one_ne_zero ((eval _).map_one.symm.trans (hz x hx))).elim
  · intro p q hpq
    by_cases hp : p ∈ I.map (scalarMap (E := E))
    · exact Or.inl hp
    right
    apply (mem_map_iff b I q).mpr
    obtain ⟨i, hi⟩ := not_forall.mp fun h => hp ((mem_map_iff b I p).mpr h)
    intro j
    apply (hI.mem_or_mem ?_).resolve_left hi
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) I]
    intro x hx
    have hz := (mem_map_iff_vanishes I (p * q)).mp hpq x hx
    rw [map_mul] at hz
    change eval x (piece b p i * piece b q j) = 0
    rw [map_mul, eval_piece, eval_piece]
    rcases mul_eq_zero.mp hz with hz | hz <;> simp [hz]
end
end K1_13_6_3_5_2
end
section
namespace K1_14_2_4_1_3_3_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_2 K1_14_2_4_1_3
open K1_14_2_4_1_3_3
open scoped Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g n : ℕ}
  {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n)
private abbrev S := OrdinateSection A
private abbrev E := CoefficientRootField A
private abbrev T := SpareField (E A)
private abbrev Raw := (Polynomial (EquationRing A))
local instance : CommSemiring (Raw A) :=
  @AddMonoidAlgebra.commSemiring (EquationRing A) ℕ
    (@AddMonoidAlgebra.commSemiring (Polynomial (CoeffFrac A)) ℕ
      (@AddMonoidAlgebra.commSemiring (CoeffFrac A) ℕ
        (inferInstance : Field (CoeffFrac A)).toCommRing.toCommSemiring _) _) _
private abbrev quotientMap : MvPolynomial (Fin n) SeedField →+* S A := Ideal.Quotient.mk _
private abbrev scalarMap : SeedField →+* S A := algebraMap SeedField (S A)
private abbrev sectionParameter : ParameterRing n →+* S A :=
  (quotientMap A).comp (MvPolynomial.map (algebraMap L SeedField))
private abbrev Denominators : Prop :=
  ∀ q : ParameterRing n, q ∉ coefficientIdeal A → IsUnit (sectionParameter A q)
private def parameterQuotient : CoeffRing A →+* S A :=
  Ideal.Quotient.lift _ (sectionParameter A) fun _ h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h))
private def coeffToSection (h : Denominators A) : CoeffFrac A →+* S A :=
  IsLocalization.lift (M := nonZeroDivisors (CoeffRing A)) (g := parameterQuotient A) fun d => by
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (d : CoeffRing A)
    rw [← hq]
    apply h
    exact fun hq' => (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
      (hq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hq')
private theorem coeffToSection_apply (h : Denominators A) (q : ParameterRing n) :
    coeffToSection A h (toCoeffFrac A q) = sectionParameter A q :=
  IsLocalization.lift_eq (M := nonZeroDivisors (CoeffRing A)) _ _
private def sectionX := scalarMap A (algebraMap FX SeedField abscissa)
private def rawSection (h : Denominators A) : Raw A →+* S A :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (coeffToSection A h) (sectionX A))
      (scalarMap A (K1_14_2.generic 1))) (scalarMap A (K1_14_2.generic 0))
private def rawSpare : Raw A →+* T A :=
  (algebraMap (Polynomial (E A)) (T A)).comp (Polynomial.mapRingHom (rawRoot A))
private abbrev RawSeed := MvPolynomial (Fin 2) (Polynomial L)
attribute [local instance] MvPolynomial.algebraMvPolynomial
local instance : Algebra RawSeed SeedField :=
  ((algebraMap Seeds SeedField).comp (algebraMap RawSeed Seeds)).toAlgebra
local instance : SMul RawSeed SeedField := (inferInstance : Algebra RawSeed SeedField).toSMul
local instance : SMul Seeds SeedField := (inferInstance : Algebra Seeds SeedField).toSMul
local instance : IsScalarTower RawSeed Seeds SeedField :=
  IsScalarTower.of_algebraMap_eq (R := RawSeed) (S := Seeds) (A := SeedField) fun _ => rfl
private instance rawSeedFraction : IsFractionRing RawSeed SeedField := by
  let M := (nonZeroDivisors (Polynomial L)).map (MvPolynomial.C (σ := Fin 2))
  let N := nonZeroDivisors Seeds
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    M N SeedField (fun _ h => h.mem_nonZeroDivisors)
  have he : N.comap (algebraMap RawSeed Seeds) = nonZeroDivisors RawSeed := by
    ext s
    change (algebraMap RawSeed Seeds s) ∈ nonZeroDivisors Seeds ↔ s ∈ nonZeroDivisors RawSeed
    simp only [MvPolynomial.algebraMap_def, mem_nonZeroDivisors_iff_ne_zero, not_iff_not]
    exact (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) FX)).eq_iff' (map_zero _)
  rw [he] at h
  exact h
@[simp] private theorem rawSeed_C (p : (Polynomial L)) :
    algebraMap RawSeed SeedField (MvPolynomial.C p) =
      algebraMap FX SeedField (algebraMap (Polynomial L) FX p) := by
  rw [IsScalarTower.algebraMap_apply RawSeed Seeds SeedField, MvPolynomial.algebraMap_def,
    MvPolynomial.map_C]
  rfl
@[simp] private theorem rawSeed_X (i : Fin 2) :
    algebraMap RawSeed SeedField (MvPolynomial.X i) = K1_14_2.generic i := by
  rw [IsScalarTower.algebraMap_apply RawSeed Seeds SeedField, MvPolynomial.algebraMap_def,
    MvPolynomial.map_X]
  rfl
private def rawConstant : CoeffFrac A →+* Raw A :=
  Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
private def rawSeedCoeff : (Polynomial L) →+* Raw A :=
  Polynomial.eval₂RingHom (R := L) (S := Raw A)
    ((rawConstant A).comp ((toCoeffFrac A).comp MvPolynomial.C))
    (Polynomial.C (Polynomial.C (Polynomial.X : (Polynomial (CoeffFrac A)))))
private def seedIntoRaw : RawSeed →+* Raw A :=
  MvPolynomial.eval₂Hom (σ := Fin 2) (R := (Polynomial L)) (S₁ := Raw A) (rawSeedCoeff A)
    ![Polynomial.X, Polynomial.C Polynomial.X]
private theorem sectionSeed (h : Denominators A) :
    (rawSection A h).comp (seedIntoRaw A) =
      (scalarMap A).comp (algebraMap RawSeed SeedField) := by
  apply MvPolynomial.ringHom_ext
  · have hc : (rawSection A h).comp (rawSeedCoeff A) =
        (scalarMap A).comp ((algebraMap FX SeedField).comp (algebraMap (Polynomial L) FX)) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [rawSection, rawSeedCoeff, rawConstant, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, coeffToSection_apply, MvPolynomial.map_C]
        change scalarMap A (algebraMap L SeedField c) =
          scalarMap A (algebraMap FX SeedField (algebraMap (Polynomial L) FX (algebraMap L (Polynomial L) c)))
        rw [← IsScalarTower.algebraMap_apply L (Polynomial L) FX, ← IsScalarTower.algebraMap_apply L FX SeedField]
      · simp [rawSection, rawSeedCoeff, sectionX, abscissa]
    intro p
    simpa only [RingHom.comp_apply, seedIntoRaw, MvPolynomial.eval₂Hom_C, rawSeed_C]
      using RingHom.congr_fun hc p
  · intro i
    fin_cases i <;> simp [seedIntoRaw, rawSection]
private theorem ordinate_eval {B : Type*} [CommRing B] (v : MvPolynomial (Fin n) SeedField →+* B)
    (p : FamilyEquation n) :
    v (ordinateForm p) =
      p.eval₂ (Polynomial.eval₂RingHom (v.comp (MvPolynomial.map (algebraMap L SeedField)))
        (v (MvPolynomial.C (algebraMap FX SeedField abscissa))))
        (v (MvPolynomial.C (K1_14_2.generic 1))) := by
  rw [ordinateForm, Polynomial.hom_eval₂, equationAtX, Polynomial.eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    change v (MvPolynomial.map (algebraMap FX SeedField)
      (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C abscissa)
        (Polynomial.C q))) = _
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq L FX SeedField]
  · change v (MvPolynomial.map (algebraMap FX SeedField)
      (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C abscissa)
        Polynomial.X)) = _
    simp
private theorem primitive_eval {B : Type*} [CommRing B]
    (v : CoeffFrac A →+* B) (x y : B) :
    (primitiveEquation A).eval₂ (Polynomial.eval₂RingHom v x) y =
      A.equation.eval₂ (Polynomial.eval₂RingHom (v.comp (toCoeffFrac A)) x) y := by
  rw [primitiveEquation, Polynomial.eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext <;> simp
private theorem rawSection_eq_zero (h : Denominators A) (q : Raw A)
    (hq : rawSpare A q = 0) : rawSection A h q = 0 := by
  let v := Polynomial.eval₂RingHom (coeffToSection A h) (sectionX A)
  let y := scalarMap A (K1_14_2.generic 1)
  have hp : (primitiveEquation A).eval₂ v y = 0 := by
    rw [primitive_eval]
    have hc : (coeffToSection A h).comp (toCoeffFrac A) = sectionParameter A :=
      RingHom.ext (coeffToSection_apply A h)
    rw [hc]
    exact (ordinate_eval (quotientMap A) A.equation).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hm : q.map (rawRoot A) = 0 :=
    IsFractionRing.injective (Polynomial (E A)) (T A) (hq.trans (map_zero _).symm)
  have hz : q.map (Polynomial.eval₂RingHom v y) = 0 := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    have hi := congrArg (fun p : (Polynomial (E A)) => p.coeff i) hm
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
    obtain ⟨r, hr⟩ := (rawRoot_eq_zero A _).mp hi
    simp only [hr, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, hp, zero_mul]
  change q.eval₂ (Polynomial.eval₂RingHom v y) _ = 0
  rw [Polynomial.eval₂_eq_eval_map, hz, Polynomial.eval_zero]
private def seedToTarget (h : Denominators A) (hne : Nontrivial (S A)) : SeedField →+* T A :=
  IsFractionRing.lift (g := (rawSpare A).comp (seedIntoRaw A)) (by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    rw [RingHom.ker_eq_bot_iff_eq_zero]
    intro p hp
    have hz := rawSection_eq_zero A h (seedIntoRaw A p) hp
    rw [← RingHom.comp_apply, sectionSeed] at hz
    exact ((scalarMap A).injective.comp (IsFractionRing.injective RawSeed SeedField))
      (hz.trans (map_zero ((scalarMap A).comp (algebraMap RawSeed SeedField))).symm))
private theorem seedToTarget_apply (h : Denominators A) (hne : Nontrivial (S A)) (p : RawSeed) :
    seedToTarget A h hne (algebraMap RawSeed SeedField p) = rawSpare A (seedIntoRaw A p) :=
  IsFractionRing.lift_algebraMap (g := (rawSpare A).comp (seedIntoRaw A)) _ _
private theorem seedToTarget_ordinate (h : Denominators A) (hne : Nontrivial (S A)) :
    IsOrdinateMap (coefficientBase A) (coefficientOrdinate A) (seedToTarget A h hne) := by
  refine ⟨?_, ?_, ?_⟩
  · have hb : (seedToTarget A h hne).comp (algebraMap FX SeedField) =
        (spareConstant (E A)).comp (coefficientBase A) := by
      apply IsFractionRing.ringHom_ext (A := (Polynomial L))
      have hc : ((seedToTarget A h hne).comp (algebraMap RawSeed SeedField)).comp MvPolynomial.C =
          ((spareConstant (E A)).comp (coefficientBase A)).comp (algebraMap (Polynomial L) FX) := by
        apply Polynomial.ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.comp_apply, seedToTarget_apply]
          simp only [seedIntoRaw, rawSeedCoeff, rawConstant, rawSpare, RingHom.comp_apply,
            MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.coe_mapRingHom, Polynomial.map_C, rawRoot, coeffToRoot_toCoeffFrac,
            parameterRoot]
          change spareConstant (E A) (coefficientBase A (algebraMap L FX c)) =
            spareConstant (E A) (coefficientBase A (algebraMap (Polynomial L) FX (algebraMap L (Polynomial L) c)))
          rw [← IsScalarTower.algebraMap_apply L (Polynomial L) FX]
        · rw [RingHom.comp_apply, RingHom.comp_apply, seedToTarget_apply]
          simp [seedIntoRaw, rawSeedCoeff, rawSpare, rawRoot, spareConstant, abscissa]
      intro p
      simpa only [RingHom.comp_apply, rawSeed_C] using RingHom.congr_fun hc p
    exact RingHom.congr_fun hb
  · rw [← rawSeed_X 1, seedToTarget_apply]
    simp [seedIntoRaw, rawSpare, rawRoot, spareConstant]
  · rw [← rawSeed_X 0, seedToTarget_apply]
    simp [seedIntoRaw, rawSpare, spareVariable]
private def evalTarget (h : Denominators A) (hne : Nontrivial (S A)) :
    MvPolynomial (Fin n) SeedField →+* T A :=
  MvPolynomial.eval₂Hom (seedToTarget A h hne) (spareConstant (E A) ∘ coefficientCoordinate A)
private theorem evalTarget_parameter (h : Denominators A) (hne : Nontrivial (S A)) :
    (evalTarget A h hne).comp (MvPolynomial.map (algebraMap L SeedField)) =
      (spareConstant (E A)).comp (parameterRoot A) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, MvPolynomial.map_C, evalTarget, MvPolynomial.eval₂Hom_C, parameterRoot]
    rw [IsScalarTower.algebraMap_apply L FX SeedField, (seedToTarget_ordinate A h hne).1]
  · intro i
    simp [evalTarget, parameterRoot]
private def sectionToTarget (h : Denominators A) (hne : Nontrivial (S A)) : S A →+* T A :=
  Ideal.Quotient.lift _ (evalTarget A h hne) (by
    apply (show _ ≤ RingHom.ker (evalTarget A h hne) from ?_)
    apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro p hp
      change ((evalTarget A h hne).comp (MvPolynomial.map (algebraMap L SeedField))) p = 0
      rw [evalTarget_parameter, RingHom.comp_apply,
        RingHom.mem_ker.mp (show p ∈ RingHom.ker (parameterRoot A) from (parameterRoot_ker A).symm ▸ hp),
        map_zero]
    · apply Ideal.span_le.mpr
      rintro _ ⟨⟩
      change evalTarget A h hne (ordinateForm A.equation) = 0
      rw [ordinate_eval, evalTarget_parameter]
      simp only [evalTarget, MvPolynomial.eval₂Hom_C,
        (seedToTarget_ordinate A h hne).1, (seedToTarget_ordinate A h hne).2.1]
      have hv : (spareConstant (E A)).comp (parameterRoot A) =
          ((spareConstant (E A)).comp (coeffToRoot A)).comp (toCoeffFrac A) :=
        RingHom.ext fun p => by simp
      rw [hv, ← primitive_eval]
      have hr : rawRoot A (primitiveEquation A) = 0 := (rawRoot_eq_zero A _).mpr dvd_rfl
      have hx : Polynomial.eval₂RingHom ((spareConstant (E A)).comp (coeffToRoot A))
          (spareConstant (E A) (coefficientBase A abscissa)) =
          (spareConstant (E A)).comp (Polynomial.eval₂RingHom (coeffToRoot A) (coefficientBase A abscissa)) := by
        apply Polynomial.ringHom_ext <;> simp
      rw [hx, ← Polynomial.hom_eval₂]
      exact (spareConstant (E A)).map_zero' ▸ congrArg (spareConstant (E A)) hr)
private theorem sectionToTarget_scalar (h : Denominators A) (hne : Nontrivial (S A)) :
    (sectionToTarget A h hne).comp (scalarMap A) = seedToTarget A h hne := by
  ext p
  exact MvPolynomial.eval₂Hom_C _ _ _
private theorem sectionToTarget_raw (h : Denominators A) (hne : Nontrivial (S A)) :
    (sectionToTarget A h hne).comp (rawSection A h) = rawSpare A := by
  let e := sectionToTarget A h hne
  let b := seedToTarget A h hne
  have hs : ∀ p, e (scalarMap A p) = b p := RingHom.congr_fun (sectionToTarget_scalar A h hne)
  have ho := seedToTarget_ordinate A h hne
  have hc : e.comp (coeffToSection A h) = (spareConstant (E A)).comp (coeffToRoot A) := by
    apply IsFractionRing.ringHom_ext (A := CoeffRing A)
    intro a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    change e (coeffToSection A h (toCoeffFrac A q)) =
      spareConstant (E A) (coeffToRoot A (toCoeffFrac A q))
    rw [coeffToSection_apply, coeffToRoot_toCoeffFrac]
    exact RingHom.congr_fun (evalTarget_parameter A h hne) q
  have hx : e.comp (Polynomial.eval₂RingHom (coeffToSection A h) (sectionX A)) =
      (spareConstant (E A)).comp (Polynomial.eval₂RingHom (coeffToRoot A) (coefficientBase A abscissa)) := by
    apply Polynomial.ringHom_ext
    · simpa only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using
        RingHom.congr_fun hc
    · simpa only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sectionX, hs]
        using ho.1 abscissa
  have hy : e.comp (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (coeffToSection A h) (sectionX A))
      (scalarMap A (K1_14_2.generic 1))) = (spareConstant (E A)).comp (rawRoot A) := by
    apply Polynomial.ringHom_ext
    · simpa only [RingHom.comp_apply, rawRoot, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using
        RingHom.congr_fun hx
    · simp only [RingHom.comp_apply, rawRoot, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [hs]
      exact ho.2.1
  apply Polynomial.ringHom_ext
  · simpa only [RingHom.comp_apply, rawSection, rawSpare, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C, spareConstant] using
      RingHom.congr_fun hy
  · simp only [RingHom.comp_apply, rawSection, rawSpare, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.coe_mapRingHom, Polynomial.map_X]
    change e (scalarMap A (K1_14_2.generic 0)) = spareVariable (E A)
    rw [hs]
    exact ho.2.2
private theorem sectionToTarget_injective (h : Denominators A) (hne : Nontrivial (S A)) :
    Function.Injective (sectionToTarget A h hne) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro s hs
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  let M := (nonZeroDivisors RawSeed).map (MvPolynomial.C (σ := Fin n))
  obtain ⟨⟨q, d⟩, hd⟩ := IsLocalization.surj M f
  obtain ⟨a, ha, had⟩ := d.prop
  have he : (quotientMap A).comp (algebraMap (MvPolynomial (Fin n) RawSeed) (MvPolynomial (Fin n) SeedField)) =
      (rawSection A h).comp (MvPolynomial.eval₂Hom (seedIntoRaw A)
        (Polynomial.C ∘ Polynomial.C ∘ Polynomial.C ∘ toCoeffFrac A ∘ MvPolynomial.X)) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C,
        MvPolynomial.eval₂Hom_C]
      exact (RingHom.congr_fun (sectionSeed A h) p).symm
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_X,
        MvPolynomial.eval₂Hom_X', Function.comp_apply, rawSection, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, coeffToSection_apply, sectionParameter]
  let r : Raw A := MvPolynomial.eval₂Hom (seedIntoRaw A)
    (Polynomial.C ∘ Polynomial.C ∘ Polynomial.C ∘ toCoeffFrac A ∘ MvPolynomial.X) q
  have hmul : quotientMap A f * scalarMap A (algebraMap RawSeed SeedField a) = rawSection A h r := by
    let m := algebraMap (MvPolynomial (Fin n) RawSeed) (MvPolynomial (Fin n) SeedField)
    calc
      _ = quotientMap A (f * m d) := by
        rw [map_mul, ← had, show m = MvPolynomial.map (algebraMap RawSeed SeedField) from rfl,
          MvPolynomial.map_C]
        rfl
      _ = ((quotientMap A).comp m) q := congrArg (quotientMap A) hd
      _ = _ := RingHom.congr_fun he q
  have hzero : rawSpare A r = 0 := by
    rw [← RingHom.congr_fun (sectionToTarget_raw A h hne) r, RingHom.comp_apply, ← hmul, map_mul]
    rw [show sectionToTarget A h hne (quotientMap A f) = 0 from hs, zero_mul]
  rw [rawSection_eq_zero A h r hzero] at hmul
  exact ((IsLocalization.map_units SeedField ⟨a, ha⟩).map (scalarMap A)).mul_left_eq_zero.mp hmul
private theorem sectionToTarget_surjective (h : Denominators A) (hne : Nontrivial (S A))
    (hf : Module.Finite SeedField (S A)) : Function.Surjective (sectionToTarget A h hne) := by
  let e := sectionToTarget A h hne
  let : IsDomain (S A) := (sectionToTarget_injective A h hne).isDomain e
  let : Field (S A) := (IsField.of_isDomain_of_finite SeedField (S A)).toField
  let U := e.fieldRange
  let : Algebra FX (RootField R) := (rootBase R).toAlgebra
  let V : IntermediateField FX (RootField R) :=
    { (U.comap (spareConstant (E A))).map (coefficientRootInclusion A) with
      algebraMap_mem' := fun x => ⟨coefficientBase A x,
        ⟨scalarMap A (algebraMap FX SeedField x), by
          rw [← (seedToTarget_ordinate A h hne).1 x]
          exact RingHom.congr_fun (sectionToTarget_scalar A h hne) _⟩, rfl⟩ }
  have hraw (q : EquationRing A) : spareConstant (E A) (rawRoot A q) ∈ U :=
    ⟨rawSection A h (Polynomial.C q), by
      simpa only [RingHom.comp_apply, rawSpare, Polynomial.coe_mapRingHom, Polynomial.map_C, spareConstant]
        using RingHom.congr_fun (sectionToTarget_raw A h hne) (Polynomial.C q)⟩
  have hV : coefficientRoot A ≤ V := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | hi)
    · refine ⟨coefficientCoordinate A i, ?_, rfl⟩
      simpa [rawRoot, parameterRoot] using
        hraw (Polynomial.C (Polynomial.C (toCoeffFrac A (MvPolynomial.X i))))
    · obtain rfl := Set.mem_singleton_iff.mp hi
      refine ⟨coefficientOrdinate A, ?_, rfl⟩
      simpa [rawRoot] using hraw Polynomial.X
  have hconst (a : E A) : spareConstant (E A) a ∈ U := by
    obtain ⟨v, hv, heq⟩ := hV a.property
    exact (coefficientRootInclusion A).injective heq ▸ hv
  have ht : spareVariable (E A) ∈ U :=
    ⟨scalarMap A (K1_14_2.generic 0), (RingHom.congr_fun (sectionToTarget_scalar A h hne) _).trans
      (seedToTarget_ordinate A h hne).2.2⟩
  intro z
  change z ∈ U
  have hpoly : Set.range (algebraMap (Polynomial (E A)) (T A)) ⊆ U := by
    rintro _ ⟨p, rfl⟩
    let v := Polynomial.eval₂RingHom ((spareConstant (E A)).codRestrict U.toSubring hconst)
      (⟨spareVariable (E A), ht⟩ : U.toSubring)
    have hv : U.toSubring.subtype.comp v = algebraMap (Polynomial (E A)) (T A) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [v, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp only [v, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl
    exact (RingHom.congr_fun hv p) ▸ (v p).property
  have hall : (⊤ : Subfield (T A)) ≤ U := by
    rw [← IsFractionRing.closure_range_algebraMap (Polynomial (E A)) (T A)]
    exact Subfield.closure_le.mpr hpoly
  exact hall (Subfield.mem_top _)
theorem proof : K1_14_2_4_1_3_3.c1 := by
  intro C₀ _ J g n R A _ hfin hne hd
  let e := sectionToTarget A hd hne
  refine ⟨RingEquiv.ofBijective e
    ⟨sectionToTarget_injective A hd hne, sectionToTarget_surjective A hd hne hfin⟩, ?_⟩
  change IsOrdinateMap (coefficientBase A) (coefficientOrdinate A)
    ((sectionToTarget A hd hne).comp (scalarMap A))
  exact (sectionToTarget_scalar A hd hne).symm ▸ seedToTarget_ordinate A hd hne
end
end K1_14_2_4_1_3_3_1
end
section
namespace K1_14_2_4_1_3_1
noncomputable section
open MvPolynomial K1_13_6_3_4 K1_14_2_4_1_3
set_option maxHeartbeats 1000000
private theorem boundary_of_valueReduction {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} (hf : f.totalDegree ≤ 1)
    (hd : (affineHilbertPolynomial I).natDegree ≤ 1)
    (h : ValueReduction I (homogeneousComponent 1 f)) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → ∀ x ∈ quotientDegreeLE I (d + 1),
      Ideal.Quotient.mk I f * x ∈ quotientDegreeLE I (d + 1) → x ∈ quotientDegreeLE I d := by
  have hc : f - homogeneousComponent 1 f = MvPolynomial.C (f.coeff 0) := by
    classical
    ext m
    rw [coeff_sub, coeff_homogeneousComponent, coeff_C]
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hn : m.degree = 1
    · simp [hn, Ne.symm hm]
    have hz : f.coeff m = 0 := coeff_eq_zero_of_totalDegree_lt
      (show f.totalDegree < m.degree from by
        have h0 : m.degree ≠ 0 := fun he => hm ((Finsupp.degree_eq_zero_iff m).mp he)
        omega)
    simp [hn, Ne.symm hm, hz]
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := exists_eval_affineHilbertPolynomial I
  refine ⟨max N M, fun d hdm x hx hfx => ?_⟩
  let U := quotientDegreeLE I d
  let V := quotientDegreeLE I (d + 1)
  let W := quotientDegreeLE I (d + 2)
  let U' := U.comap V.subtype
  let V' := V.comap W.subtype
  have hUV : U ≤ V := quotientDegreeLE_mono I (by omega)
  have hVW : V ≤ W := quotientDegreeLE_mono I (by omega)
  let μ : V →ₗ[k] W := ((LinearMap.mulLeft k (Ideal.Quotient.mk I f)).domRestrict V).codRestrict W
    (fun z => by
      change Ideal.Quotient.mk I f * z.val ∈ quotientDegreeLE I (d + 2)
      simpa only [Nat.add_comm 1, Nat.add_assoc] using
        (mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I := I) hf) z.property))
  let φ := V'.mkQ.comp μ
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨z, rfl⟩ := V'.mkQ_surjective q
    obtain ⟨a, ha, b, hb, he⟩ := hN (d + 1) (by omega) z.val z.property
    refine ⟨⟨b, hb⟩, ?_⟩
    change V'.mkQ (μ ⟨b, hb⟩) = V'.mkQ z
    apply (Submodule.Quotient.eq V').mpr
    change Ideal.Quotient.mk I f * b - z.val ∈ V
    rw [he, sub_add_eq_sub_sub, sub_right_comm, ← sub_mul, ← map_sub, hc]
    have hC : Ideal.Quotient.mk I (MvPolynomial.C (f.coeff 0)) ∈ quotientDegreeLE I 0 :=
      mk_mem_quotientDegreeLE (totalDegree_C _).le
    exact V.sub_mem (by simpa only [zero_add] using mul_mem_quotientDegreeLE hC hb) ha
  have hk : U' ≤ LinearMap.ker φ := by
    intro z hz
    rw [LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by
      change Ideal.Quotient.mk I f * z.val ∈ quotientDegreeLE I (d + 1)
      simpa only [Nat.add_comm 1] using
        (mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I := I) hf) (show z.val ∈ U from hz)))
  have hnull := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hφ, finrank_top] at hnull
  have hquot := V'.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hVW).finrank_eq] at hquot
  have hlinear : Module.finrank k W + Module.finrank k U = 2 * Module.finrank k V := by
    change affineHilbertFunction I (d + 2) + affineHilbertFunction I d =
      2 * affineHilbertFunction I (d + 1)
    have hP (z : ℚ) : (affineHilbertPolynomial I).eval z =
        (affineHilbertPolynomial I).coeff 1 * z + (affineHilbertPolynomial I).coeff 0 := by
      nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hd]
      simp
    have h (i : ℕ) : (affineHilbertFunction I (d + i) : ℚ) =
        (affineHilbertPolynomial I).coeff 1 * ((d : ℚ) + i) +
        (affineHilbertPolynomial I).coeff 0 := by
      rw [← hM (d + i) (by omega), hP, Nat.cast_add]
    have hr := h 0
    simp only [Nat.cast_zero, add_zero] at hr
    exact_mod_cast (show (affineHilbertFunction I (d + 2) : ℚ) + affineHilbertFunction I d =
      2 * affineHilbertFunction I (d + 1) by rw [h 2, hr, h 1]; push_cast; ring)
  have heq : U' = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hk (by
    rw [(Submodule.comapSubtypeEquivOfLe hUV).finrank_eq]
    omega)
  have hx' : (⟨x, hx⟩ : V) ∈ LinearMap.ker φ := LinearMap.mem_ker.mpr
    ((Submodule.Quotient.mk_eq_zero _).mpr hfx)
  rw [← heq] at hx'
  exact hx'
section Geometry
variable {k E F σ ι : Type*} [Field k] [Field E] [Field F]
private theorem map_component (a : k →+* E) (p : MvPolynomial σ k) (d : ℕ) :
    map a (homogeneousComponent d p) = homogeneousComponent d (map a p) := by
  ext m
  by_cases hm : m.degree = d <;>
    simp only [coeff_map, coeff_homogeneousComponent, hm, ite_true, ite_false, map_zero]
private theorem totalDegree_map_le (a : k →+* E) (p : MvPolynomial σ k) :
    (map a p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset a p)
variable [Algebra k E] [Algebra E F] [Algebra k F] [IsScalarTower k E F]
private theorem boundary_map_le (I : Ideal (MvPolynomial σ k)) :
    (boundaryIdeal I).map (map (algebraMap k E)) ≤ boundaryIdeal (extendedIdeal E I) := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨p, d, hp, hd, rfl⟩
  change map _ (homogeneousComponent d p) ∈ boundaryIdeal _
  rw [map_component]
  exact Ideal.subset_span ⟨map _ p, d, Ideal.mem_map_of_mem _ hp,
    (totalDegree_map_le _ _).trans hd, rfl⟩
private theorem eval_map_point (p : MvPolynomial σ k) (b : σ → F) :
    aeval b (map (algebraMap k E) p) = (aeval b p : F) := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def]
private theorem eval_scale [Fintype σ] {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : σ → F) (t : F) :
    (aeval (fun i => t * x i) p : F) = t ^ d * aeval x p := by
  classical
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : m.degree = d := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero h)
  rw [show (∏ i : σ, (t * x i) ^ m i) = t ^ d * ∏ i : σ, x i ^ m i by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_eq_sum, he]]
  ac_rfl
private theorem normalize [Fintype σ] [LinearOrder σ] [WellFoundedGT σ] [IsAlgClosed k]
    (I : Ideal (MvPolynomial σ k)) (hd : (affineHilbertPolynomial I).natDegree = 1)
    {x : σ → F} (hx : x ∈ zeroLocus F (boundaryIdeal (extendedIdeal E I)))
    {i : σ} (hi : x i ≠ 0) :
    ∃ b : σ → k, b ∈ zeroLocus k (boundaryIdeal I) ∧ b i = 1 ∧
      (algebraMap k F ∘ b) = fun j => (x i)⁻¹ * x j := by
  let y : σ → F := fun j => (x i)⁻¹ * x j
  have hy : y i = 1 := inv_mul_cancel₀ hi
  have hx' : x ∈ zeroLocus F (boundaryIdeal I) := by
    intro p hp
    rw [← eval_map_point (E := E)]
    exact hx _ (boundary_map_le I (Ideal.mem_map_of_mem _ hp))
  have hyB : boundaryIdeal I ≤ RingHom.ker (aeval y).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p, d, hp, hn, rfl⟩
    change (aeval y (homogeneousComponent d p) : F) = 0
    rw [eval_scale (homogeneousComponent_isHomogeneous ..), hx' _ (Ideal.subset_span
      ⟨p, d, hp, hn, rfl⟩), mul_zero]
  have hyC : y ∈ zeroLocus F (boundaryChart I i) := by
    change boundaryChart I i ≤ RingHom.ker (aeval y).toRingHom
    refine sup_le hyB (Ideal.span_le.mpr ?_)
    rintro _ (rfl : _ = MvPolynomial.X i - 1)
    change (aeval y (MvPolynomial.X i - 1 : MvPolynomial σ k) : F) = 0
    simp [hy]
  let J := boundaryChart I i
  let : Module.Finite k (MvPolynomial σ k ⧸ J) :=
    moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero
      (K1_13_5_4_4_2.boundaryChart_dimension I hd i)
  let e : (MvPolynomial σ k ⧸ J) →ₐ[k] F := Ideal.Quotient.liftₐ J (aeval y) hyC
  have hroot (j : σ) : IsIntegral k (y j) := by
    have h := (Algebra.IsIntegral.isIntegral (R := k)
      (Ideal.Quotient.mk J (MvPolynomial.X j))).map e
    change IsIntegral k ((aeval y) (MvPolynomial.X j : MvPolynomial σ k)) at h
    simpa only [aeval_X] using h
  have hconstant (j : σ) : ∃ b : k, algebraMap k F b = y j := by
    apply (hroot j).mem_range_algHom_of_minpoly_splits (K := k) _ (Algebra.ofId k F)
    simpa only [Algebra.algebraMap_self, Polynomial.map_id] using IsAlgClosed.splits (minpoly k (y j))
  choose b hb using hconstant
  have hb' : algebraMap k F ∘ b = y := funext hb
  refine ⟨b, ?_, (algebraMap k F).injective ((hb i).trans (hy.trans (map_one _).symm)), hb'⟩
  intro p hp
  apply (algebraMap k F).injective
  rw [map_zero]
  change (Algebra.ofId k F) (aeval b p) = 0
  rw [MvPolynomial.comp_aeval_apply, show (fun i => (Algebra.ofId k F) (b i)) = y from hb']
  exact hyB hp
private theorem point_of_prime [Fintype σ] [IsAlgClosed k]
    (I : Ideal (MvPolynomial σ k)) (hI : I.IsPrime) :
    ∃ b : σ → k, b ∈ zeroLocus k I := by
  by_contra! h
  have hZ : zeroLocus k I = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  let : I.IsPrime := hI
  have he := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) I
  rw [hZ] at he
  apply hI.ne_top
  rw [← he]
  exact top_unique fun p _ b hb => False.elim hb
private theorem eval_combination [Fintype ι] (p : ι → MvPolynomial σ k) (w : ι → E)
    (hw : LinearIndependent k w) (b : σ → k)
    (h : (eval (algebraMap k E ∘ b))
      (∑ s, MvPolynomial.C (w s) * map (algebraMap k E) (p s)) = 0) :
    ∀ s, eval b (p s) = 0 := by
  apply (Fintype.linearIndependent_iff.mp hw) (fun s => eval b (p s))
  rw [map_sum] at h
  simpa only [map_mul, eval_C, eval_map, ← MvPolynomial.eval₂_comp,
    Algebra.smul_def, mul_comm] using h
theorem regular_generic_cut [Fintype σ] [LinearOrder σ] [WellFoundedGT σ] [Fintype ι]
    [IsAlgClosed k] (I : Ideal (MvPolynomial σ k)) (hI : I.IsPrime)
    (p : ι → MvPolynomial σ k) (w : ι → E) (hw : LinearIndependent k w)
    (hp : ∀ s, (p s).totalDegree ≤ 1)
    (haff : ∀ b ∈ zeroLocus k I, ∃ s, eval b (p s) ≠ 0)
    (hinf : ∀ b ∈ zeroLocus k (boundaryIdeal I),
      (∀ s, eval b (homogeneousComponent 1 (p s)) = 0) → b = 0)
    (hd : (affineHilbertPolynomial I).natDegree ≤ 1) :
    RegularLinearCut (extendedIdeal E I)
      (∑ s, MvPolynomial.C (w s) * map (algebraMap k E) (p s)) := by
  let J := extendedIdeal E I
  let f : MvPolynomial σ E := ∑ s, MvPolynomial.C (w s) * map (algebraMap k E) (p s)
  have hf : f.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro s _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_map_le _ _).trans (hp s)
  have hJ : J.IsPrime := K1_13_6_3_5_2.isPrime_map I hI
  have hne : Ideal.Quotient.mk J f ≠ 0 := by
    obtain ⟨b, hb⟩ := point_of_prime I hI
    obtain ⟨s, hs⟩ := haff b hb
    have hb' : (algebraMap k E ∘ b) ∈ zeroLocus E J := by
      change J ≤ RingHom.ker (aeval (algebraMap k E ∘ b)).toRingHom
      apply Ideal.map_le_iff_le_comap.mpr
      intro q hq
      change (aeval _ (map (algebraMap k E) q) : E) = 0
      rw [eval_map_point]
      change (aeval (fun i => (Algebra.ofId k E) (b i)) q : E) = 0
      rw [← MvPolynomial.comp_aeval_apply b (Algebra.ofId k E), hb q hq, map_zero]
    intro hz
    apply hs
    exact eval_combination p w hw b (by
      rw [← aeval_eq_eval]
      exact hb' f (Ideal.Quotient.eq_zero_iff_mem.mp hz)) s
  refine ⟨hf, (IsRegular.of_ne_zero hne).1, ?_⟩
  have hdJ : affineHilbertPolynomial J = affineHilbertPolynomial I :=
    K1_13_5_5_2.hilbertPolynomial_map I
  by_cases hz : (affineHilbertPolynomial I).natDegree = 0
  · let : Module.Finite E (MvPolynomial σ E ⧸ J) :=
      moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (hdJ.symm ▸ hz)
    obtain ⟨N, hN⟩ := exists_quotientDegreeLE_eq_top J
    exact ⟨N, fun d hd x _ _ => by rw [hN d hd]; trivial⟩
  have hdim : (affineHilbertPolynomial I).natDegree = 1 := by omega
  let l := homogeneousComponent 1 f
  have hreduce : ValueReduction J l := by
    apply K1_13_5_4_4_2.valueReduction_of_geometric (K := AlgebraicClosure E) _
      (homogeneousComponent_isHomogeneous ..)
    intro x hx hval
    funext i
    change x i = 0
    by_contra hi
    obtain ⟨b, hb, hbi, he⟩ := normalize I hdim hx hi
    have hcut : (aeval (algebraMap k (AlgebraicClosure E) ∘ b) l : AlgebraicClosure E) = 0 := by
      rw [he, eval_scale (homogeneousComponent_isHomogeneous ..), hval, mul_zero]
    have heval : eval (algebraMap k E ∘ b) l = 0 := by
      apply (algebraMap E (AlgebraicClosure E)).injective
      rw [map_zero, ← aeval_eq_eval]
      change (Algebra.ofId E (AlgebraicClosure E)) (aeval _ l) = 0
      rw [MvPolynomial.comp_aeval_apply]
      change (aeval (fun i => algebraMap E (AlgebraicClosure E) (algebraMap k E (b i))) l :
        AlgebraicClosure E) = 0
      simp_rw [← IsScalarTower.algebraMap_apply k E (AlgebraicClosure E)]
      exact hcut
    have hl : l = ∑ s, MvPolynomial.C (w s) *
        map (algebraMap k E) (homogeneousComponent 1 (p s)) := by
      simp only [l, f, map_sum, homogeneousComponent_C_mul, map_component]
    rw [hl] at heval
    have hb0 := hinf b hb (eval_combination _ w hw b heval)
    rw [hb0] at hbi
    exact zero_ne_one hbi
  exact boundary_of_valueReduction hf (hdJ ▸ hd) hreduce
end Geometry
end
end K1_14_2_4_1_3_1
end
section
namespace K1_14_2_4_1_3_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_3 K1_13_6_3_4 MvPolynomial
open scoped Polynomial
set_option maxHeartbeats 1000000
private theorem parameter_regular {n : ℕ} (I : Ideal (ParameterRing n)) (hI : I.IsPrime)
    (hd : (affineHilbertPolynomial I).natDegree ≤ 1) :
    RegularLinearCut (extendedIdeal (SliceField n) I) (coefficientCut n) := by
  let p : Option (Fin n) → ParameterRing n := fun i => i.elim (-1) MvPolynomial.X
  have hw : LinearIndependent L (sliceVariable (n := n)) := by
    have h := (MvPolynomial.linearIndependent_X (Option (Fin n)) FX).map'
      (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective (SourceRing n) (SliceField n)))
    exact h.restrict_scalars' (R := L)
  have hp (s : Option (Fin n)) : (p s).totalDegree ≤ 1 := by
    cases s <;> simp [p]
  have h := regular_generic_cut I hI p _ hw hp
    (fun b _ => ⟨none, by simp [p]⟩)
    (fun b _ hb => funext fun i => by simpa [p, (homogeneousComponent_eq_self
      (isHomogeneous_X L i))] using hb (some i)) hd
  simp only [Fintype.sum_option, p, Option.elim_none, Option.elim_some, map_neg, map_one,
    MvPolynomial.map_X, mul_neg, mul_one] at h
  unfold coefficientCut
  convert h using 2
  ring
private theorem independent_powers {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} (h : Transcendental k x) :
    LinearIndependent k (fun j : ℕ => x ^ j) := by
  have h' := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))
  simpa [Function.comp_def, ← Polynomial.C_mul_X_pow_eq_monomial] using h'
private def xValue : FX := algebraMap (Polynomial L) FX Polynomial.X
private def ordinateWeight {a b : ℕ} (s : Fin a × Fin b) : SeedField :=
  algebraMap FX SeedField (xValue ^ s.2.val) * K1_14_2.generic 1 ^ s.1.val
private theorem ordinateWeight_independent (a b : ℕ) :
    LinearIndependent L (ordinateWeight (a := a) (b := b)) := by
  have hx : Transcendental L xValue :=
    (transcendental_algebraMap_iff (IsFractionRing.injective (Polynomial L) FX)).2
      (Polynomial.transcendental_X L)
  have hy : Transcendental FX (K1_14_2.generic 1) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective Seeds SeedField)).2
      (MvPolynomial.transcendental_X FX 1)
  have hX := (independent_powers hx).comp (fun i : Fin b => i.val) Fin.val_injective
  have hY := (independent_powers hy).comp (fun j : Fin a => j.val) Fin.val_injective
  apply Fintype.linearIndependent_iff.mpr
  intro c hc s
  have he : ∑ j : Fin a, (∑ i : Fin b, c (j, i) • xValue ^ i.val) • K1_14_2.generic 1 ^ j.val = 0 := by
    rw [Fintype.sum_prod_type] at hc
    simpa only [ordinateWeight, Algebra.smul_def, map_sum, map_mul,
      IsScalarTower.algebraMap_apply L FX SeedField, Finset.sum_mul, mul_assoc] using hc
  exact (Fintype.linearIndependent_iff.mp hX) (fun i => c (s.1, i))
    ((Fintype.linearIndependent_iff.mp hY) _ he s.1) s.2
private def xBound {n : ℕ} (f : FamilyEquation n) : ℕ :=
  (Finset.range (f.natDegree + 1)).sup (fun j => (f.coeff j).natDegree) + 1
private theorem lt_xBound {n : ℕ} (f : FamilyEquation n) {j : ℕ} (hj : j < f.natDegree + 1) :
    (f.coeff j).natDegree < xBound f :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (f.coeff j).natDegree) (Finset.mem_range.mpr hj))
private def gridCoefficient {n : ℕ} (f : FamilyEquation n)
    (s : Fin (f.natDegree + 1) × Fin (xBound f)) : ParameterRing n :=
  (f.coeff s.1.val).coeff s.2.val
private theorem ordinateForm_sum {n : ℕ} (f : FamilyEquation n) :
    ordinateForm f = ∑ s : Fin (f.natDegree + 1) × Fin (xBound f),
      MvPolynomial.C (ordinateWeight s) * map (algebraMap L SeedField) (gridCoefficient f s) := by
  let χ : (Polynomial (ParameterRing n)) →+* ParameterGeometry n :=
    Polynomial.eval₂RingHom (map (algebraMap L FX)) (MvPolynomial.C xValue)
  let ψ : ParameterGeometry n →+* MvPolynomial (Fin n) SeedField :=
    map (algebraMap FX SeedField)
  let y : MvPolynomial (Fin n) SeedField := MvPolynomial.C (K1_14_2.generic 1)
  have hC (q : ParameterRing n) : ψ (χ (Polynomial.C q)) = map (algebraMap L SeedField) q := by
    change (map (algebraMap FX SeedField))
      ((Polynomial.C q).eval₂ (map (algebraMap L FX)) (MvPolynomial.C xValue)) = _
    rw [Polynomial.eval₂_C, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hX : ψ (χ Polynomial.X) = MvPolynomial.C (algebraMap FX SeedField xValue) := by
    change (map (algebraMap FX SeedField))
      (Polynomial.X.eval₂ (map (algebraMap L FX)) (MvPolynomial.C xValue)) = _
    rw [Polynomial.eval₂_X, map_C]
  have hout :
      f = ∑ j : Fin (f.natDegree + 1), Polynomial.C (f.coeff j.val) * Polynomial.X ^ j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (f.coeff j) * Polynomial.X ^ j)]
    exact f.as_sum_range_C_mul_X_pow
  have hin (j : Fin (f.natDegree + 1)) :
      ψ (χ (f.coeff j.val)) =
        ∑ i : Fin (xBound f), MvPolynomial.C (algebraMap FX SeedField (xValue ^ i.val)) *
          map (algebraMap L SeedField) ((f.coeff j.val).coeff i.val) := by
    have hs : f.coeff j.val = ∑ i : Fin (xBound f),
        Polynomial.C ((f.coeff j.val).coeff i.val) * Polynomial.X ^ i.val := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        Polynomial.C ((f.coeff j.val).coeff i) * Polynomial.X ^ i)]
      exact (f.coeff j.val).as_sum_range_C_mul_X_pow' (lt_xBound f j.isLt)
    calc
      _ = ψ (χ (∑ i : Fin (xBound f),
          Polynomial.C ((f.coeff j.val).coeff i.val) * Polynomial.X ^ i.val)) :=
        congrArg (ψ ∘ χ) hs
      _ = _ := by
        simp only [map_sum, map_mul, map_pow, hC, hX]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
  change (f.map χ).eval₂ ψ y = _
  rw [Polynomial.eval₂_map]
  let ε := Polynomial.eval₂RingHom (ψ.comp χ) y
  change ε f = _
  rw [congrArg ε hout, map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, map_pow]
  simp only [ε, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
    RingHom.comp_apply]
  rw [hin, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [y, ← map_pow MvPolynomial.C, gridCoefficient, ordinateWeight, map_mul]
  ac_rfl
private theorem chart_grid_representation {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n) (i : Fin n) :
    MvPolynomial.X i ∈ coefficientIdeal A ∨
      ∃ s : Fin (A.equation.natDegree + 1) × Fin (xBound A.equation),
        gridCoefficient A.equation s - MvPolynomial.X i ∈ coefficientIdeal A := by
  obtain ⟨j, k, h⟩ := coefficient_representation A i
  by_cases hj : j < A.equation.natDegree + 1
  · by_cases hk : k < xBound A.equation
    · exact Or.inr ⟨(⟨j, hj⟩, ⟨k, hk⟩), h⟩
    · have hz : (A.equation.coeff j).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lt_xBound _ hj) (by omega))
      left
      simpa [hz] using h
  · have hz : A.equation.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    left
    simpa [hz] using h
private theorem chart_has_coefficient {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n)
    (b : Fin n → L) (hb : b ∈ zeroLocus L (coefficientIdeal A)) :
    ∃ s : Fin (A.equation.natDegree + 1) × Fin (xBound A.equation),
      eval b (gridCoefficient A.equation s) ≠ 0 := by
  by_contra! h
  have hb0 (i : Fin n) : b i = 0 := by
    rcases chart_grid_representation A i with hi | ⟨s, hs⟩
    · simpa [aeval_eq_eval] using hb _ hi
    · have he := hb _ hs
      simpa [aeval_eq_eval, h s] using he
  obtain ⟨ℓ, hℓ⟩ := coefficient_normalization A
  have hnorm := hb _ hℓ
  simp [aeval_eq_eval, hb0] at hnorm
private theorem chart_boundary_has_coefficient {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
    {R : PrimitiveRoot C₀ J g} (A : CoefficientChart R n)
    (b : Fin n → L) (hb : b ∈ zeroLocus L (boundaryIdeal (coefficientIdeal A)))
    (h : ∀ s, eval b (homogeneousComponent 1 (gridCoefficient A.equation s)) = 0) :
    b = 0 := by
  funext i
  rcases chart_grid_representation A i with hi | ⟨s, hs⟩
  · have hX : MvPolynomial.X i ∈ boundaryIdeal (coefficientIdeal A) :=
      Ideal.subset_span ⟨MvPolynomial.X i, 1, hi, (totalDegree_X i).le,
        (homogeneousComponent_eq_self (isHomogeneous_X L i)).symm⟩
    simpa [aeval_eq_eval] using hb _ hX
  · have hd : (gridCoefficient A.equation s - MvPolynomial.X i).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (A.degree.2 _ _) (totalDegree_X i).le)
    have he := hb _ (Ideal.subset_span ⟨_, 1, hs, hd, rfl⟩)
    simpa [aeval_eq_eval, homogeneousComponent_eq_self (isHomogeneous_X L i), h s] using he
theorem proof : K1_14_2_4_1_3.c1 := by
  intro C₀ _ J g n R A hd
  have hI : (coefficientIdeal A).IsPrime := RingHom.ker_isPrime _
  refine ⟨parameter_regular _ hI hd, ?_⟩
  rw [ordinateForm_sum]
  exact regular_generic_cut _ hI (gridCoefficient A.equation) _
    (ordinateWeight_independent _ _) (fun s => A.degree.2 s.1 s.2)
    (chart_has_coefficient A) (chart_boundary_has_coefficient A) hd
end
end K1_14_2_4_1_3_1
end
section
set_option maxHeartbeats 600000
namespace K1_14_2_4_1_3_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_3 K1_14_2_4_1_3_2
open MvPolynomial
open scoped Polynomial
private theorem fraction_mem {P T : Type*} [CommRing P] [Field T]
    [Algebra P T] [IsFractionRing P T] (U : Subfield T)
    (h : ∀ p : P, algebraMap P T p ∈ U) (x : T) : x ∈ U := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective P x
  exact U.div_mem (h p) (h q)
theorem proof : K1_14_2_4_1_3_2.c1 := by
  intro C₀ _ J g n R A h
  let : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  let := sliceAlgebra (coefficientParameter A.coordinate)
    (coefficientParameter_injective A.coordinate h)
  intro hfinite
  classical
  let S := SliceField n
  let F := CoefficientField A.coordinate
  let B := FractionRing (Polynomial F)
  let W := RationalWeightRing F n
  let T := RationalWeightField F n
  let a := coefficientTuple A.coordinate
  let k : W →+* T := algebraMap W T
  let b : B →+* T := k.comp MvPolynomial.C
  let c : F →+* T := b.comp ((algebraMap (Polynomial F) B).comp Polynomial.C)
  let ev : MvPolynomial (Fin n) S →ₐ[S] T := aeval (c ∘ a)
  have hFX (x : FX) :
      algebraMap S T (algebraMap FX S x) = b (abscissaMap (algebraMap L F) x) := by
    rw [IsScalarTower.algebraMap_apply FX (SourceRing n) S]
    rw [MvPolynomial.algebraMap_eq, sliceAlgebra_apply]
    exact congrArg k (eval₂Hom_C _ _ _)
  have hL (x : L) :
      algebraMap S T (algebraMap L S x) = c (algebraMap L F x) := by
    rw [IsScalarTower.algebraMap_apply L FX S, hFX]
    rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq]
    simp only [c, RingHom.comp_apply, abscissaMap, IsFractionRing.map,
      IsLocalization.map_eq, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rfl
  have ev_coeff :
      ev.toRingHom.comp (MvPolynomial.map (algebraMap L S)) =
        c.comp (eval₂Hom (algebraMap L F) a) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, MvPolynomial.map_C, eval₂Hom_C]
      change aeval (R := S) (c ∘ a) (C (algebraMap L S x)) = _
      rw [aeval_C, hL]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, eval₂Hom_X']
      exact aeval_X (R := S) (c ∘ a) i
  have coeff_compat :
      F.val.toRingHom.comp (eval₂Hom (algebraMap L F) a) =
        eval₂Hom (constToSeed C₀) A.coordinate := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, eval₂Hom_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X']
      rfl
  have hweight (i : Fin n) : algebraMap S T (sliceVariable (some i)) = k (MvPolynomial.X i) := by
    rw [sliceVariable, sliceAlgebra_apply]
    simp only [coefficientParameter, parameterEval, eval₂Hom_X', Option.elim_some]
    rfl
  have hoffset : algebraMap S T (sliceVariable (n := n) none) =
      ∑ i, k (MvPolynomial.X i) * c (a i) := by
    rw [sliceVariable, sliceAlgebra_apply]
    simp only [coefficientParameter, parameterEval, eval₂Hom_X', Option.elim_none,
      map_sum, map_mul]
    rfl
  have hcut :
      extendedIdeal S (coefficientIdeal A) ⊔ Ideal.span {coefficientCut n} ≤
        RingHom.ker ev.toRingHom := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro p hp
      have hz : eval₂Hom (algebraMap L F) a p = 0 := by
        apply F.val.toRingHom.injective
        rw [map_zero, ← RingHom.comp_apply, coeff_compat]
        exact RingHom.mem_ker.mp hp
      change (ev.toRingHom.comp (MvPolynomial.map (algebraMap L S))) p = 0
      rw [ev_coeff, RingHom.comp_apply, hz, map_zero]
    · intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      change ev (coefficientCut n) = 0
      rw [coefficientCut, map_sub, sub_eq_zero, map_sum]
      change _ = aeval (R := S) (c ∘ a) (C (sliceVariable (n := n) none))
      rw [aeval_C, hoffset]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul]
      change aeval (R := S) (c ∘ a) (C (sliceVariable (some i))) *
        aeval (R := S) (c ∘ a) (MvPolynomial.X i) = _
      rw [aeval_C, aeval_X, hweight]
      rfl
  let f : CoefficientSection A →ₐ[S] T :=
    Ideal.Quotient.liftₐ _ ev (fun p hp => RingHom.mem_ker.mp (hcut hp))
  refine ⟨f, ?_⟩
  let : Module.Finite S f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let U := f.range.toIntermediateField' (IsField.of_isDomain_of_finite S f.range)
  have hcoord (i : Fin n) : c (a i) ∈ U := by
    refine (AlgHom.mem_range f).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X i), ?_⟩
    change ev (MvPolynomial.X i) = _
    exact aeval_X (c ∘ a) i
  let V : Subfield B := U.toSubfield.comap b
  let D : Subfield F := V.comap ((algebraMap (Polynomial F) B).comp Polynomial.C)
  let D' : IntermediateField L (ConstantSeedField C₀) :=
    (D.map F.val.toRingHom).toIntermediateField (fun x =>
      ⟨algebraMap L F x, by
        change c (algebraMap L F x) ∈ U
        rw [← hL]
        exact U.algebraMap_mem _, rfl⟩)
  have hF : F ≤ D' := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, hcoord i, rfl⟩)
  have hconst (x : F) : (algebraMap (Polynomial F) B) (Polynomial.C x) ∈ V := by
    obtain ⟨y, hy, hyx⟩ := hF x.property
    exact (F.val.toRingHom.injective hyx : y = x) ▸ hy
  have hx : algebraMap (Polynomial F) B Polynomial.X ∈ V := by
    change b (algebraMap (Polynomial F) B Polynomial.X) ∈ U
    have he := hFX (algebraMap (Polynomial L) FX Polynomial.X)
    simp only [abscissaMap, IsFractionRing.map, IsLocalization.map_eq,
      Polynomial.coe_mapRingHom, Polynomial.map_X] at he
    rw [← he]
    exact U.algebraMap_mem _
  have hB (x : B) : x ∈ V := by
    apply fraction_mem (P := (Polynomial F)) V _ x
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact V.add_mem hp hq
    | monomial m y =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact V.mul_mem (hconst y) (V.pow_mem hx m)
  intro x
  apply (AlgHom.mem_range f).mp
  change x ∈ U.toSubfield
  apply fraction_mem (P := W) U.toSubfield _ x
  intro p
  change k p ∈ U
  induction p using MvPolynomial.induction_on with
  | C y => exact hB y
  | add p q hp hq =>
    rw [map_add]
    exact U.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, ← hweight]
    exact U.mul_mem hp (U.algebraMap_mem _)
end
end K1_14_2_4_1_3_2_1
end
section
set_option autoImplicit false
namespace K1_14_2_3_2
noncomputable section
open K1_14 K1_14_2
abbrev PlaneSeedSection (J : Ideal Seeds) :=
  CoordinateRing (J.map (MvPolynomial.map (algebraMap FX SeedField)) ⊔
    Ideal.span {seedLine 0 1})
end
end K1_14_2_3_2
end
end
end UnitLegacyPart145
