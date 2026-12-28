-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.SliceRegularity
import ProximityPrize.SubmissionLower.SliceEmbeddings
import ProximityPrize.SubmissionLower.SliceMarkLift
set_option linter.all false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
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
private def parameterEval {n : ℕ} (t : Fin n → L) : ParameterGeometry n →+* FX :=
  MvPolynomial.eval (algebraMap L FX ∘ t)
private theorem liftEvaluation {n : ℕ} (t : Fin n → L) :
    (parameterEval t).comp (coefficientsAtX n) =
      (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom (MvPolynomial.eval t)) := by
  apply Polynomial.ringHom_ext
  · have hc : (parameterEval t).comp (MvPolynomial.map (algebraMap L FX)) =
        (algebraMap L FX).comp (MvPolynomial.eval t) := by
      apply MvPolynomial.ringHom_ext <;> simp [parameterEval]
    intro a
    simp only [RingHom.comp_apply, coefficientsAtX, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    calc
      _ = algebraMap L FX (MvPolynomial.eval t a) := DFunLike.congr_fun hc a
      _ = _ := by rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]; rfl
  · simp [parameterEval, coefficientsAtX, abscissa]
theorem resultant_at_mark {n : ℕ} (f : FamilyEquation n) (g : ℕ) (z : K) (t : Fin n → L) :
    MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g)) =
      parameterEval t (chartResultant f g) := by
  change MvPolynomial.eval (baseMark z t) (MvPolynomial.rename Sum.inr (chartResultant f g)) = _
  rw [MvPolynomial.eval_rename]
  rfl
theorem simple_of_resultant {n : ℕ} {f : FamilyEquation n} {g : ℕ}
    (hf : FamilyDegree f g) (hg : 0 < g) {z : K} {t : Fin n → L} {S : (Polynomial K)}
    (hr : (specialize f t).eval (liftPoly S) = 0)
    (hres : MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g)) ≠ 0) :
    (specialize f t).derivative.eval (liftPoly S) ≠ 0 := by
  rw [resultant_at_mark] at hres
  have hmap : (equationAtX f).map (parameterEval t) =
      (specialize f t).map (algebraMap (Polynomial L) FX) := by
    rw [equationAtX, specialize, Polynomial.map_map, Polynomial.map_map, liftEvaluation]
  have hdeg : (equationAtX f).natDegree ≤ g := Polynomial.natDegree_map_le.trans hf.1
  have hroot : ((equationAtX f).map (parameterEval t)).eval (atX S) = 0 := by
    rw [hmap, atX, Polynomial.eval_map_apply, hr, map_zero]
  have hsimple := Polynomial.eval_derivative_map_ne_zero_of_resultant_derivative_padded_ne_zero
    (parameterEval t) (equationAtX f) hdeg hg hres _ hroot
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
      have hm (m : ℕ) : (powerSpan (F := SlopeField n) (genericLinear B) (parameterDegreeLE B D) m).map (mulMark j) ≤
          powerSpan (F := SlopeField n) (genericLinear B) W m := by
        induction m with
        | zero => exact hj
        | succ m ih =>
          change ((parameterDegreeLE B D) ⊔ (powerSpan (F := SlopeField n) (genericLinear B) (parameterDegreeLE B D) m).map (LinearMap.mulLeft (SlopeField n) (genericLinear B))).map (mulMark j) ≤
            W ⊔ (powerSpan (F := SlopeField n) (genericLinear B) W m).map (LinearMap.mulLeft (SlopeField n) (genericLinear B))
          rw [Submodule.map_sup, ← Submodule.map_comp]
          refine sup_le (hj.trans le_sup_left) ?_
          rw [show (mulMark j).comp (LinearMap.mulLeft (SlopeField n) (genericLinear B)) =
              (LinearMap.mulLeft (SlopeField n) (genericLinear B)).comp (mulMark j) from
            LinearMap.ext fun y => mul_left_comm _ _ y, Submodule.map_comp]
          exact (Submodule.map_mono ih).trans le_sup_right
      apply hm (k * q.totalDegree)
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

private abbrev cs_L_f : Field L := inferInstance
private abbrev cs_L_cr : CommRing L := inferInstance
private abbrev cs_FX_f : Field FX := inferInstance
private abbrev cs_FX_cr : CommRing FX := inferInstance
private abbrev cs_FX_r : Ring FX := inferInstance
private abbrev cs_FX_sr : Semiring FX := inferInstance
private abbrev cs_SlF_f (n : ℕ) : Field (SliceField n) := inferInstance
private abbrev cs_SlF_cr (n : ℕ) : CommRing (SliceField n) := inferInstance
private abbrev cs_SlF_r (n : ℕ) : Ring (SliceField n) := inferInstance
private abbrev cs_SlF_sr (n : ℕ) : Semiring (SliceField n) := inferInstance
private abbrev cs_SpF_f (n : ℕ) : Field (SlopeField n) := inferInstance
private abbrev cs_SpF_cr (n : ℕ) : CommRing (SlopeField n) := inferInstance
private abbrev cs_SpF_r (n : ℕ) : Ring (SlopeField n) := inferInstance
private abbrev cs_SpF_sr (n : ℕ) : Semiring (SlopeField n) := inferInstance
private abbrev cs_PG_cr (n : ℕ) : CommRing (ParameterGeometry n) := inferInstance
private abbrev cs_SR_cr (n : ℕ) : CommRing (SourceRing n) := inferInstance
private abbrev cs_CB_cr (n : ℕ) : CommRing (ChartBaseRing n) := inferInstance
attribute [local instance 1500] cs_L_f cs_L_cr cs_FX_f cs_FX_cr cs_FX_r cs_FX_sr cs_SlF_f cs_SlF_cr cs_SlF_r cs_SlF_sr cs_SpF_f cs_SpF_cr cs_SpF_r cs_SpF_sr cs_PG_cr cs_SR_cr cs_CB_cr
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

private abbrev cs_Base_cr {n : ℕ} (B : Ideal (ChartBaseRing n)) : CommRing (Base B) := Ideal.Quotient.commRing B
private abbrev cs_Ext_cr {n : ℕ} (B : Ideal (ChartBaseRing n)) : CommRing (ExtendedBase B) := inferInstance
private abbrev cs_Ext_r {n : ℕ} (B : Ideal (ChartBaseRing n)) : Ring (ExtendedBase B) := inferInstance
private abbrev cs_Ext_sr {n : ℕ} (B : Ideal (ChartBaseRing n)) : Semiring (ExtendedBase B) := inferInstance
private abbrev cs_Loc_cr {n : ℕ} (B : Ideal (ChartBaseRing n)) : CommRing (LocalizedBase B) := inferInstance
private abbrev cs_Loc_r {n : ℕ} (B : Ideal (ChartBaseRing n)) : Ring (LocalizedBase B) := inferInstance
private abbrev cs_Loc_sr {n : ℕ} (B : Ideal (ChartBaseRing n)) : Semiring (LocalizedBase B) := inferInstance
attribute [local instance 1500] cs_Base_cr cs_Ext_cr cs_Ext_r cs_Ext_sr cs_Loc_cr cs_Loc_r cs_Loc_sr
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
