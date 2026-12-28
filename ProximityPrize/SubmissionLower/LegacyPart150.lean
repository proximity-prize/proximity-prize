import ProximityPrize.SubmissionLower.ChartSection
import ProximityPrize.SubmissionLower.LegacyPart146

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart150
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace K1_14_2_4_1_3_3_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_4_1 K1_14_2_4_1_1 K1_14_2_4_1_2 K1_14_2_4_1_3_3
open scoped Polynomial
private abbrev FibrePoly := MvPolynomial (Fin 3) SeedField
private abbrev baseChange : RootAmbient →+* FibrePoly :=
  MvPolynomial.map (algebraMap FX SeedField)
private abbrev fibreIdeal (J : Ideal RootAmbient) : Ideal FibrePoly :=
  J.map baseChange ⊔ Ideal.span {ySection 2}
private def ambientInFibre (J : Ideal RootAmbient) : RootAmbient →+* RootYSection J :=
  (Ideal.Quotient.mk (fibreIdeal J)).comp baseChange
private theorem ambientInFibre_ordinate (J : Ideal RootAmbient) :
    ambientInFibre J (MvPolynomial.X 2) = algebraMap SeedField (RootYSection J)
      (K1_14_2.generic 1) := by
  change Ideal.Quotient.mk (fibreIdeal J) (baseChange (MvPolynomial.X 2)) =
    Ideal.Quotient.mk (fibreIdeal J) (MvPolynomial.C (K1_14_2.generic 1))
  rw [MvPolynomial.map_X, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact (le_sup_right : Ideal.span {ySection 2} ≤ fibreIdeal J)
    (Ideal.mem_span_singleton_self (ySection 2))
attribute [local instance] MvPolynomial.algebraMvPolynomial in
private theorem clear_fibre_denominators (J : Ideal RootAmbient)
    (d : RootAmbient ⧸ J →+* RootYSection J)
    (hd : d.comp (Ideal.Quotient.mk J) = ambientInFibre J)
    (q : RootYSection J) :
    ∃ u : RootYSection J, IsUnit u ∧ ∃ p : (Polynomial (RootAmbient ⧸ J)),
      q * u = Polynomial.eval₂RingHom d
        (algebraMap SeedField (RootYSection J) (K1_14_2.generic 0)) p := by
  let D := RootAmbient ⧸ J
  let Q := RootYSection J
  let : CommRing D := Ideal.Quotient.commRing J
  let : CommRing (Polynomial D) := AddMonoidAlgebra.commRing
  let mkQ := Ideal.Quotient.mk (fibreIdeal J)
  let s : Seeds →+* (Polynomial D) := MvPolynomial.eval₂Hom
    (Polynomial.C.comp ((Ideal.Quotient.mk J).comp MvPolynomial.C))
    ![Polynomial.X, Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X 2))]
  let subst : MvPolynomial (Fin 3) Seeds →+* (Polynomial D) := MvPolynomial.eval₂Hom s
    (fun i => Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X i)))
  let ev : (Polynomial D) →+* Q := Polynomial.eval₂RingHom d
    (algebraMap SeedField Q (K1_14_2.generic 0))
  have hs : ev.comp s = (algebraMap SeedField Q).comp (algebraMap Seeds SeedField) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [s, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, ev, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      calc
        _ = ambientInFibre J (MvPolynomial.C a) := DFunLike.congr_fun hd (MvPolynomial.C a)
        _ = _ := by
          change mkQ (baseChange (MvPolynomial.C a)) =
            mkQ (MvPolynomial.C (algebraMap FX SeedField a))
          rw [MvPolynomial.map_C]
    · intro i
      simp only [s, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      fin_cases i
      · change ev Polynomial.X = algebraMap SeedField Q (K1_14_2.generic 0)
        simp [ev]
      · change ev (Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X 2))) =
          algebraMap SeedField Q (K1_14_2.generic 1)
        simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (DFunLike.congr_fun hd _).trans (ambientInFibre_ordinate J)
  have hsubst : ev.comp subst = mkQ.comp (algebraMap (MvPolynomial (Fin 3) Seeds) FibrePoly) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ev (MvPolynomial.eval₂Hom s _ (MvPolynomial.C a)) =
        mkQ (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.C a))
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      exact DFunLike.congr_fun hs a
    · intro i
      change ev (MvPolynomial.eval₂Hom s _ (MvPolynomial.X i)) =
        mkQ (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.X i))
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
      change Polynomial.eval₂ d _ (Polynomial.C (Ideal.Quotient.mk J (MvPolynomial.X i))) =
        mkQ (MvPolynomial.X i)
      rw [Polynomial.eval₂_C]
      calc
        _ = ambientInFibre J (MvPolynomial.X i) := DFunLike.congr_fun hd _
        _ = _ := by
          change mkQ (baseChange (MvPolynomial.X i)) = mkQ (MvPolynomial.X i)
          rw [MvPolynomial.map_X]
  let M : Submonoid (MvPolynomial (Fin 3) Seeds) := (nonZeroDivisors Seeds).map MvPolynomial.C
  let : IsLocalization M FibrePoly := MvPolynomial.isLocalization (nonZeroDivisors Seeds) SeedField
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := fibreIdeal J) q
  obtain ⟨⟨p, u⟩, hp⟩ := IsLocalization.surj M a
  refine ⟨mkQ (algebraMap (MvPolynomial (Fin 3) Seeds) FibrePoly u),
    (IsLocalization.map_units FibrePoly u).map mkQ,
    subst p, ?_⟩
  change mkQ a * mkQ (algebraMap (MvPolynomial (Fin 3) Seeds) FibrePoly u) = ev (subst p)
  rw [← map_mul, hp]
  exact (DFunLike.congr_fun hsubst p).symm
private theorem fraction_mem {A F G : Type} [CommRing A] [Field F] [Field G]
    [Algebra A F] [IsFractionRing A F] (S : Subfield G) (f : F →+* G)
    (h : ∀ a : A, f (algebraMap A F a) ∈ S) (z : F) : f z ∈ S := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
  rw [map_div₀]
  exact S.div_mem (h a) (h b)
private theorem polynomial_mem {A F : Type} [CommRing A] [Field F]
    (S : Subfield F) (f : (Polynomial A) →+* F)
    (hC : ∀ a, f (Polynomial.C a) ∈ S) (hX : f Polynomial.X ∈ S)
    (p : (Polynomial A)) : f p ∈ S := by
  refine Polynomial.induction_on p hC (fun p q hp hq => ?_) (fun n a ha => ?_)
  · rw [map_add]
    exact S.add_mem hp hq
  · rw [pow_succ, ← mul_assoc, map_mul]
    exact S.mul_mem ha hX
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g : ℕ}
private abbrev rootMap (R : PrimitiveRoot C₀ J g) := K1_14_2_4_1_2.generic R
private theorem rootMap_base (R : PrimitiveRoot C₀ J g) (a : FX) :
    rootMap R (MvPolynomial.C a) = rootBase R a := by
  simp only [K1_14_2_4_1_2.generic, RingHom.comp_apply, genericRootMap, MvPolynomial.eval₂Hom_C]
  rfl
private theorem rootMap_ordinate (R : PrimitiveRoot C₀ J g) :
    rootMap R (MvPolynomial.X 2) = rootOrdinate R := by
  simp only [K1_14_2_4_1_2.generic, RingHom.comp_apply, genericRootMap, MvPolynomial.eval₂Hom_X']
  rfl
private theorem rootMap_kernel (R : PrimitiveRoot C₀ J g) :
    RingHom.ker (rootMap R) = J := by
  ext p
  rw [RingHom.mem_ker]
  change AdjoinRoot.mk (rootEquation R) (genericRootMap C₀ p) = 0 ↔ p ∈ J
  have h : p ∈ J ↔ genericRootMap C₀ p ∈ Ideal.span {rootEquation R} :=
    Iff.of_eq (congrArg (fun I : Ideal RootAmbient => p ∈ I) R.contraction)
  exact (AdjoinRoot.mk_eq_zero.trans Ideal.mem_span_singleton.symm).trans h.symm
private theorem spare_mem (R : PrimitiveRoot C₀ J g)
    (S : Subfield (SpareField (RootField R)))
    (hroot : ∀ p : RootAmbient, spareConstant (RootField R) (rootMap R p) ∈ S)
    (hspare : spareVariable (RootField R) ∈ S)
    (z : SpareField (RootField R)) : z ∈ S := by
  let E := RootField R
  let F := ConstantSeedX C₀
  let : Field E := inferInstanceAs (Field (RootField R))
  let : Field F := inferInstanceAs (Field (ConstantSeedX C₀))
  let k := spareConstant E
  let kF : F →+* SpareField E := k.comp (AdjoinRoot.of (rootEquation R))
  have hC := K1_14_2_4_1_1_1.proof C₀
  let : Algebra (Seeds ⧸ seedEquation C₀) F := (seedCurveMap C₀ hC.kernel).toAlgebra
  let : IsFractionRing (Seeds ⧸ seedEquation C₀) F := hC.localized
  have hseed (a : F) : kF a ∈ S := by
    refine fraction_mem (A := Seeds ⧸ seedEquation C₀) S kF ?_ a
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have heq : genericRootMap C₀ (rootSeeds p) = Polynomial.C (genericSeedMap C₀ p) := by
      have h := DFunLike.congr_fun rootView_seed p
      change rootView (rootSeeds p) = Polynomial.C p at h
      rw [genericRootMap_eq, RingHom.comp_apply]
      change (rootView (rootSeeds p)).map (genericSeedMap C₀) = _
      rw [h, Polynomial.map_C]
    change spareConstant (RootField R)
      ((AdjoinRoot.mk (rootEquation R)) (Polynomial.C (genericSeedMap C₀ p))) ∈ S
    have hp := hroot (rootSeeds p)
    simpa only [K1_14_2_4_1_2.generic, RingHom.comp_apply, heq] using hp
  have hconstants (a : E) : k a ∈ S := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := rootEquation R) a
    change (k.comp (AdjoinRoot.mk (rootEquation R))) p ∈ S
    apply polynomial_mem S
    · exact hseed
    · change k (rootOrdinate R) ∈ S
      simpa only [rootMap_ordinate] using hroot (MvPolynomial.X 2)
  change (RingHom.id (SpareField E)) z ∈ S
  refine fraction_mem (A := (Polynomial E)) S (RingHom.id _) ?_ z
  intro p
  exact polynomial_mem S (algebraMap (Polynomial E) (SpareField E)) hconstants hspare p
private theorem fibre_embedding {E : Type} [Field E] (J : Ideal RootAmbient)
    (ρ : RootAmbient →+* E) (hker : RingHom.ker ρ = J)
    (b : SeedField →+* SpareField E)
    (hb : IsOrdinateMap (ρ.comp MvPolynomial.C) (ρ (MvPolynomial.X 2)) b) :
    ∃ f : RootYSection J →+* SpareField E, Function.Injective f ∧
      f.comp (algebraMap SeedField (RootYSection J)) = b ∧
      f.comp (ambientInFibre J) = (spareConstant E).comp ρ := by
  let Q := RootYSection J
  let k := spareConstant E
  let ev : FibrePoly →+* SpareField E :=
    MvPolynomial.eval₂Hom b (fun i => k (ρ (MvPolynomial.X i)))
  have hev : ev.comp baseChange = k.comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa only [RingHom.comp_apply, MvPolynomial.map_C, ev, MvPolynomial.eval₂Hom_C,
        k] using hb.1 a
    · intro i
      change MvPolynomial.eval₂Hom b (fun i => k (ρ (MvPolynomial.X i)))
        (baseChange (MvPolynomial.X i)) = k (ρ (MvPolynomial.X i))
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have hkill : fibreIdeal J ≤ RingHom.ker ev := by
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, hev,
        RingHom.ker_comp_of_injective _ k.injective, hker]
    · apply Ideal.span_le.mpr
      rintro p ⟨rfl⟩
      change ev (ySection 2) = 0
      simp only [ySection, map_sub, ev, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      exact sub_eq_zero.mpr hb.2.1.symm
  let f : Q →+* SpareField E := Ideal.Quotient.lift (fibreIdeal J) ev
    (fun _ h => RingHom.mem_ker.mp (hkill h))
  have hfBase : f.comp (algebraMap SeedField Q) = b := by
    apply RingHom.ext
    intro a
    change ev (MvPolynomial.C a) = b a
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hfAmbient : f.comp (ambientInFibre J) = k.comp ρ := hev
  let D := RootAmbient ⧸ J
  let : CommRing D := Ideal.Quotient.commRing J
  let : CommRing (Polynomial D) := AddMonoidAlgebra.commRing
  let j : D →+* E := Ideal.Quotient.lift J ρ (fun p hp =>
    RingHom.mem_ker.mp (hker.symm ▸ hp))
  have hj : Function.Injective j :=
    RingHom.lift_injective_of_ker_le_ideal J _ hker.le
  let d : D →+* Q := Ideal.Quotient.lift J (ambientInFibre J) (fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left : J.map baseChange ≤ fibreIdeal J) (Ideal.mem_map_of_mem baseChange hp)))
  have hd : d.comp (Ideal.Quotient.mk J) = ambientInFibre J := rfl
  let t : (Polynomial D) →+* Q := Polynomial.eval₂RingHom d
    (algebraMap SeedField Q (K1_14_2.generic 0))
  have hft : f.comp t = (algebraMap (Polynomial E) (SpareField E)).comp (Polynomial.mapRingHom j) := by
    apply Polynomial.ringHom_ext'
    · apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, t, Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom]
      rw [Polynomial.eval₂_C, Polynomial.map_C]
      change f (d (Ideal.Quotient.mk J p)) = k (ρ p)
      exact DFunLike.congr_fun hfAmbient p
    · change f (Polynomial.eval₂RingHom d
        (algebraMap SeedField Q (K1_14_2.generic 0)) Polynomial.X) = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
      exact (DFunLike.congr_fun hfBase _).trans hb.2.2
  have htinj : Function.Injective (f.comp t) := by
    rw [hft]
    exact (IsFractionRing.injective (Polynomial E) (SpareField E)).comp (Polynomial.map_injective j hj)
  have hfinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro q hq
    obtain ⟨u, hu, p, hp⟩ := clear_fibre_denominators J d hd q
    have hpzero : (f.comp t) p = 0 := by
      change f (t p) = 0
      rw [← show q * u = t p from hp, map_mul, hq, zero_mul]
    have hp0 : p = 0 := (injective_iff_map_eq_zero (f.comp t)).mp htinj p hpzero
    have hp' : q * u = t p := hp
    rw [hp0, map_zero] at hp'
    exact (hu.mul_left_eq_zero).mp hp'
  exact ⟨f, hfinj, hfBase, hfAmbient⟩
theorem proof : K1_14_2_4_1_3_3.c2 := by
  intro C₀ hC J g R hfinite b hb
  let Q := RootYSection J
  have hb' : IsOrdinateMap ((rootMap R).comp MvPolynomial.C) (rootMap R (MvPolynomial.X 2)) b := by
    refine ⟨fun a => ?_, ?_, hb.2.2⟩
    · simpa only [RingHom.comp_apply, rootMap_base] using hb.1 a
    · simpa only [rootMap_ordinate] using hb.2.1
  obtain ⟨f, hfinj, hfBase, hfAmbient⟩ := fibre_embedding J (rootMap R) (rootMap_kernel R) b hb'
  let : IsDomain Q := hfinj.isDomain f
  let : Module.Finite SeedField Q := hfinite
  let : Field Q := (IsField.of_isDomain_of_finite SeedField Q).toField
  have hsurj : Function.Surjective f := by
    intro z
    apply RingHom.mem_fieldRange.mp
    apply spare_mem R f.fieldRange _ _ z
    · intro p
      exact ⟨ambientInFibre J p, DFunLike.congr_fun hfAmbient p⟩
    · exact ⟨algebraMap SeedField Q (K1_14_2.generic 0),
        (DFunLike.congr_fun hfBase _).trans hb.2.2⟩
  exact ⟨RingEquiv.ofBijective f ⟨hfinj, hsurj⟩, hfBase⟩
end
end K1_14_2_4_1_3_3_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5_1
noncomputable section
open K1_14 K1_14_2_4_1 K1_14_2_4_1_5 K1_13_6_3_4 MvPolynomial
def slopeCoeff {n : ℕ} (i : Fin n) : SlopeField n :=
  algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)
def slopeForm (n : ℕ) : MvPolynomial (Fin n) (SlopeField n) :=
  ∑ i, MvPolynomial.C (slopeCoeff i) * MvPolynomial.X i
private theorem eval₂_scale {k E σ : Type*} [Field k] [Field E] [Fintype σ]
    (f : k →+* E) (x : σ → E) (t : E) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    eval₂ f (fun i => t * x i) p = t ^ d * eval₂ f x p := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e.degree = d := by
    by_contra h
    exact (mem_support_iff.mp he) (hp.coeff_eq_zero h)
  rw [show (∏ i : σ, (t * x i) ^ e i) = t ^ d * ∏ i : σ, x i ^ e i by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_eq_sum, hd]]
  ring
private theorem map_boundary_component {k E σ : Type*} [Field k] [Field E]
    (f : k →+* E) (I : Ideal (MvPolynomial σ k)) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p ∈ I) (hd : p.totalDegree ≤ d) :
    MvPolynomial.map f (homogeneousComponent d p) ∈ boundaryIdeal (I.map (MvPolynomial.map f)) := by
  have he : MvPolynomial.map f (homogeneousComponent d p) =
      homogeneousComponent d (MvPolynomial.map f p) := by
    ext e
    by_cases h : e.degree = d <;>
      simp only [coeff_homogeneousComponent, coeff_map, h, ite_true, ite_false, map_zero]
  refine Ideal.subset_span ⟨MvPolynomial.map f p, d, Ideal.mem_map_of_mem _ hp, ?_, he⟩
  exact (Finset.sup_mono (support_map_subset f p)).trans hd
private theorem boundaryChart_dimension_le_one {k σ : Type*} [Field k] [Finite σ]
    [LinearOrder σ] [WellFoundedGT σ] (I : Ideal (MvPolynomial σ k))
    (hI : (affineHilbertPolynomial I).natDegree ≤ 1) (i : σ) :
    (affineHilbertPolynomial (boundaryChart I i)).natDegree = 0 := by
  rcases eq_or_lt_of_le hI with h | h
  · exact K1_13_5_4_4_2.boundaryChart_dimension I h i
  · apply Nat.eq_zero_of_le_zero
    have hcut : boundaryIdeal I ≤ boundaryChart I i := le_sup_left
    refine (natDegree_affineHilbertPolynomial_le_of_le hcut).trans ?_
    rw [K1_13_5_4_4_2.hilbertPolynomial_boundary]
    omega
private abbrev SlopeClosure (n : ℕ) := AlgebraicClosure (SlopeField n)
private theorem normalize_boundary {n : ℕ} (I : Ideal (ParameterGeometry n))
    {x : Fin n → SlopeClosure n}
    (hx : x ∈ zeroLocus (SlopeClosure n)
      (boundaryIdeal (I.map (MvPolynomial.map (algebraMap FX (SlopeField n))))))
    {i : Fin n} (hi : x i ≠ 0) :
    (fun j => (x i)⁻¹ * x j) ∈ zeroLocus (SlopeClosure n) (boundaryChart I i) := by
  change boundaryChart I i ≤ RingHom.ker (eval₂Hom (algebraMap FX (SlopeClosure n))
    (fun j => (x i)⁻¹ * x j))
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, d, hp, hd, rfl⟩
    have he := hx _ (map_boundary_component (algebraMap FX (SlopeField n)) I hp hd)
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq] at he
    change eval₂ (algebraMap FX (SlopeClosure n)) (fun j => (x i)⁻¹ * x j)
      (homogeneousComponent d p) = 0
    rw [eval₂_scale _ x ((x i)⁻¹) (homogeneousComponent_isHomogeneous _ _), he, mul_zero]
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = MvPolynomial.X i - 1)
    change eval₂ (algebraMap FX (SlopeClosure n)) (fun j => (x i)⁻¹ * x j)
      (MvPolynomial.X i - 1) = 0
    rw [eval₂_sub, eval₂_X, eval₂_one, inv_mul_cancel₀ hi, sub_self]
private theorem chart_coordinate_algebraic {k E σ : Type*} [Field k] [Field E] [Algebra k E]
    [Finite σ] (J : Ideal (MvPolynomial σ k)) (hJ : (affineHilbertPolynomial J).natDegree = 0)
    {x : σ → E} (hx : x ∈ zeroLocus E J) (j : σ) : IsAlgebraic k (x j) := by
  let : Module.Finite k (MvPolynomial σ k ⧸ J) :=
    moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hJ
  let e : (MvPolynomial σ k ⧸ J) →ₐ[k] E := Ideal.Quotient.liftₐ J (aeval x) hx
  have h := (Algebra.IsIntegral.isIntegral (R := k) (Ideal.Quotient.mk J (MvPolynomial.X j))).map e
  change IsIntegral k (aeval x (MvPolynomial.X j)) at h
  rw [aeval_X] at h
  exact h.isAlgebraic
theorem slopeValueReduction {n : ℕ} (I : Ideal (ParameterGeometry n))
    (hI : (affineHilbertPolynomial I).natDegree ≤ 1) :
    ValueReduction (I.map (MvPolynomial.map (algebraMap FX (SlopeField n)))) (slopeForm n) := by
  classical
  have hl : (slopeForm n).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin n) (SlopeField n) 1).sum_mem
      fun j _ => isHomogeneous_C_mul_X (slopeCoeff j) j
  apply K1_13_5_4_4_2.valueReduction_of_geometric (K := SlopeClosure n) _ hl
  intro x hx hz
  funext i
  change x i = 0
  by_contra hi
  let E := SlopeClosure n
  let u (j : Fin n) : E := algebraMap (SlopeField n) E (slopeCoeff j)
  have hu₀ : AlgebraicIndependent FX (@slopeCoeff n) :=
    (algebraicIndependent_X (Fin n) FX).map'
      (f := IsScalarTower.toAlgHom FX (ParameterGeometry n) (SlopeField n))
      (IsFractionRing.injective _ _)
  have hu : AlgebraicIndependent FX u :=
    hu₀.map' (f := IsScalarTower.toAlgHom FX (SlopeField n) E) (algebraMap (SlopeField n) E).injective
  let A := algebraicClosure FX E
  have hlin : LinearIndependent A u := hu.algebraicClosure.linearIndependent
  have hb := normalize_boundary I hx hi
  let b (j : Fin n) : A := ⟨(x i)⁻¹ * x j, mem_algebraicClosure_iff.mpr
    (chart_coordinate_algebraic _ (boundaryChart_dimension_le_one I hI i) hb j)⟩
  have hsum : ∑ j, u j * x j = 0 := by
    simpa only [slopeForm, map_sum, map_mul, aeval_C, aeval_X, u] using hz
  have hs : ∑ j, b j • u j = 0 := by
    change ∑ j, ((x i)⁻¹ * x j) * u j = 0
    simp_rw [mul_assoc, mul_comm (x _) (u _)]
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hzero := (Fintype.linearIndependent_iff.mp hlin b hs) i
  have hbi : (x i)⁻¹ * x i = (0 : E) := congrArg Subtype.val hzero
  rw [inv_mul_cancel₀ hi] at hbi
  exact one_ne_zero hbi
end
end K1_14_2_4_1_5_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5_1
noncomputable section
open K1_14 K1_14_2_4_1 K1_14_2_4_1_5 K1_13_6_3_4 MvPolynomial
open scoped K1_14_2_4_1_5
private def parameterIdeal {n : ℕ} (B : Ideal (ChartBaseRing n)) : Ideal (ParameterGeometry n) :=
  B.comap (parameterInclusion n)
private theorem parameterIdeal_degree {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    (affineHilbertPolynomial (parameterIdeal B)).natDegree ≤
      (affineHilbertPolynomial B).natDegree := by
  let f : ParameterGeometry n →ₐ[FX] ChartBaseRing n := MvPolynomial.rename Sum.inr
  let g : (ParameterGeometry n ⧸ parameterIdeal B) →ₐ[FX] Base B :=
    Ideal.quotientMapₐ B f le_rfl
  exact natDegree_affineHilbertPolynomial_le_of_injective g
    (Ideal.quotientMap_injective (I := B) (f := f.toRingHom))
private abbrev extendedParameterIdeal {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    Ideal (MvPolynomial (Fin n) (SlopeField n)) :=
  (parameterIdeal B).map (MvPolynomial.map (algebraMap FX (SlopeField n)))
private def evalQuotient {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    (MvPolynomial (Fin n) (SlopeField n) ⧸ extendedParameterIdeal B) →ₐ[SlopeField n]
      ExtendedBase B := by
  apply Ideal.Quotient.liftₐ _ (parameterEval B)
  change extendedParameterIdeal B ≤ RingHom.ker (parameterEval B).toRingHom
  apply Ideal.map_le_iff_le_comap.mpr
  intro q hq
  have hq' : parameterInclusion n q ∈ B := hq
  change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) q) = 0
  rw [parameterEval_map B, Ideal.Quotient.eq_zero_iff_mem.mpr hq', map_zero]
private theorem eval_slopeForm {n : ℕ} (B : Ideal (ChartBaseRing n)) :
    evalQuotient B (Ideal.Quotient.mk (extendedParameterIdeal B) (slopeForm n)) =
      genericLinear B := by
  change parameterEval B (slopeForm n) = genericLinear B
  unfold slopeForm genericLinear
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, parameterEval, aeval_C, aeval_X, slopeCoeff]
  exact (Algebra.smul_def (A := ExtendedBase B) _ _).symm
private theorem map_evalQuotient_degree {n : ℕ} (B : Ideal (ChartBaseRing n)) (d : ℕ) :
    (quotientDegreeLE (extendedParameterIdeal B) d).map (evalQuotient B).toLinearMap =
      parameterDegreeLE B d := by
  rw [quotientDegreeLE, ← Submodule.map_comp, parameterDegreeLE]
  congr 1
private theorem powerSpan_le_succ {F A : Type} [Field F] [CommRing A] [Algebra F A]
    (a : A) (W : Submodule F A) (k : ℕ) : powerSpan a W k ≤ powerSpan a W (k + 1) := by
  induction k with
  | zero => exact le_sup_left
  | succ k ih =>
    exact sup_le_sup le_rfl (Submodule.map_mono ih)
private theorem add_mul_mem_powerSpan_succ {F A : Type} [Field F] [CommRing A] [Algebra F A]
    (a : A) (W : Submodule F A) (k : ℕ) {x y : A}
    (hx : x ∈ powerSpan a W k) (hy : y ∈ powerSpan a W k) :
    x + a * y ∈ powerSpan a W (k + 1) := by
  refine Submodule.add_mem _ (powerSpan_le_succ a W k hx) ?_
  change a * y ∈ W ⊔ (powerSpan a W k).map (LinearMap.mulLeft F a)
  exact Submodule.mem_sup.mpr ⟨0, W.zero_mem, a * y, ⟨y, hy, rfl⟩, zero_add _⟩
private theorem map_valueReduction {F A σ : Type} [Field F] [CommRing A] [Algebra F A]
    {I : Ideal (MvPolynomial σ F)} {ℓ : MvPolynomial σ F}
    (φ : (MvPolynomial σ F ⧸ I) →ₐ[F] A) (h : ValueReduction I ℓ) :
    ∃ D : ℕ, ∀ k : ℕ, (quotientDegreeLE I (D + k)).map φ.toLinearMap ≤
      powerSpan (φ (Ideal.Quotient.mk I ℓ)) ((quotientDegreeLE I D).map φ.toLinearMap) k := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, ?_⟩
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hD (D + k) (Nat.le_add_right D k) w hw
    change φ w ∈ _
    rw [hxy, map_add, map_mul]
    exact add_mul_mem_powerSpan_succ _ _ _
      (ih (Submodule.mem_map_of_mem hx)) (ih (Submodule.mem_map_of_mem hy))
theorem proof : K1_14_2_4_1_5.c1 := by
  intro n B _ hdim
  have h := slopeValueReduction (parameterIdeal B) ((parameterIdeal_degree B).trans hdim)
  obtain ⟨D, hD⟩ := map_valueReduction (evalQuotient B) h
  refine ⟨D, fun k => ?_⟩
  simpa only [map_evalQuotient_degree, eval_slopeForm] using hD k
end
end K1_14_2_4_1_5_1
end
section
set_option autoImplicit false
namespace K1_14_2_4_2
noncomputable section
open K1 K1_14 K1_14_2_4 MvPolynomial
open K1_14_6_1 (derivativeAt)
open scoped Polynomial BigOperators
variable {n : ℕ}
private abbrev incl := algebraMap (Polynomial L) FX
theorem eval_center (S : (Polynomial K)) : (S.map seedEmbedding).eval center = atX S := by
  rw [Polynomial.eval_map]
  change S.eval₂ (incl.comp (Polynomial.C.comp (algebraMap K L))) (incl Polynomial.X) =
    incl (S.map (algebraMap K L))
  rw [← Polynomial.hom_eval₂, ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]
theorem factorial_ne_zero {i : ℕ} (hi : i < p) : (i.factorial : FX) ≠ 0 := by
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  induction i with
  | zero => simp
  | succ i ih =>
    have hc : ((i+1 : ℕ) : FX) ≠ 0 := by
      intro h
      exact (not_le_of_gt hi) (Nat.le_of_dvd (Nat.succ_pos i) ((CharP.cast_eq_zero_iff FX p _).mp h))
    simpa only [Nat.factorial_succ, Nat.cast_mul] using mul_ne_zero hc (ih (Nat.lt_of_succ_lt hi))
end
end K1_14_2_4_2
end
section
namespace K1_14_2_6
noncomputable section
open K1_14 K1_14_2 Polynomial
abbrev GenericClosure := AlgebraicClosure SeedField
def toGenericClosure : Seeds →+* GenericClosure :=
  (algebraMap SeedField GenericClosure).comp (algebraMap Seeds SeedField)
def genericSeedPoint (y v : GenericClosure) : Ambient →+* GenericClosure :=
  MvPolynomial.eval₂Hom (algebraMap FX GenericClosure)
    ![algebraMap SeedField GenericClosure (K1_14_2.generic 0),
      algebraMap SeedField GenericClosure (K1_14_2.generic 1), y, v]
def genericJetPoint (a b : GenericClosure) : Ambient →+* GenericClosure :=
  MvPolynomial.eval₂Hom (algebraMap FX GenericClosure)
    ![a, b, algebraMap SeedField GenericClosure (K1_14_2.generic 0),
      algebraMap SeedField GenericClosure (K1_14_2.generic 1)]
def OnSeedFibre (I : Ideal Ambient) (y v : GenericClosure) : Prop :=
  RingHom.ker (genericSeedPoint y v) = I
def SeparableJetFibre (I : Ideal Ambient) : Prop :=
  ∃ a b, RingHom.ker (genericJetPoint a b) = I ∧
    IsSeparable SeedField a ∧ IsSeparable SeedField b
def HasSeedContact (I : Ideal Ambient) (P : Jet) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a + b < m →
    toJet (seedHasse 0 a (seedHasse 1 b P)) ∈ I
def fibreRow (P : Jet) : Polynomial (Polynomial GenericClosure) :=
  P.map (Polynomial.mapRingHom toGenericClosure)
def HasJetContact (P : Jet) (y v : GenericClosure) (m : ℕ) : Prop :=
  ∀ a b : ℕ, a + b < m →
    (hasseDeriv a ((hasseDeriv b (fibreRow P)).eval (C v))).eval y = 0
end
end K1_14_2_6
end
section
namespace K1_14_2_6
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
def c2 : Prop :=
  ∀ (I : Ideal Ambient), SeparableJetFibre I →
    ∀ (P : Jet) (m : ℕ), m < p → HasSeedContact I P m →
    ∀ y v, OnSeedFibre I y v → HasJetContact P y v m
end
end K1_14_2_6
end
section
set_option autoImplicit false
namespace K1_14_2_6_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_6
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev Iterated := MvPolynomial (Fin 2) Seeds
private def chartEquiv (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) : Ambient ≃+* Iterated :=
  ((MvPolynomial.renameEquiv FX e).trans
    (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
private abbrev seedVariables : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  finSumFinEquiv.symm.trans (Equiv.sumComm (Fin 2) (Fin 2))
private abbrev jetVariables : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (finSumFinEquiv (m := 2) (n := 2)).symm
private theorem chartMap (e : Fin 4 ≃ Fin 2 ⊕ Fin 2) :
    (algebraMap Iterated FibreRing).comp (chartEquiv e).toRingHom =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (generic i)) ∘ e) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [chartEquiv]
    rfl
  · intro i
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Function.comp_apply]
    change algebraMap Iterated FibreRing
      (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
        (MvPolynomial.renameEquiv FX e (MvPolynomial.X i))) = _
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, MvPolynomial.algebraMap_def]
    cases e i <;> simp [generic]
theorem seedMap : mapGenericSeed =
    (algebraMap Iterated FibreRing).comp (chartEquiv seedVariables).toRingHom := by
  rw [chartMap]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [mapGenericSeed, MvPolynomial.eval₂Hom_C]
  · intro i
    simp only [mapGenericSeed, MvPolynomial.eval₂Hom_X', Function.comp_apply]
    fin_cases i <;> rfl
theorem jetMap : mapGenericJets =
    (algebraMap Iterated FibreRing).comp (chartEquiv jetVariables).toRingHom := by
  rw [chartMap]
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [mapGenericJets, MvPolynomial.eval₂Hom_C]
  · intro i
    simp only [mapGenericJets, MvPolynomial.eval₂Hom_X', Function.comp_apply]
    fin_cases i <;> rfl
private theorem separable_of_small_rank (E : Type) [Field E] [Algebra SeedField E]
    [Module.Finite SeedField E] (hsize : Module.finrank SeedField E < p) (x : E) :
    IsSeparable SeedField x := by
  let : CharP SeedField p := charP_of_injective_ringHom
    ((algebraMap FX SeedField).comp seedEmbedding).injective p
  have hx : IsIntegral SeedField x := Algebra.IsIntegral.isIntegral x
  let f := minpoly SeedField x
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hx
  have hlt : f.natDegree < p := (minpoly.natDegree_le x).trans_lt hsize
  have hcast : (f.natDegree : SeedField) ≠ 0 := by
    intro h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff SeedField p _).mp h))
  change f.Separable
  apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hx)).2
  intro hzero
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  apply hcast
  have hcoeff := congrArg (fun q : Polynomial SeedField => q.coeff n) hzero
  change f.derivative.coeff n = (0 : Polynomial SeedField).coeff n at hcoeff
  have hmonic : f.coeff f.natDegree = 1 := (minpoly.monic hx).leadingCoeff
  rw [hn] at hmonic
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ,
    ← hn, hmonic, one_mul] at hcoeff
  exact hcoeff
theorem fibreHom (g : Ambient →+* FibreRing) (e : Ambient ≃+* Iterated)
    (hg : g = (algebraMap Iterated FibreRing).comp e.toRingHom)
    (I : Ideal Ambient) (hI : I.IsPrime) [Module.Finite SeedField (FibreRing ⧸ I.map g)]
    (hpos : 0 < Module.finrank SeedField (FibreRing ⧸ I.map g))
    (hsize : Module.finrank SeedField (FibreRing ⧸ I.map g) < p) :
    ∃ f : FibreRing →ₐ[SeedField] GenericClosure,
      RingHom.ker (f.toRingHom.comp g) = I ∧ ∀ x, IsSeparable SeedField (f x) := by
  let S : Submonoid Iterated := (nonZeroDivisors Seeds).map MvPolynomial.C
  let J : Ideal FibreRing := I.map g
  let I' : Ideal Iterated := I.map e.toRingHom
  have hJ : J = I'.map (algebraMap Iterated FibreRing) := by
    rw [Ideal.map_map, ← hg]
  have hI' : I'.IsPrime := by
    change (I.map (e : Ambient →+* Iterated)).IsPrime
    rw [Ideal.map_comap_of_equiv e]
    exact hI.comap _
  have hproper : J ≠ ⊤ := by
    intro ht
    let : Subsingleton (FibreRing ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr ht
    exact hpos.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (FibreRing ⧸ J))
  have hd : Disjoint (S : Set Iterated) (I' : Set Iterated) :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint S FibreRing I').mp (hJ ▸ hproper)
  have hcontract : (I'.map (algebraMap Iterated FibreRing)).comap
      (algebraMap Iterated FibreRing) = I' :=
    IsLocalization.under_map_of_isPrime_disjoint S FibreRing hI' hd
  let : J.IsPrime := hJ ▸ IsLocalization.isPrime_of_isPrime_disjoint S FibreRing I' hI' hd
  let : Field (FibreRing ⧸ J) := fieldOfFiniteDimensional SeedField _
  let : Module.IsTorsionFree SeedField (FibreRing ⧸ J) :=
    DivisionSemiring.to_moduleIsTorsionFree
  let emb : (FibreRing ⧸ J) →ₐ[SeedField] GenericClosure := IsAlgClosed.lift
  refine ⟨emb.comp (Ideal.Quotient.mkₐ SeedField J), ?_, ?_⟩
  · change RingHom.ker (emb.toRingHom.comp ((Ideal.Quotient.mk J).comp g)) = I
    rw [RingHom.ker_comp_of_injective _ emb.injective, ← RingHom.comap_ker, Ideal.mk_ker,
      hg, ← Ideal.comap_comap, hJ, hcontract]
    exact Ideal.comap_map_of_bijective _ e.bijective
  · intro x
    exact (separable_of_small_rank (FibreRing ⧸ J) hsize (Ideal.Quotient.mk J x)).map
      emb emb.injective
theorem seedPoint (f : FibreRing →ₐ[SeedField] GenericClosure) :
    genericSeedPoint (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) =
      f.toRingHom.comp mapGenericSeed := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [genericSeedPoint, mapGenericSeed, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    change algebraMap FX GenericClosure c =
      f (algebraMap SeedField FibreRing (algebraMap FX SeedField c))
    rw [f.commutes, ← IsScalarTower.algebraMap_apply FX SeedField GenericClosure]
  · intro i
    fin_cases i <;> simp [genericSeedPoint, mapGenericSeed, ← MvPolynomial.algebraMap_eq]
theorem jetPoint (f : FibreRing →ₐ[SeedField] GenericClosure) :
    genericJetPoint (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) =
      f.toRingHom.comp mapGenericJets := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [genericJetPoint, mapGenericJets, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    change algebraMap FX GenericClosure c =
      f (algebraMap SeedField FibreRing (algebraMap FX SeedField c))
    rw [f.commutes, ← IsScalarTower.algebraMap_apply FX SeedField GenericClosure]
  · intro i
    fin_cases i <;> simp [genericJetPoint, mapGenericJets, ← MvPolynomial.algebraMap_eq]
end
end K1_14_2_6_1
end
section
namespace K1_14_2_6_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_6
open scoped BigOperators nonZeroDivisors
private abbrev Dual := TrivSqZeroExt GenericClosure GenericClosure
private def basePoint (j : Fin 2) : Seeds →+* Dual :=
  MvPolynomial.eval₂Hom
    ((TrivSqZeroExt.inlHom GenericClosure GenericClosure).comp (algebraMap FX GenericClosure))
    (fun i => ⟨algebraMap SeedField GenericClosure (generic i), if i = j then 1 else 0⟩)
private abbrev residue : Dual →+* GenericClosure :=
  (TrivSqZeroExt.fstHom GenericClosure GenericClosure GenericClosure).toRingHom
private theorem basePoint_C (j : Fin 2) (x : FX) :
    basePoint j (MvPolynomial.C x) = TrivSqZeroExt.inl (algebraMap FX GenericClosure x) :=
  MvPolynomial.eval₂Hom_C _ _ _
private theorem basePoint_X (i j : Fin 2) :
    basePoint j (MvPolynomial.X i) =
      ⟨algebraMap SeedField GenericClosure (generic i), if i = j then 1 else 0⟩ :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem residue_basePoint (j : Fin 2) :
    residue.comp (basePoint j) = toGenericClosure := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [RingHom.comp_apply, basePoint_C]
    change algebraMap FX GenericClosure x =
      algebraMap SeedField GenericClosure (algebraMap Seeds SeedField (algebraMap FX Seeds x))
    exact (IsScalarTower.algebraMap_apply FX Seeds GenericClosure x).trans
      (IsScalarTower.algebraMap_apply Seeds SeedField GenericClosure _)
  · intro i
    rw [RingHom.comp_apply, basePoint_X]
    rfl
private theorem basePoint_units (j : Fin 2) (s : Seeds⁰) : IsUnit (basePoint j s) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply isUnit_iff_ne_zero.mpr
  change residue (basePoint j s) ≠ 0
  rw [← RingHom.comp_apply, residue_basePoint]
  have hi : Function.Injective toGenericClosure :=
    (algebraMap SeedField GenericClosure).injective.comp (IsFractionRing.injective Seeds SeedField)
  intro hz
  exact nonZeroDivisors.ne_zero s.property (hi (hz.trans (map_zero toGenericClosure).symm))
private def baseLift (j : Fin 2) : SeedField →+* Dual :=
  IsLocalization.lift (basePoint_units j)
private theorem residue_baseLift (j : Fin 2) :
    residue.comp (baseLift j) = algebraMap SeedField GenericClosure := by
  apply IsLocalization.ringHom_ext Seeds⁰
  apply RingHom.ext
  intro s
  simp only [RingHom.comp_apply, baseLift, IsLocalization.lift_eq]
  change residue (basePoint j s) = toGenericClosure s
  exact DFunLike.congr_fun (residue_basePoint j) s
private theorem baseLift_C (j : Fin 2) (x : FX) :
    baseLift j (algebraMap FX SeedField x) =
      TrivSqZeroExt.inl (algebraMap FX GenericClosure x) := by
  rw [IsScalarTower.algebraMap_apply FX Seeds SeedField, baseLift, IsLocalization.lift_eq]
  exact basePoint_C j x
private theorem baseLift_generic (i j : Fin 2) :
    baseLift j (generic i) =
      ⟨algebraMap SeedField GenericClosure (generic i), if i = j then 1 else 0⟩ := by
  rw [show baseLift j (generic i) = basePoint j (MvPolynomial.X i) from
    IsLocalization.lift_eq (basePoint_units j) _]
  exact basePoint_X i j
private theorem liftPoint (a b : GenericClosure)
    (ha : IsSeparable SeedField a) (hb : IsSeparable SeedField b) (j : Fin 2) :
    ∃ e : Ambient →+* Dual, residue.comp e = genericJetPoint a b ∧
      (∀ x, e (MvPolynomial.C x) = TrivSqZeroExt.inl (algebraMap FX GenericClosure x)) ∧
      (e (MvPolynomial.X 2)).snd = (if j = 0 then 1 else 0) ∧
      (e (MvPolynomial.X 3)).snd = (if j = 1 then 1 else 0) ∧
      RingHom.ker (genericJetPoint a b) ≤ RingHom.ker e := by
  let E := separableClosure SeedField GenericClosure
  let a' : E := ⟨a, ha⟩
  let b' : E := ⟨b, hb⟩
  let : Algebra SeedField Dual := (baseLift j).toAlgebra
  let red : Dual →ₐ[SeedField] GenericClosure :=
    { residue with commutes' := fun x => DFunLike.congr_fun (residue_baseLift j) x }
  have hred : Function.Surjective red := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hnil : IsNilpotent (RingHom.ker red.toRingHom) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq GenericClosure GenericClosure⟩
  let : Algebra.FormallyEtale SeedField E := Algebra.FormallyEtale.of_isSeparable _ _
  let ext : E →ₐ[SeedField] Dual :=
    Algebra.FormallySmooth.liftOfSurjective E.val red hred hnil
  have hext (x : E) : residue (ext x) = E.val x :=
    Algebra.FormallySmooth.liftOfSurjective_apply E.val red hred hnil x
  let point : Ambient →+* E :=
    MvPolynomial.eval₂Hom (algebraMap FX E)
      ![a', b', algebraMap SeedField E (K1_14_2.generic 0), algebraMap SeedField E (K1_14_2.generic 1)]
  have hpoint : E.val.toRingHom.comp point = genericJetPoint a b := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [point, genericJetPoint]
    · intro i
      fin_cases i <;> simp [point, genericJetPoint, a', b']
  refine ⟨ext.toRingHom.comp point, ?_, ?_, ?_, ?_, ?_⟩
  · apply RingHom.ext
    intro Q
    exact (hext (point Q)).trans (DFunLike.congr_fun hpoint Q)
  · intro x
    change ext (point (MvPolynomial.C x)) = _
    rw [show point (MvPolynomial.C x) = algebraMap FX E x from MvPolynomial.eval₂Hom_C ..,
      IsScalarTower.algebraMap_apply FX SeedField E, AlgHom.commutes]
    exact baseLift_C j x
  · change (ext (point (MvPolynomial.X 2))).snd = _
    rw [show point (MvPolynomial.X 2) = algebraMap SeedField E (K1_14_2.generic 0) by simp [point],
      AlgHom.commutes]
    change (baseLift j (K1_14_2.generic 0)).snd = _
    rw [baseLift_generic]
    simp [eq_comm]
  · change (ext (point (MvPolynomial.X 3))).snd = _
    rw [show point (MvPolynomial.X 3) = algebraMap SeedField E (K1_14_2.generic 1) by simp [point],
      AlgHom.commutes]
    change (baseLift j (K1_14_2.generic 1)).snd = _
    rw [baseLift_generic]
    simp [eq_comm]
  · intro Q hQ
    rw [RingHom.mem_ker] at hQ ⊢
    have hp : E.val (point Q) = 0 := (DFunLike.congr_fun hpoint Q).trans hQ
    change ext (point Q) = 0
    rw [E.val.injective (hp.trans (map_zero E.val).symm), map_zero]
private theorem chain (e : Ambient →+* Dual) (g : Ambient →+* GenericClosure)
    (hg : residue.comp e = g)
    (hc : ∀ x, e (MvPolynomial.C x) = TrivSqZeroExt.inl (algebraMap FX GenericClosure x))
    (Q : Ambient) :
    (e Q).snd = ∑ i : Fin 4, g (MvPolynomial.pderiv i Q) * (e (MvPolynomial.X i)).snd := by
  have hf (P : Ambient) : (e P).fst = g P := DFunLike.congr_fun hg P
  induction Q using MvPolynomial.induction_on with
  | C x => simp [hc]
  | add P Q hP hQ => simp [hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P j hP =>
      simp only [map_mul, TrivSqZeroExt.snd_mul, hf, hP, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, MvPolynomial.pderiv_mul,
        map_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      have hs : (∑ i : Fin 4,
          g (MvPolynomial.pderiv i (MvPolynomial.X j)) * (e (MvPolynomial.X i)).snd) =
          (e (MvPolynomial.X j)).snd := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [MvPolynomial.pderiv_X_of_ne hij.symm]
        · simp
      rw [hs]
      rw [add_comm]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
theorem tangentStep {I : Ideal Ambient} (hI : SeparableJetFibre I)
    {Q : Ambient} (hQ : Q ∈ I) (h0 : MvPolynomial.pderiv 0 Q ∈ I)
    (h1 : MvPolynomial.pderiv 1 Q ∈ I) :
    MvPolynomial.pderiv 2 Q ∈ I ∧ MvPolynomial.pderiv 3 Q ∈ I := by
  obtain ⟨a, b, hker, ha, hb⟩ := hI
  subst I
  let g := genericJetPoint a b
  have hzero (j : Fin 2) :
      (if j = 0 then g (MvPolynomial.pderiv 2 Q) else 0) +
        (if j = 1 then g (MvPolynomial.pderiv 3 Q) else 0) = 0 := by
    obtain ⟨e, he, hC, h2, h3, hker⟩ := liftPoint a b ha hb j
    have key := chain e g he hC Q
    rw [RingHom.mem_ker.mp (hker hQ)] at key
    rw [Fin.sum_univ_four] at key
    rw [RingHom.mem_ker.mp h0, RingHom.mem_ker.mp h1, h2, h3] at key
    fin_cases j <;> simpa using key.symm
  exact ⟨RingHom.mem_ker.mpr (by simpa using hzero 0),
    RingHom.mem_ker.mpr (by simpa using hzero 1)⟩
end
end K1_14_2_6_2
end
section
namespace K1_14_2_6_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_6 Polynomial
abbrev coordDeriv (i : Fin 4) : Ambient → Ambient := MvPolynomial.pderiv i
private theorem derivative_eval {R : Type*} [CommRing R]
    (f : Ambient →+* (Polynomial R)) (i : Fin 4)
    (hC : ∀ x, derivative (f (MvPolynomial.C x)) = 0)
    (hX : ∀ j, derivative (f (MvPolynomial.X j)) = f (coordDeriv i (MvPolynomial.X j))) :
    Function.Semiconj f (coordDeriv i) derivative := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C x => simp [coordDeriv, hC]
  | add P Q hP hQ =>
    simpa only [coordDeriv, map_add, derivative_add] using congrArg₂ (· + ·) hP hQ
  | mul_X P j hP =>
    simp only [coordDeriv, MvPolynomial.pderiv_mul, map_add, map_mul, derivative_mul, hP, hX]
def seedIndex (i : Fin 2) : Fin 4 := Fin.castLE (by decide) i
private def translation (i : Fin 4) : Ambient →+* (Polynomial Ambient) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun j => C (MvPolynomial.X j : Ambient) + if j = i then Polynomial.X (R := Ambient) else 0)
private theorem translation_zero (i : Fin 4) (Q : Ambient) :
    (translation i Q).coeff 0 = Q := by
  have h : (evalRingHom (0 : Ambient)).comp (translation i) = RingHom.id Ambient := by
    apply MvPolynomial.ringHom_ext
    · simp [translation]
    · intro j
      by_cases hj : j = i <;> simp [translation, hj]
  rw [coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun h Q
private theorem translation_derivative (i : Fin 4) :
    Function.Semiconj (translation i) (coordDeriv i) derivative := by
  apply derivative_eval
  · simp [translation]
  · intro j
    by_cases h : j = i <;> simp [translation, coordDeriv, h]
private def seedIncl : Seeds →+* Ambient := rootIncl.comp rootSeeds
private theorem rootIncl_X (k : Fin 3) :
    rootIncl (MvPolynomial.X k) = MvPolynomial.X (Fin.castLE (by decide) k) := by
  simp [rootIncl]
private theorem toJet_sum (P : Jet) :
    toJet P = P.sum fun j g =>
      (g.sum fun k c => seedIncl c * MvPolynomial.X 2 ^ k) * MvPolynomial.X 3 ^ j := by
  simp only [toJet, toRoot, coe_eval₂RingHom, eval₂_eq_sum, RingHom.comp_apply,
    Polynomial.sum, map_sum, map_mul, map_pow, seedIncl, rootIncl_X]
  rfl
private theorem translation_seed (i : Fin 2) (c : Seeds) :
    translation (seedIndex i) (seedIncl c) = (translateSeed i c).map seedIncl := by
  have h : (translation (seedIndex i)).comp seedIncl =
      (mapRingHom seedIncl).comp (translateSeed i) := by
    apply MvPolynomial.ringHom_ext
    · simp [translation, translateSeed, seedIncl, rootIncl, rootSeeds]
    · intro j
      fin_cases i <;> fin_cases j <;>
        simp [translation, translateSeed, seedIncl, rootIncl, rootSeeds, seedIndex]
  exact DFunLike.congr_fun h c
private theorem translation_toJet (i : Fin 2) (r : ℕ) (P : Jet) :
    (translation (seedIndex i) (toJet P)).coeff r = toJet (seedHasse i r P) := by
  have hY : translation (seedIndex i) (MvPolynomial.X 2) = C (MvPolynomial.X 2) := by
    fin_cases i <;> simp [translation, seedIndex]
  have hV : translation (seedIndex i) (MvPolynomial.X 3) = C (MvPolynomial.X 3) := by
    fin_cases i <;> simp [translation, seedIndex]
  have hYpow (k : ℕ) :
      translation (seedIndex i) (MvPolynomial.X 2 ^ k) = C (MvPolynomial.X 2 ^ k) := by
    rw [map_pow, hY, ← C_pow]
  have hVpow (j : ℕ) :
      translation (seedIndex i) (MvPolynomial.X 3 ^ j) = C (MvPolynomial.X 3 ^ j) := by
    rw [map_pow, hV, ← C_pow]
  have hm (j k : ℕ) (c : Seeds) :
      toJet (monomial j (monomial k c)) = seedIncl c * MvPolynomial.X 2 ^ k *
        MvPolynomial.X 3 ^ j := by
    simp [toJet, toRoot, eval₂_monomial, seedIncl, rootIncl_X]
  conv_lhs => rw [toJet_sum]
  simp only [seedHasse, Polynomial.sum, map_sum, map_mul, hm, hYpow, hVpow,
    finsetSum_coeff, coeff_mul_C, translation_seed, coeff_map, Finset.sum_mul]
theorem seed_iter (i : Fin 2) (r : ℕ) (P : Jet) :
    (coordDeriv (seedIndex i))^[r] (toJet P) = r.factorial • toJet (seedHasse i r P) := by
  have h := (translation_derivative (seedIndex i)).iterate_right r (toJet P)
  have hc := congrArg (fun Q : (Polynomial Ambient) => Q.coeff 0) h
  simpa only [translation_zero, coeff_iterate_derivative, Nat.zero_add,
    Nat.descFactorial_self, translation_toJet] using hc
private def yFibre (v : GenericClosure) : Ambient →+* (Polynomial GenericClosure) :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap FX GenericClosure))
    ![C (algebraMap SeedField GenericClosure (K1_14_2.generic 0)),
      C (algebraMap SeedField GenericClosure (K1_14_2.generic 1)), Polynomial.X, C v]
private def vFibre : Ambient →+* Polynomial (Polynomial GenericClosure) :=
  MvPolynomial.eval₂Hom (C.comp (C.comp (algebraMap FX GenericClosure)))
    ![C (C (algebraMap SeedField GenericClosure (K1_14_2.generic 0))),
      C (C (algebraMap SeedField GenericClosure (K1_14_2.generic 1))), C (Polynomial.X (R := GenericClosure)), Polynomial.X]
private theorem yFibre_derivative (v : GenericClosure) :
    Function.Semiconj (yFibre v) (coordDeriv 2) derivative := by
  apply derivative_eval
  · simp [yFibre]
  · intro j
    fin_cases j <;> simp [yFibre, coordDeriv, MvPolynomial.pderiv_X]
private theorem vFibre_derivative :
    Function.Semiconj vFibre (coordDeriv 3) derivative := by
  apply derivative_eval
  · simp [vFibre]
  · intro j
    fin_cases j <;> simp [vFibre, coordDeriv, MvPolynomial.pderiv_X]
private theorem eval_yFibre (y v : GenericClosure) :
    (evalRingHom y).comp (yFibre v) = genericSeedPoint y v := by
  apply MvPolynomial.ringHom_ext
  · simp [yFibre, genericSeedPoint]
  · intro j
    fin_cases j <;> simp [yFibre, genericSeedPoint]
private theorem eval_vFibre (v : GenericClosure) :
    (evalRingHom (C v)).comp vFibre = yFibre v := by
  apply MvPolynomial.ringHom_ext
  · simp [yFibre, vFibre]
  · intro j
    fin_cases j <;> simp [yFibre, vFibre]
private theorem vFibre_toJet (P : Jet) : vFibre (toJet P) = fibreRow P := by
  have hs : vFibre.comp seedIncl = C.comp (C.comp toGenericClosure) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [vFibre, seedIncl, rootIncl, rootSeeds, toGenericClosure,
        ← IsScalarTower.algebraMap_apply]
      exact IsScalarTower.algebraMap_apply FX Seeds GenericClosure x
    · intro j
      fin_cases j <;> simp [vFibre, seedIncl, rootIncl, rootSeeds, toGenericClosure, generic]
  have hy : vFibre.comp (rootIncl.comp toRoot) = C.comp (mapRingHom toGenericClosure) := by
    apply Polynomial.ringHom_ext
    · intro c
      change vFibre (rootIncl (toRoot (C c))) = _
      simpa [toRoot, seedIncl] using DFunLike.congr_fun hs c
    · simp [toRoot, vFibre, rootIncl_X]
  change vFibre (P.eval₂ (rootIncl.comp toRoot) (MvPolynomial.X 3)) = _
  rw [Polynomial.hom_eval₂, hy, show vFibre (MvPolynomial.X 3) = Polynomial.X by simp [vFibre]]
  rfl
theorem eval_jet_iter (P : Jet) (a b : ℕ) (y v : GenericClosure) :
    genericSeedPoint y v ((coordDeriv 2)^[a] ((coordDeriv 3)^[b] (toJet P))) =
      a.factorial • b.factorial •
        (hasseDeriv a ((hasseDeriv b (fibreRow P)).eval (C v))).eval y := by
  rw [← eval_yFibre, RingHom.comp_apply,
    (yFibre_derivative v).iterate_right a,
    ← eval_vFibre, RingHom.comp_apply,
    vFibre_derivative.iterate_right b, vFibre_toJet]
  rw [← factorial_smul_hasseDeriv, ← factorial_smul_hasseDeriv]
  simp only [LinearMap.coe_smul, Pi.smul_apply, map_nsmul, coe_evalRingHom]
  exact smul_comm _ _ _
end
end K1_14_2_6_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
namespace K1_14_3R_1
noncomputable section
open K1_14 K1_14_3 K1_14_2 Polynomial
local notation "SF" => K1_14_3.SeedField
def jetCoordinates : Seeds ≃+* JetPlane :=
  ((MvPolynomial.renameEquiv FX (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv FX 1)).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingEquiv)
private theorem jetCoordinates_C (x : FX) :
    jetCoordinates (MvPolynomial.C x) = C (C x) := by
  change (MvPolynomial.finSuccEquiv FX 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.C x))).map
      (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom = _
  simp [MvPolynomial.finSuccEquiv_apply]
private theorem jetCoordinates_X0 :
    jetCoordinates (MvPolynomial.X 0) = C (Polynomial.X (R := FX)) := by
  change (MvPolynomial.finSuccEquiv FX 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0))).map
      (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom = _
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
  simp
private theorem jetCoordinates_X1 :
    jetCoordinates (MvPolynomial.X 1) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv FX 1
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1))).map
      (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom = _
  rw [MvPolynomial.rename_X, Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero, map_X]
def fractionCoordinates : JetField ≃+* SF :=
  IsFractionRing.ringEquivOfRingEquiv (A := JetPlane) (K := JetField)
    (B := Seeds) (L := SF) jetCoordinates.symm
private abbrev toJetField := algebraMap JetPlane JetField
private abbrev toSeedField : Seeds →+* SF := algebraMap Seeds SF
private theorem fractionCoordinates_apply (x : JetPlane) :
    fractionCoordinates (toJetField x) = toSeedField (jetCoordinates.symm x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := JetPlane) (K := JetField)
    (B := Seeds) (L := SF) jetCoordinates.symm x
set_option backward.isDefEq.respectTransparency true
private theorem jet_hom_ext {T : Type*} [CommSemiring T] {g h : Jet →+* T}
    (hc : ∀ x : FX, g (C (C (MvPolynomial.C x))) = h (C (C (MvPolynomial.C x))))
    (hs : ∀ i : Fin 2, g (C (C (MvPolynomial.X i))) = h (C (C (MvPolynomial.X i))))
    (hy : g (C (Polynomial.X (R := Seeds))) = h (C (Polynomial.X (R := Seeds))))
    (hv : g Polynomial.X = h Polynomial.X) : g = h := by
  apply Polynomial.ringHom_ext' _ hv
  apply Polynomial.ringHom_ext' _ hy
  exact MvPolynomial.ringHom_ext (fun x => hc x) (fun i => hs i)
@[simp] theorem toJet_C (x : FX) :
    toJet (C (C (MvPolynomial.C x))) = MvPolynomial.C x := by
  simp [toJet, toRoot, rootIncl, rootSeeds]
@[simp] theorem toJet_seed (i : Fin 2) :
    toJet (C (C (MvPolynomial.X i))) = MvPolynomial.X (Fin.castLE (by decide) i) := by
  fin_cases i <;> simp [toJet, toRoot, rootIncl, rootSeeds]
@[simp] theorem toJet_y :
    toJet (C (Polynomial.X (R := Seeds))) = MvPolynomial.X 2 := by
  simp [toJet, toRoot, rootIncl]
@[simp] theorem toJet_v :
    toJet (Polynomial.X (R := Equation)) = MvPolynomial.X 3 := by
  simp [toJet]
private theorem toJet_surjective : Function.Surjective toJet := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C x => exact ⟨C (C (MvPolynomial.C x)), toJet_C x⟩
  | add P Q hP hQ =>
    obtain ⟨P', rfl⟩ := hP
    obtain ⟨Q', rfl⟩ := hQ
    exact ⟨P' + Q', map_add _ _ _⟩
  | mul_X P i hP =>
    obtain ⟨P', rfl⟩ := hP
    have hX : ∃ j, toJet j = MvPolynomial.X i := by
      fin_cases i
      · exact ⟨_, toJet_seed 0⟩
      · exact ⟨_, toJet_seed 1⟩
      · exact ⟨_, toJet_y⟩
      · exact ⟨_, toJet_v⟩
    obtain ⟨j, hj⟩ := hX
    exact ⟨P' * j, by rw [map_mul, hj]⟩
theorem seedGeneric_C (x : FX) :
    seedGeneric (MvPolynomial.C x) = algebraMap FX SeedClosure x := by
  change algebraMap SF SeedClosure (algebraMap Seeds SF (algebraMap FX Seeds x)) = _
  rw [← IsScalarTower.algebraMap_apply Seeds SF SeedClosure,
    ← IsScalarTower.algebraMap_apply FX Seeds SeedClosure]
theorem seed_chart (y v : SeedClosure) :
    (K1_14_2_6.genericSeedPoint y v).comp toJet = seedFibreEval y v := by
  apply jet_hom_ext
  · intro x
    simp [K1_14_2_6.genericSeedPoint, seedFibreEval, seedGeneric_C]
  · intro i
    fin_cases i <;>
      simp [K1_14_2_6.genericSeedPoint, seedFibreEval, seedGeneric, K1_14_2.generic]
  · simp [K1_14_2_6.genericSeedPoint, seedFibreEval]
  · simp [K1_14_2_6.genericSeedPoint, seedFibreEval]
theorem seed_chart_ker {q : Surface} {y v : SeedClosure} (h : OnSeedFibre q y v) :
    (RingHom.ker (K1_14_2_6.genericSeedPoint y v)).comap toJet = q.asIdeal := by
  rw [RingHom.comap_ker, seed_chart, h]
theorem generic_C (x : FX) : jetCoordinates.symm (C (C x)) = MvPolynomial.C x :=
  jetCoordinates.symm_apply_eq.mpr (jetCoordinates_C x).symm
theorem generic_Y : jetCoordinates.symm (C (Polynomial.X (R := FX))) = MvPolynomial.X 0 :=
  jetCoordinates.symm_apply_eq.mpr jetCoordinates_X0.symm
theorem generic_V : jetCoordinates.symm (Polynomial.X (R := Polynomial FX)) =
    MvPolynomial.X 1 :=
  jetCoordinates.symm_apply_eq.mpr jetCoordinates_X1.symm
theorem jet_chart {q : Surface} (h : Parent q) {y v : SeedClosure}
    (hyv : OnSeedFibre q y v) :
    K1_14_2_6.SeparableJetFibre (RingHom.ker (K1_14_2_6.genericSeedPoint y v)) := by
  obtain ⟨g, hg, hker, hsep⟩ := h.jet_side
  let : Algebra JetField SF := fractionCoordinates.toRingHom.toAlgebra
  let l : JetClosure →ₐ[JetField] SeedClosure :=
    IsAlgClosed.lift (R := JetField) (S := JetClosure) (M := SeedClosure)
  let a (i : Fin 2) := l (g (C (C (MvPolynomial.X i))))
  have hmap (x : JetPlane) :
      l (g (fixedEmbedding x)) = seedGeneric (jetCoordinates.symm x) := by
    rw [show g (fixedEmbedding x) = jetGeneric x from DFunLike.congr_fun hg x]
    change l (algebraMap JetField JetClosure (toJetField x)) = _
    rw [l.commutes, IsScalarTower.algebraMap_apply JetField SF SeedClosure]
    change algebraMap SF SeedClosure (fractionCoordinates (toJetField x)) = _
    exact congrArg (algebraMap SF SeedClosure) (fractionCoordinates_apply x)
  have hchart : (K1_14_2_6.genericJetPoint (a 0) (a 1)).comp toJet =
      l.toRingHom.comp g := by
    apply jet_hom_ext
    · intro x
      simpa [K1_14_2_6.genericJetPoint, fixedEmbedding, generic_C, seedGeneric_C] using
        (hmap (C (C x))).symm
    · intro i
      fin_cases i <;> simp [K1_14_2_6.genericJetPoint, a]
    · simpa [K1_14_2_6.genericJetPoint, fixedEmbedding, generic_Y,
        seedGeneric, K1_14_2.generic] using
        (hmap (C (Polynomial.X (R := FX)))).symm
    · simpa [K1_14_2_6.genericJetPoint, fixedEmbedding, generic_V,
        seedGeneric, K1_14_2.generic] using
        (hmap (Polynomial.X (R := Polynomial FX))).symm
  have hsep' (x : JetClosure) (hx : IsSeparable JetField x) : IsSeparable SF (l x) := by
    have hx' : (minpoly JetField x).Separable := hx
    apply (hx'.map (f := fractionCoordinates.toRingHom)).of_dvd
    apply minpoly.dvd
    rw [aeval_def, Polynomial.eval₂_map]
    change (minpoly JetField x).eval₂
      ((algebraMap SF SeedClosure).comp (algebraMap JetField SF)) (l x) = 0
    rw [← IsScalarTower.algebraMap_eq JetField SF SeedClosure, ← aeval_def,
      aeval_algHom_apply l, minpoly.aeval, map_zero]
  refine ⟨a 0, a 1, ?_, hsep' _ (hsep 0), hsep' _ (hsep 1)⟩
  have hc : (RingHom.ker (K1_14_2_6.genericJetPoint (a 0) (a 1))).comap toJet =
      (RingHom.ker (K1_14_2_6.genericSeedPoint y v)).comap toJet := by
    rw [seed_chart_ker hyv, RingHom.comap_ker, hchart, RingHom.ker_comp_of_injective _ l.injective,
      hker]
  ext Q
  obtain ⟨P, rfl⟩ := toJet_surjective Q
  exact Iff.of_eq (congrArg (fun I : Ideal Jet => P ∈ I) hc)
end
end K1_14_3R_1
end
section
namespace K1_14_2_6_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_6
private theorem partial_commute (i j : Fin 4) : Function.Commute (coordDeriv i) (coordDeriv j) := by
  intro Q
  by_cases hij : i = j
  · subst j
    rfl
  apply MvPolynomial.ext
  intro d
  simp only [coordDeriv, MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply,
    ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero]
  rw [add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
  ring
private def mixed (P : Jet) (a b c d : ℕ) : Ambient :=
  (coordDeriv 2)^[c] ((coordDeriv 3)^[d] ((coordDeriv 0)^[a] ((coordDeriv 1)^[b] (toJet P))))
private theorem mixed_seed0 (P : Jet) (a b c d : ℕ) :
    coordDeriv 0 (mixed P a b c d) = mixed P (a+1) b c d := by
  unfold mixed
  rw [((partial_commute 0 2).iterate_right c).eq, ((partial_commute 0 3).iterate_right d).eq,
    Function.iterate_succ_apply']
private theorem mixed_seed1 (P : Jet) (a b c d : ℕ) :
    coordDeriv 1 (mixed P a b c d) = mixed P a (b+1) c d := by
  unfold mixed
  rw [((partial_commute 1 2).iterate_right c).eq, ((partial_commute 1 3).iterate_right d).eq,
    ((partial_commute 1 0).iterate_right a).eq, Function.iterate_succ_apply']
private theorem mixed_jet3 (P : Jet) (a b c d : ℕ) :
    coordDeriv 3 (mixed P a b c d) = mixed P a b c (d+1) := by
  unfold mixed
  rw [((partial_commute 3 2).iterate_right c).eq, Function.iterate_succ_apply']
private theorem mixed_base (P : Jet) (a b : ℕ) :
    mixed P a b 0 0 = b.factorial • a.factorial • toJet (seedHasse 0 a (seedHasse 1 b P)) := by
  have hcomm : Function.Commute (fun Q : Ambient => b.factorial • Q) (coordDeriv 0) :=
    fun Q => (map_nsmul (MvPolynomial.pderiv (R := FX) (0 : Fin 4)) b.factorial Q).symm
  have h0 (Q : Jet) :
      (coordDeriv 0)^[a] (toJet Q) = a.factorial • toJet (seedHasse 0 a Q) := seed_iter 0 a Q
  have h1 :
      (coordDeriv 1)^[b] (toJet P) = b.factorial • toJet (seedHasse 1 b P) := seed_iter 1 b P
  simp only [mixed, Function.iterate_zero_apply, h1, ← (hcomm.iterate_right a).eq, h0]
private theorem mixed_contact {I : Ideal Ambient} (hI : SeparableJetFibre I)
    {P : Jet} {m : ℕ} (hP : HasSeedContact I P m) :
    ∀ a b c d, a+b+c+d < m → mixed P a b c d ∈ I := by
  suffices ∀ k a b c d, c+d = k → a+b+c+d < m → mixed P a b c d ∈ I by
    exact fun a b c d h => this (c+d) a b c d rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have step (a b c d : ℕ) (hk : c+d < k) (ht : a+b+c+d+1 < m) :
        coordDeriv 2 (mixed P a b c d) ∈ I ∧ coordDeriv 3 (mixed P a b c d) ∈ I := by
      apply tangentStep hI (ih (c+d) hk a b c d rfl (by omega))
      · change coordDeriv 0 (mixed P a b c d) ∈ I
        rw [mixed_seed0]
        exact ih (c+d) hk (a+1) b c d rfl (by omega)
      · change coordDeriv 1 (mixed P a b c d) ∈ I
        rw [mixed_seed1]
        exact ih (c+d) hk a (b+1) c d rfl (by omega)
    intro a b c d hk ht
    cases c with
    | succ c =>
      have h := (step a b c d (by omega) (by omega)).1
      simpa only [mixed, Function.iterate_succ_apply'] using h
    | zero =>
      cases d with
      | zero =>
        rw [mixed_base]
        exact nsmul_mem (nsmul_mem (hP a b (by omega)) _) _
      | succ d =>
        exact (mixed_jet3 P a b 0 d) ▸ (step a b 0 d (by omega) (by omega)).2
theorem proof : K1_14_2_6.c2 := by
  intro I hI P m hm hP y v hy a b hab
  have h := mixed_contact hI hP 0 0 a b (by omega)
  have hev : genericSeedPoint y v ((coordDeriv 2)^[a] ((coordDeriv 3)^[b] (toJet P))) = 0 := by
    apply RingHom.mem_ker.mp
    rw [show RingHom.ker (genericSeedPoint y v) = I from hy]
    simpa only [mixed, Function.iterate_zero_apply] using h
  rw [eval_jet_iter] at hev
  simp only [nsmul_eq_mul] at hev
  let : CharP GenericClosure p := charP_of_injective_ringHom (algebraMap K GenericClosure).injective p
  have hp := CharP.char_is_prime_of_two_le K p (by decide)
  have hfac (n : ℕ) (hn : n < p) : (n.factorial : GenericClosure) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hn) (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff GenericClosure p _).mp hz))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (hfac a (by omega)))).resolve_left
    (hfac b (by omega))
end
end K1_14_2_6_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace K1_14_2_3_2
noncomputable section
open K1_14 K1_14_2 Polynomial
open scoped BigOperators
private abbrev liftCoeffs : Seeds →+* MvPolynomial (Fin 2) SeedField :=
  MvPolynomial.map (algebraMap FX SeedField)
private def intercept : (Polynomial SeedField) :=
  Polynomial.C (K1_14_2.generic 1) - Polynomial.C (K1_14_2.generic 0) * Polynomial.X
private def substitute : MvPolynomial (Fin 2) SeedField →ₐ[SeedField] (Polynomial SeedField) :=
  MvPolynomial.aeval ![intercept, Polynomial.X]
private def sliced (P : Seeds) : (Polynomial SeedField) := substitute (liftCoeffs P)
private theorem slope_eval_injective :
    Function.Injective (Polynomial.eval₂RingHom (algebraMap FX SeedField) (-K1_14_2.generic 0)) := by
  let f : (Polynomial FX) →+* Seeds := Polynomial.eval₂RingHom MvPolynomial.C (-MvPolynomial.X 0)
  let g : Seeds →+* (Polynomial FX) :=
    MvPolynomial.eval₂Hom Polynomial.C ![-Polynomial.X, 0]
  have hfg : g.comp f = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [f, g, Polynomial.coe_eval₂RingHom]
    · simp [f, g, Polynomial.coe_eval₂RingHom]
  have hf : Function.LeftInverse g f := fun x => RingHom.congr_fun hfg x
  have he : (algebraMap Seeds SeedField).comp f =
      Polynomial.eval₂RingHom (algebraMap FX SeedField) (-K1_14_2.generic 0) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [IsScalarTower.algebraMap_apply FX Seeds SeedField]
      rfl
    · simp [f, Polynomial.coe_eval₂RingHom, generic]
  rw [← he]
  exact (IsFractionRing.injective Seeds SeedField).comp hf.injective
private theorem sum_exponents (m : Fin 2 →₀ ℕ) : m.sum (fun _ n => n) = m 0 + m 1 := by
  simp [Finsupp.sum_of_support_subset m (Finset.subset_univ m.support)]
private theorem sliced_natDegree (P : Seeds) (hP : P ≠ 0) :
    (sliced P).natDegree = P.totalDegree := by
  classical
  let d := P.totalDegree
  let term (m : Fin 2 →₀ ℕ) :=
    Polynomial.C (algebraMap FX SeedField (P.coeff m)) * intercept ^ m 0 * Polynomial.X ^ m 1
  have hsum : sliced P = ∑ m ∈ P.support, term m := by
    conv_lhs => rw [sliced, P.as_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.map_monomial]
    simp only [substitute, MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial,
      term, Polynomial.algebraMap_eq]
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [mul_assoc]
  have hi : intercept.natDegree ≤ 1 := by
    unfold intercept
    have hm : (Polynomial.C (K1_14_2.generic 0) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    simpa using Polynomial.natDegree_sub_le_of_le (p := Polynomial.C (K1_14_2.generic 1))
      (show (Polynomial.C (K1_14_2.generic 1)).natDegree ≤ 1 from by simp) hm
  have hi₁ : intercept.coeff 1 = -K1_14_2.generic 0 := by
    simp [intercept]
  have hterm (m : Fin 2 →₀ ℕ) : (term m).natDegree ≤ m 0 + m 1 := by
    apply Polynomial.natDegree_mul_le_of_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (by simpa using Polynomial.natDegree_pow_le_of_le (m 0) hi)
    · simp
  have hle (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) : m 0 + m 1 ≤ d := by
    simpa only [sum_exponents] using MvPolynomial.le_totalDegree hm
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => (hterm m).trans (hle m hm))
  let top := P.support.filter (fun m => m 0 + m 1 = d)
  let slopePoly : (Polynomial FX) := ∑ m ∈ top, Polynomial.C (P.coeff m) * Polynomial.X ^ m 0
  have hcoeff :
      (sliced P).coeff d = Polynomial.eval₂RingHom (algebraMap FX SeedField) (-K1_14_2.generic 0) slopePoly := by
    dsimp only [slopePoly, top]
    rw [hsum, Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases he : m 0 + m 1 = d
    · rw [ite_eq_left he, ← he]
      dsimp only [term]
      rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul]
      have hp := Polynomial.coeff_pow_of_natDegree_le (m := m 0) hi
      rw [mul_one] at hp
      rw [hp, hi₁]
      simp [Polynomial.coe_eval₂RingHom]
    · rw [ite_eq_right he, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hterm m).trans_lt (lt_of_le_of_ne (hle m hm) he))]
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup P.support
    (MvPolynomial.support_nonempty.mpr hP) (fun m => m.sum (fun _ n => n))
  have ht : e ∈ top := Finset.mem_filter.mpr ⟨he, by
    change e 0 + e 1 = P.support.sup (fun m => m.sum (fun _ n => n))
    rw [← sum_exponents, hed]⟩
  have hslope : slopePoly ≠ 0 := by
    have hc : slopePoly.coeff (e 0) = P.coeff e := by
      dsimp only [slopePoly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem e ht]
      · simp
      · intro m hm hme
        have hi0 : e 0 ≠ m 0 := by
          intro he0
          have he1 : e 1 = m 1 := by
            have h₁ := (Finset.mem_filter.mp ht).2
            have h₂ := (Finset.mem_filter.mp hm).2
            omega
          apply hme
          ext i
          fin_cases i
          · exact he0.symm
          · exact he1.symm
        simp [hi0]
    exact fun hz => MvPolynomial.mem_support_iff.mp he (by rw [← hc, hz, Polynomial.coeff_zero])
  rw [hcoeff]
  exact fun hz => hslope (slope_eval_injective (hz.trans (map_zero _).symm))
private def planeEquiv (P : Seeds) :
    PlaneSeedSection (Ideal.span {P}) ≃ₐ[SeedField] ((Polynomial SeedField) ⧸ Ideal.span {sliced P}) := by
  let J : Ideal (MvPolynomial (Fin 2) SeedField) :=
    (Ideal.span {P}).map liftCoeffs ⊔ Ideal.span {seedLine 0 1}
  let A := MvPolynomial (Fin 2) SeedField ⧸ J
  let B := (Polynomial SeedField) ⧸ Ideal.span {sliced P}
  let j := Ideal.Quotient.mkₐ SeedField J
  let k := Ideal.Quotient.mkₐ SeedField (Ideal.span {sliced P})
  have h0 : substitute (MvPolynomial.X 0) = intercept := by simp [substitute]
  have h1 : substitute (MvPolynomial.X 1) = Polynomial.X := by simp [substitute]
  have hline : substitute (seedLine 0 1) = 0 := by
    simp only [seedLine, map_sub, map_add, map_mul, MvPolynomial.algHom_C,
      h0, h1, Polynomial.algebraMap_eq, intercept, sub_add_cancel, sub_self]
  have hmap : J = Ideal.span {liftCoeffs P} ⊔ Ideal.span {seedLine 0 1} := by
    change (Ideal.span {P}).map liftCoeffs ⊔ _ = _
    rw [Ideal.map_span, Set.image_singleton]
  have hjP : j (liftCoeffs P) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hmap]
    exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have hjLine : j (seedLine 0 1) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  let f : A →ₐ[SeedField] B := Ideal.Quotient.liftₐ J (k.comp substitute) (by
    intro x hx
    have h : J ≤ RingHom.ker (k.comp substitute).toRingHom := by
      rw [hmap]
      refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro x (rfl : x = liftCoeffs P)
        exact RingHom.mem_ker.mpr (Ideal.Quotient.mk_singleton_self _)
      · rintro x (rfl : x = seedLine 0 1)
        apply RingHom.mem_ker.mpr
        change k (substitute _) = 0
        rw [hline, map_zero]
    exact h hx)
  let p : (Polynomial SeedField) →ₐ[SeedField] A := Polynomial.aeval (j (MvPolynomial.X 1))
  have hp : p.comp substitute = j := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change p (substitute (MvPolynomial.X 0)) = j (MvPolynomial.X 0)
      rw [h0]
      simp only [p, intercept, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      simp only [seedLine, map_sub, map_add, map_mul, MvPolynomial.algHom_C] at hjLine
      rw [sub_eq_zero] at hjLine
      exact sub_eq_of_eq_add hjLine.symm
    · change p (substitute (MvPolynomial.X 1)) = j (MvPolynomial.X 1)
      rw [h1]
      exact Polynomial.aeval_X _
  let g : B →ₐ[SeedField] A := Ideal.Quotient.liftₐ _ p (by
    intro x hx
    have h : Ideal.span {sliced P} ≤ RingHom.ker p.toRingHom := by
      apply Ideal.span_le.mpr
      rintro x (rfl : x = sliced P)
      exact RingHom.mem_ker.mpr ((DFunLike.congr_fun hp (liftCoeffs P)).trans hjP)
    exact h hx)
  apply AlgEquiv.ofAlgHom f g
  · apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : (f.comp g).comp k = k := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply]
      have hg : g (k Polynomial.X) = j (MvPolynomial.X 1) := by
        change p Polynomial.X = j (MvPolynomial.X 1)
        exact Polynomial.aeval_X _
      rw [hg]
      change k (substitute (MvPolynomial.X 1)) = _
      rw [h1]
    exact DFunLike.congr_fun h x
  · apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hp x
theorem plane_degree (P : Seeds) (hP : P ≠ 0) :
    Module.finrank SeedField (PlaneSeedSection (Ideal.span {P})) = P.totalDegree := by
  calc
    _ = Module.finrank SeedField ((Polynomial SeedField) ⧸ Ideal.span {sliced P}) :=
      (planeEquiv P).toLinearEquiv.finrank_eq
    _ = _ := finrank_quotient_span_eq_natDegree.trans (sliced_natDegree P hP)
end
end K1_14_2_3_2
end
section
namespace K1_14_4
noncomputable section
open K1_14 Polynomial MvPolynomial
private abbrev Flat := MvPolynomial (Option (Fin 2)) FX
def flatten : Equation ≃ₐ[FX] Flat := (optionEquivLeft FX (Fin 2)).symm
def seedView : Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX) :=
  flatten.trans (optionEquivRight FX (Fin 2))
def seedDegree (f : Equation) : ℕ := (seedView f).totalDegree
theorem seedView_coeff (f : Equation) (i : ℕ) (d : Fin 2 →₀ ℕ) :
    ((seedView f).coeff d).coeff i = (f.coeff i).coeff d := by
  change ((optionEquivRight FX (Fin 2) (flatten f)).coeff d).coeff i = _
  rw [optionEquivRight_coeff_coeff, ← optionEquivLeft_coeff_coeff]
  simp [flatten]
theorem seedDegree_le_iff (f : Equation) (u : ℕ) :
    seedDegree f ≤ u ↔ SeedBound f u := by
  unfold seedDegree SeedBound
  simp only [MvPolynomial.totalDegree, Finset.sup_le_iff]
  constructor
  · intro h i d hd
    apply h d
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro hz
    apply hd
    rw [← seedView_coeff, hz, Polynomial.coeff_zero]
  · intro h d hd
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
    apply h i d
    rwa [MvPolynomial.mem_support_iff, ← seedView_coeff, ← Polynomial.mem_support_iff]
theorem seedDegree_mul {f g : Equation} (hf : f ≠ 0) (hg : g ≠ 0) :
    seedDegree (f * g) = seedDegree f + seedDegree g := by
  unfold seedDegree
  rw [map_mul, totalDegree_mul_of_isDomain (by simpa using hf) (by simpa using hg)]
theorem seedDegree_pow {f : Equation} (hf : f ≠ 0) (n : ℕ) :
    seedDegree (f ^ n) = n * seedDegree f := by
  induction n with
  | zero => simp [seedDegree]
  | succ n ih => rw [pow_succ, seedDegree_mul (pow_ne_zero _ hf) hf, ih, Nat.succ_mul]
end
end K1_14_4
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 850000
namespace K1_14_2_2R
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open scoped Classical
private def unflatten : Ambient →+* Jet :=
  MvPolynomial.eval₂Hom (C.comp (C.comp MvPolynomial.C))
    ![C (C (MvPolynomial.X 0)), C (C (MvPolynomial.X 1)),
      C (Polynomial.X (R := Seeds)), Polynomial.X (R := Equation)]
private theorem to_from : toJet.comp unflatten = RingHom.id Ambient := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [unflatten, toJet, toRoot, rootIncl, rootSeeds]
  · intro i
    fin_cases i <;> simp [unflatten, toJet, toRoot, rootIncl, rootSeeds]
private theorem from_to : unflatten.comp toJet = RingHom.id Jet := by
  apply Polynomial.ringHom_ext
  · intro f
    suffices h : (unflatten.comp toJet).comp C = (RingHom.id Jet).comp C from
      DFunLike.congr_fun h f
    apply Polynomial.ringHom_ext
    · intro a
      suffices h : ((unflatten.comp toJet).comp C).comp C =
          ((RingHom.id Jet).comp C).comp C from DFunLike.congr_fun h a
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [unflatten, toJet, toRoot, rootIncl, rootSeeds]
      · intro i
        fin_cases i <;> simp [unflatten, toJet, toRoot, rootIncl, rootSeeds]
    · simp [unflatten, toJet, toRoot, rootIncl, rootSeeds]
  · simp [unflatten, toJet]
theorem toJet_relPrime_of_properPair {P Q : Jet} (h : K1_14_3_2.ProperPair P Q) :
    IsRelPrime (toJet P) (toJet Q) := by
  have hrel : IsRelPrime P Q := WfDvdMonoid.isRelPrime_of_no_irreducible_factors
    (fun hp => h.left_ne hp.1) (fun d hi hd => h.no_common d hi hd)
  intro d hdP hdQ
  have un (a : Jet) : unflatten (toJet a) = a := DFunLike.congr_fun from_to a
  have hd : IsUnit (unflatten d) :=
    hrel (by simpa only [un] using map_dvd unflatten hdP)
         (by simpa only [un] using map_dvd unflatten hdQ)
  have hD : toJet (unflatten d) = d := DFunLike.congr_fun to_from d
  rw [← hD]
  exact hd.map toJet
private theorem seed_le (f : Equation) (i : ℕ) :
    (f.coeff i).totalDegree ≤ seedDegree f := by
  by_cases h : i ∈ f.support
  · exact Finset.le_sup (f := fun j => (f.coeff j).totalDegree) h
  · simp [Polynomial.notMem_support_iff.mp h]
private theorem as_seed_degree (f : Equation) : seedDegree f = K1_14_4.seedDegree f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (K1_14_4.seedDegree_le_iff f _).mp le_rfl i
  · exact (K1_14_4.seedDegree_le_iff f _).mpr (seed_le f)
private def graphShape (f : Equation) (j : ℕ) : Shape := ⟨1, f.natDegree, j, seedDegree f⟩
private theorem factor_caps (f : Equation) (j : ℕ) : RowCaps (C f) (graphShape f j) := by
  intro v y hy
  cases v with
  | zero =>
    rw [coeff_C_zero] at hy ⊢
    exact ⟨by simpa [graphShape] using le_natDegree_of_ne_zero hy, Nat.zero_le _, seed_le _ _⟩
  | succ v => simp [coeff_C_succ] at hy
private theorem order_one {I : Ideal Ambient} {P : Jet} (hi : I.IsPrime) (h : toJet P ∈ I) :
    orderOn I P 1 := by
  refine ⟨1, hi.one_notMem, ?_⟩
  rw [one_mul, pow_one]
  exact Ideal.mem_sup_left h
private theorem graph_mass (lengths : K1_14_2_2_4.c4) (sections : K1_14_2_2_4.c5)
    {P Q : Jet} {f : Equation} (hf : Irreducible f) (hpos : 0 < f.natDegree)
    (hsmall : f.natDegree < p) (hP : C f ∣ P) (hQ : C f ∣ Q)
    (S : Finset (Ideal Ambient))
    (hS : ∀ I ∈ S, Active I ∧ chainCompatible P Q I ∧ toJet (C f) ∈ I) (k : Fin 4) :
    mass S k ≤ highCap (seedDegree f) f.natDegree k := by
  obtain ⟨g, a, ha, hp, _⟩ := K1_14_3R.ordinary_graph f hf hpos hsmall
  have hc : RowCaps (K1_14_3R.chainCutter g) (graphShape f 1) :=
    K1_14_3R.chainCutter_caps_of_dvd hp.left_ne (factor_caps f 1) le_rfl (dvd_refl _) ha
  have h := sections (C f) (K1_14_3R.chainCutter g) (graphShape f 0) (graphShape f 1)
    S k 1 hp.left_ne hp.right_ne (toJet_relPrime_of_properPair hp) (Nat.zero_le _) hpos (factor_caps f 0) hc
    (by decide) (by
      intro I hI
      obtain ⟨active, comp, hon⟩ := hS I hI
      have hc' := comp f hf hpos hP hQ hon g a ha
      refine ⟨active, fun _ => ?_⟩
      simpa using lengths _ _ I active 1 (by decide)
        (order_one active.prime hon) (order_one active.prime hc'))
  fin_cases k <;> simpa [graphShape, pairCap, highCap, two_mul, Nat.add_mul] using h
private theorem high_add (x z y w : ℕ) (k : Fin 4) :
    highCap x z k + highCap y w k ≤ highCap (x+y) (z+w) k := by
  fin_cases k <;> simp [highCap] <;> nlinarith
private theorem high_mul (r x z : ℕ) (k : Fin 4) :
    highScale r k * highCap x z k = highCap (r*x) (r*z) k := by
  fin_cases k <;> simp [highCap, highScale] <;> ring
private theorem cancel_power {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {e f T : R} {r : ℕ} (h : IsRelPrime e f) (hd : e^r ∣ f^r * T) : e^r ∣ T :=
  h.pow.dvd_of_dvd_mul_left hd
private theorem residual_power {e f T : Equation} {r : ℕ} (h : IsRelPrime e f)
    (hd : e^r ∣ f^r * T) : e^r ∣ T := by
  let : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid
  exact cancel_power h hd
theorem high_graph_mass (lengths : K1_14_2_2_4.c4) (sections : K1_14_2_2_4.c5)
    (H : Equation) (P Q : Jet) (S : Finset (Ideal Ambient)) (r : ℕ)
    (hH : H ≠ 0) (hp : H.natDegree < p) (hr : 0 < r)
    (hP : C H ∣ P) (hQ : C H ∣ Q)
    (hS : ∀ I ∈ S, Active I ∧ chainCompatible P Q I ∧ HighOn H r I) (k : Fin 4) :
    highScale r k * mass S k ≤ highCap (seedDegree H) H.natDegree k := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨I, hI⟩ := hs
    obtain ⟨f, hf, hpos, hpow, _⟩ := (hS I hI).2.2
    obtain ⟨T, hfac⟩ := hpow
    have hT : T ≠ 0 := by
      intro hz
      exact hH (by simp [hfac, hz])
    have hdeg : H.natDegree = r * f.natDegree + T.natDegree := by
      rw [hfac, natDegree_mul (pow_ne_zero _ hf.ne_zero) hT, natDegree_pow]
    have hseed : seedDegree H = r * seedDegree f + seedDegree T := by
      simp only [as_seed_degree, hfac, K1_14_4.seedDegree_mul (pow_ne_zero _ hf.ne_zero) hT,
        K1_14_4.seedDegree_pow hf.ne_zero]
    have hfd : f ∣ H := (dvd_pow_self f hr.ne').trans ⟨T, hfac⟩
    have hTd : T ∣ H := ⟨f ^ r, hfac.trans (mul_comm _ _)⟩
    let on (J : Ideal Ambient) := toJet (C f) ∈ J
    have hg := graph_mass lengths sections hf hpos ((natDegree_le_of_dvd hfd hH).trans_lt hp)
      ((_root_.map_dvd (C : Equation →+* Jet) hfd).trans hP) ((_root_.map_dvd (C : Equation →+* Jet) hfd).trans hQ) (S.filter on)
      (fun J hJ => by
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        exact ⟨(hS J hm).1, (hS J hm).2.1, ho⟩) k
    have ht := high_graph_mass lengths sections T P Q (S.filter fun J => ¬ on J) r hT
      ((natDegree_le_of_dvd hTd hH).trans_lt hp) hr
      ((_root_.map_dvd (C : Equation →+* Jet) hTd).trans hP) ((_root_.map_dvd (C : Equation →+* Jet) hTd).trans hQ) (by
        intro J hJ
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        obtain ⟨active, comp, e, he, hy, hd, hmem⟩ := hS J hm
        have hcop : IsRelPrime e f := he.isRelPrime_iff_not_dvd.mpr (by
          rintro ⟨b, hb⟩
          apply ho
          change toJet (C f) ∈ J
          rw [hb, map_mul, map_mul]
          exact J.mul_mem_right _ hmem)
        refine ⟨active, comp, e, he, hy, residual_power hcop ?_, hmem⟩
        simpa only [← hfac] using hd) k
    have hadd : mass (S.filter on) k + mass (S.filter fun J => ¬ on J) k = mass S k :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← hadd, Nat.mul_add, hseed, hdeg]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hg) ht).trans
      (by rw [high_mul]; exact high_add _ _ _ _ _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, mass]
termination_by H.natDegree
decreasing_by
  have hpos' := Nat.mul_pos hr hpos
  omega
end
end K1_14_2_2R
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace K1_14_2_2_4_3
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open scoped nonZeroDivisors
private theorem seedDegree_eq (f : Equation) : seedDegree f = K1_14_4.seedDegree f := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    exact ((K1_14_4.seedDegree_le_iff _ _).mp le_rfl) j
  · apply (K1_14_4.seedDegree_le_iff _ _).mpr
    intro j
    by_cases hj : f.coeff j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => (f.coeff j).totalDegree) (mem_support_iff.mpr hj)
private theorem seedDegree_le_of_dvd {f H : Equation} (hH : H ≠ 0) (h : f ∣ H) :
    seedDegree f ≤ seedDegree H := by
  obtain ⟨g, rfl⟩ := h
  rw [seedDegree_eq, seedDegree_eq,
    K1_14_4.seedDegree_mul (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  exact Nat.le_add_right _ _
private theorem seed_constant_image (a : Seeds) :
    mapGenericSeed (ordinaryIncl (C a)) = MvPolynomial.C (algebraMap Seeds SeedField a) := by
  have he : mapGenericSeed.comp (rootIncl.comp rootSeeds) =
      MvPolynomial.C.comp (algebraMap Seeds SeedField) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, rootIncl, rootSeeds, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_C, mapGenericSeed, MvPolynomial.eval₂Hom_C]
      rw [IsScalarTower.algebraMap_apply FX Seeds SeedField, MvPolynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [rootIncl, rootSeeds, mapGenericSeed, generic]
  simpa [toJet, toRoot] using RingHom.congr_fun he a
private theorem seed_constant_not_mem {I : Ideal Ambient} (hI : Active I) {a : Seeds}
    (ha : a ≠ 0) : ordinaryIncl (C a) ∉ I := by
  intro h
  have hunit : IsUnit (mapGenericSeed (ordinaryIncl (C a))) := by
    rw [seed_constant_image]
    exact (isUnit_iff_ne_zero.mpr (fun hz => ha ((IsFractionRing.injective _ _)
      (hz.trans (map_zero (algebraMap Seeds SeedField)).symm)))).map
      MvPolynomial.C
  have htop : I.map mapGenericSeed = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h) hunit
  let : Subsingleton (OverSeeds I) := Ideal.Quotient.subsingleton_iff.mpr htop
  exact hI.seed_size.1.ne' (Module.finrank_eq_zero_of_subsingleton SeedField (OverSeeds I))
attribute [local instance] Polynomial.algebra in
theorem ordinary_contraction {I : Ideal Ambient} (hI : Active I)
    (hP : I.comap ordinaryIncl ≠ ⊥) :
    ∃ f : Equation, Irreducible f ∧ 0 < f.natDegree ∧
      I.comap ordinaryIncl = Ideal.span {f} := by
  let P : Ideal Equation := I.comap ordinaryIncl
  have : I.IsPrime := hI.prime
  have : P.IsPrime := Ideal.comap_isPrime ordinaryIncl I
  let S : Submonoid Equation := (nonZeroDivisors Seeds).map (C : Seeds →+* Equation)
  have := Polynomial.isLocalization (nonZeroDivisors Seeds) SeedField
  have hdisj : Disjoint (S : Set Equation) (P : Set Equation) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ h
    exact seed_constant_not_mem hI (mem_nonZeroDivisors_iff_ne_zero.mp ha) h
  let Q := P.map (algebraMap Equation (Polynomial SeedField))
  have : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S (Polynomial SeedField) P inferInstance hdisj
  have hle := Ideal.height_le_ringKrullDim_of_isPrime (I := Q)
  have hdim : ringKrullDim (Polynomial SeedField) = 1 := by simp [ringKrullDim_eq_zero_of_field]
  rw [hdim] at hle
  have hheight : Ideal.height (R := (Polynomial SeedField)) Q = Ideal.height (R := Equation) P :=
    IsLocalization.height_map_of_disjoint (R := Equation) (S := (Polynomial SeedField)) S P hdisj
  have hle' : Ideal.height (R := Equation) P ≤ 1 :=
    hheight ▸ WithBot.coe_le_coe.mp hle
  have hge : 1 ≤ Ideal.height (R := Equation) P := by
    have hlt : (⊥ : Ideal Equation) < P := bot_lt_iff_ne_bot.mpr hP
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hlt
  obtain ⟨f, hf⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (p := P)
    (le_antisymm hle' hge)).principal
  change P = Ideal.span {f} at hf
  have hf0 : f ≠ 0 := by
    intro h
    exact hP (by simpa [h] using hf)
  have hprime : (Ideal.span ({f} : Set Equation)).IsPrime := by
    rw [← hf]
    infer_instance
  have hmem : ordinaryIncl f ∈ I := by
    change f ∈ P
    rw [hf]
    exact Ideal.mem_span_singleton_self f
  have hdeg : 0 < f.natDegree := by
    by_contra! h
    have hfC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    exact seed_constant_not_mem hI (fun hz => hf0 (hfC.trans (by rw [hz, map_zero])))
      (hfC ▸ hmem)
  exact ⟨f, ((Ideal.span_singleton_prime hf0).mp hprime).irreducible, hdeg, hf⟩
theorem ordinary_factorization {I : Ideal Ambient} (hI : Active I) {H : Equation} (hH : H ≠ 0)
    {r : ℕ} (hhigh : ¬ HighOn H r I) (hmem : ordinaryIncl H ∈ I) :
    ∃ (f g : Equation) (e : ℕ), H = f ^ e * g ∧ e < r ∧
      Irreducible f ∧ 0 < f.natDegree ∧ f.natDegree ≤ H.natDegree ∧
      seedDegree f ≤ seedDegree H ∧ I.comap ordinaryIncl = Ideal.span {f} ∧
      ordinaryIncl g ∉ I := by
  have hP : I.comap ordinaryIncl ≠ ⊥ := by
    intro hp
    change H ∈ I.comap ordinaryIncl at hmem
    exact hH (Ideal.mem_bot.mp (hp ▸ hmem))
  obtain ⟨f, hf, hpos, hcontract⟩ := ordinary_contraction hI hP
  have hfI : ordinaryIncl f ∈ I := by
    change f ∈ I.comap ordinaryIncl
    rw [hcontract]
    exact Ideal.mem_span_singleton_self f
  have hnot : ¬ f ^ r ∣ H := fun h => hhigh ⟨f, hf, hpos, h, hfI⟩
  have hdvd : f ∣ H := by
    change H ∈ I.comap ordinaryIncl at hmem
    rwa [hcontract, Ideal.mem_span_singleton] at hmem
  classical
  let ex : ∃ n : ℕ, ¬ f ^ n ∣ H := ⟨r, hnot⟩
  have hminpos : 0 < Nat.find ex := by
    by_contra! h
    have hn := Nat.find_spec ex
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hn
    exact hn (one_dvd _)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hminpos.ne'
  have her : e < r := by
    have hh := Nat.find_min' ex hnot
    omega
  have hediv : f ^ e ∣ H := by
    by_contra hn
    exact Nat.find_min ex (show e < Nat.find ex by omega) hn
  obtain ⟨g, hg⟩ := hediv
  refine ⟨f, g, e, hg, her, hf, hpos, natDegree_le_of_dvd hdvd hH,
    seedDegree_le_of_dvd hH hdvd, hcontract, ?_⟩
  intro hgI
  change g ∈ I.comap ordinaryIncl at hgI
  rw [hcontract, Ideal.mem_span_singleton] at hgI
  obtain ⟨v, hv⟩ := hgI
  apply Nat.find_spec ex
  use v
  rw [he, pow_succ, hg, hv, mul_assoc]
end
end K1_14_2_2_4_3
end
section
namespace K1_14_4
noncomputable section
open K1_14 Polynomial Finset
section Filtration
variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
private def filtered (V : Submodule F (Polynomial A)) (n : ℕ) : Submodule F (Polynomial A) :=
  V ⊓ (degreeLT A n).restrictScalars F
theorem mem_filtered {V : Submodule F (Polynomial A)} {P : (Polynomial A)} {n : ℕ} :
    P ∈ filtered V n ↔ P ∈ V ∧ P.degree < n :=
  and_congr_right fun _ => mem_degreeLT
def gradeMap (V : Submodule F (Polynomial A)) (j : ℕ) :
    filtered V (j + 1) →ₗ[F] A :=
  ((lcoeff A j).restrictScalars F).comp (filtered V (j + 1)).subtype
private theorem gradeMap_ker_rank (V : Submodule F (Polynomial A)) (j : ℕ) :
    Module.rank F (gradeMap V j).ker = Module.rank F (filtered V j) := by
  have heq : (gradeMap V j).ker.map (filtered V (j + 1)).subtype = filtered V j := by
    apply Submodule.ext
    intro P
    constructor
    · rintro ⟨⟨Q, hQ⟩, hker, rfl⟩
      obtain ⟨hV, hd⟩ := mem_filtered.mp hQ
      refine mem_filtered.mpr ⟨hV, (degree_lt_iff_coeff_zero _ _).2 ?_⟩
      intro i hi
      by_cases hij : i = j
      · subst i
        exact hker
      · exact (degree_lt_iff_coeff_zero _ _).1 hd i (by omega)
    · intro hP
      obtain ⟨hV, hd⟩ := mem_filtered.mp hP
      have hP' : P ∈ filtered V (j + 1) :=
        mem_filtered.mpr ⟨hV, hd.trans (by norm_cast; omega)⟩
      exact ⟨⟨P, hP'⟩, coeff_eq_zero_of_degree_lt hd, rfl⟩
  rw [← heq, rank_map_eq (filtered V (j + 1)).injective_subtype]
private theorem filtered_rank_le (V : Submodule F (Polynomial A)) (g : ℕ → ℕ)
    (h : ∀ j, Module.rank F (gradeMap V j).range ≤ (↑(g j) : Cardinal)) (n : ℕ) :
    Module.rank F (filtered V n) ≤ (↑(∑ j ∈ range n, g j) : Cardinal) := by
  induction n with
  | zero =>
    have hzero : filtered V 0 = ⊥ := by
      apply bot_unique
      intro P hp
      rw [Submodule.mem_bot]
      by_contra hn
      have h := (natDegree_lt_iff_degree_lt hn).2 (mem_filtered.mp hp).2
      omega
    rw [hzero]
    simp
  | succ n ih =>
    rw [← (gradeMap V n).rank_range_add_rank_ker, gradeMap_ker_rank, sum_range_succ,
      Nat.cast_add, add_comm]
    exact add_le_add ih (h n)
theorem finrank_le_grades (V : Submodule F (Polynomial A)) (g : ℕ → ℕ) (n : ℕ)
    (h : ∀ j, Module.rank F (gradeMap V j).range ≤ (↑(g j) : Cardinal))
    (hdeg : ∀ P ∈ V, P.degree < n) :
    Module.finrank F V ≤ ∑ j ∈ range n, g j := by
  have heq : filtered V n = V :=
    inf_eq_left.mpr fun P hp => mem_degreeLT.mpr (hdeg P hp)
  have hr := filtered_rank_le V g h n
  rw [heq] at hr
  exact Module.finrank_le_of_rank_le hr
end Filtration
end
end K1_14_4
end
end
end UnitLegacyPart150

section UnitLegacyPart158
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
namespace K1_14_2_3_2
open K1_14_2 K1_14_2_3
def c1 : Prop :=
  ∀ I : Ideal Ambient, I.IsPrime → Nontrivial (JetSeedSection I) →
    IsDomain (JetSeedSection I) ∧
      ∃ (f : PlaneSeedSection (seedImage I) →ₐ[SeedField] RootSeedSection (rootImage I))
        (j : RootSeedSection (rootImage I) →ₐ[SeedField] JetSeedSection I),
        Function.Injective f ∧ Function.Injective j
def c2 : Prop :=
  ∀ I : Ideal Ambient,
    ∃ j : RootYSection (rootImage I) →ₐ[SeedField] JetYSection I, Function.Injective j
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_3.c2 :=
  assemble h1 plane_degree h2
end K1_14_2_3_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace K1_14_2_3_2_1
noncomputable section
open K1_14 K1_14_2 K1_14_2_3 K1_14_2_3_1
open scoped Polynomial
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private theorem clear_denominator {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    (x : Slice I i j) :
    ∃ (q : (Polynomial (CoordinateRing I))) (d : SeedField), d ≠ 0 ∧
      x * algebraMap SeedField (Slice I i j) d = slopeToSlice I i j q := by
  let : Algebra (MvPolynomial (Fin n) Seeds) (Over n) := MvPolynomial.algebraMvPolynomial
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨g, m⟩, hgm⟩ := IsLocalization.surj
    (M := (nonZeroDivisors Seeds).map (MvPolynomial.C (σ := Fin n))) f
  obtain ⟨d, hd, hdm⟩ := m.property
  let lift : MvPolynomial (Fin n) Seeds →+* (Polynomial (CoordinateRing I)) :=
    MvPolynomial.eval₂Hom (parameterMap I i j) (fun k => Polynomial.C (coord I k))
  have hcomp : (slopeToSlice I i j).comp lift =
      (Ideal.Quotient.mk (sectionIdeal I i j)).comp
        (MvPolynomial.map (algebraMap Seeds SeedField)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact RingHom.congr_fun (parameter_commutes I i j) a
    · intro k
      simp [lift, slopeToSlice, toSlice, RingHom.comp_apply]
  refine ⟨lift g, algebraMap Seeds SeedField d, ?_, ?_⟩
  · exact fun h => mem_nonZeroDivisors_iff_ne_zero.mp hd
      (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
  · have hgm' : f * MvPolynomial.C (algebraMap Seeds SeedField d) =
        MvPolynomial.map (algebraMap Seeds SeedField) g := by
      simpa only [MvPolynomial.algebraMap_def, ← hdm, MvPolynomial.map_C] using hgm
    calc
      _ = Ideal.Quotient.mk (sectionIdeal I i j)
          (f * MvPolynomial.C (algebraMap Seeds SeedField d)) := (map_mul _ _ _).symm
      _ = _ := (congrArg (Ideal.Quotient.mk (sectionIdeal I i j)) hgm').trans
        (RingHom.congr_fun hcomp g).symm
private theorem cancel_denominator {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    {x : Slice I i j} {d : SeedField} (hd : d ≠ 0)
    (h : x * algebraMap SeedField (Slice I i j) d = 0) : x = 0 :=
  ((isUnit_iff_ne_zero.mpr hd).map (algebraMap SeedField (Slice I i j))).mul_right_cancel
    (h.trans (zero_mul _).symm)
private theorem slice_isDomain {n : ℕ} (I : Ideal (Raw n)) (i j : Fin n)
    [I.IsPrime] [Nontrivial (Slice I i j)] : IsDomain (Slice I i j) := by
  let : NoZeroDivisors (Slice I i j) := by
    constructor
    intro x y hxy
    obtain ⟨q, d, hd, hq⟩ := clear_denominator I i j x
    obtain ⟨r, e, he, hr⟩ := clear_denominator I i j y
    let d' : Slice I i j := algebraMap SeedField (Slice I i j) d
    let e' : Slice I i j := algebraMap SeedField (Slice I i j) e
    have hqr : slopeToSlice I i j (q * r) = 0 := calc
      _ = slopeToSlice I i j q * slopeToSlice I i j r := map_mul _ q r
      _ = (x * d') * (y * e') := congrArg₂ (· * ·) hq.symm hr.symm
      _ = (x * y) * (d' * e') := mul_mul_mul_comm x d' y e'
      _ = 0 := by rw [hxy, zero_mul]
    have hz : q * r = 0 := slope_injective I i j (hqr.trans (map_zero _).symm)
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (cancel_denominator I i j hd (by simpa only [h, map_zero] using hq))
    · exact Or.inr (cancel_denominator I i j he (by simpa only [h, map_zero] using hr))
  exact NoZeroDivisors.to_isDomain _
private abbrev extendCoeffs (n : ℕ) : Raw n →+* Over n :=
  MvPolynomial.map (algebraMap FX SeedField)
private abbrev contraction {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m)) :
    Ideal (Raw n) :=
  I.comap (MvPolynomial.rename e).toRingHom
private theorem rename_coeffs {n m : ℕ} (e : Fin n → Fin m) :
    ((MvPolynomial.rename e : Over n →ₐ[SeedField] Over m).toRingHom).comp
        (extendCoeffs n) =
      (extendCoeffs m).comp (MvPolynomial.rename e : Raw n →ₐ[FX] Raw m).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [RingHom.comp_apply]
  · intro k
    simp [RingHom.comp_apply]
private theorem sectionIdeal_le {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) :
    sectionIdeal (contraction e I) i j ≤
      (sectionIdeal I (e i) (e j)).comap (MvPolynomial.rename e : Over n →ₐ[SeedField] Over m) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change (((MvPolynomial.rename e : Over n →ₐ[SeedField] Over m).toRingHom).comp
      (extendCoeffs n)) p ∈ sectionIdeal I (e i) (e j)
    rw [rename_coeffs]
    exact (show I.map (extendCoeffs m) ≤ sectionIdeal I (e i) (e j) from le_sup_left)
      (Ideal.mem_map_of_mem (extendCoeffs m) hp)
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change MvPolynomial.rename e (seedLine i j) ∈ sectionIdeal I (e i) (e j)
    have h : MvPolynomial.rename e (seedLine i j) = seedLine (e i) (e j) := by
      simp [seedLine]
    rw [h]
    exact (show Ideal.span {seedLine (e i) (e j)} ≤ sectionIdeal I (e i) (e j) from le_sup_right)
      (Ideal.mem_span_singleton_self _)
private def sliceRename {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) : Slice (contraction e I) i j →ₐ[SeedField] Slice I (e i) (e j) :=
  Ideal.quotientMapₐ (sectionIdeal I (e i) (e j)) (MvPolynomial.rename e) (sectionIdeal_le e I i j)
private def quotientRename {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m)) :
    CoordinateRing (contraction e I) →+* CoordinateRing I :=
  Ideal.quotientMap I (MvPolynomial.rename e).toRingHom le_rfl
private theorem slice_slope_commutes {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) :
    (sliceRename e I i j).toRingHom.comp (slopeToSlice (contraction e I) i j) =
      (slopeToSlice I (e i) (e j)).comp (Polynomial.mapRingHom (quotientRename e I)) := by
  apply Polynomial.ringHom_ext
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, slopeToSlice,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_mapRingHom, Polynomial.map_C,
      toSlice, quotientRename, Ideal.quotientMap_mk, sliceRename, Ideal.quotient_map_mkₐ,
      Ideal.Quotient.mkₐ_eq_mk]
    exact congrArg (Ideal.Quotient.mk (sectionIdeal I (e i) (e j)))
      (RingHom.congr_fun (rename_coeffs e) a)
  · simp [slopeToSlice, RingHom.comp_apply]
private theorem sliceRename_injective {n m : ℕ} (e : Fin n → Fin m) (I : Ideal (Raw m))
    (i j : Fin n) [I.IsPrime] [Nontrivial (Slice I (e i) (e j))] :
    Function.Injective (sliceRename e I i j) := by
  apply (injective_iff_map_eq_zero (sliceRename e I i j)).mpr
  intro x hx
  obtain ⟨q, d, hd, hq⟩ := clear_denominator (contraction e I) i j x
  have hq' : sliceRename e I i j (slopeToSlice (contraction e I) i j q) = 0 := by
    rw [← hq, map_mul, hx, zero_mul]
  have hs : slopeToSlice I (e i) (e j) (Polynomial.map (quotientRename e I) q) = 0 :=
    (RingHom.congr_fun (slice_slope_commutes e I i j) q).symm.trans hq'
  have hq0 : q = 0 := (Polynomial.map_eq_zero_iff
      (show Function.Injective (quotientRename e I) from Ideal.quotientMap_injective)).mp
    ((injective_iff_map_eq_zero _).mp (slope_injective I (e i) (e j)) _ hs)
  exact cancel_denominator (contraction e I) i j hd (by simpa only [hq0, map_zero] using hq)
theorem proof : K1_14_2_3_2.c1 := by
  intro I hI hJet
  let e : Fin 2 → Fin 3 := Fin.castLE (by decide)
  let t : Fin 3 → Fin 4 := Fin.castLE (by decide)
  let j : K1_14_2.RootSeedSection (rootImage I) →ₐ[SeedField] JetSeedSection I :=
    sliceRename t I 0 1
  have hj : Function.Injective j := @sliceRename_injective 3 4 t I 0 1 hI hJet
  have hRootPrime : (rootImage I).IsPrime := hI.comap rootIncl
  have hRoot : Nontrivial (RootSeedSection (rootImage I)) := by
    let : Nontrivial (JetSeedSection I) := hJet
    exact j.toRingHom.domain_nontrivial
  let f : K1_14_2_3_2.PlaneSeedSection (seedImage I) →ₐ[SeedField] RootSeedSection (rootImage I) :=
    sliceRename e (rootImage I) 0 1
  exact ⟨@slice_isDomain 4 I 0 1 hI hJet, f, j,
    @sliceRename_injective 2 3 e (rootImage I) 0 1 hRootPrime hRoot, hj⟩
end
end K1_14_2_3_2_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace K1_14_2_3_2_2
noncomputable section
open K1_14 K1_14_2
abbrev Raw (n : ℕ) := MvPolynomial (Fin n) FX
abbrev Integral (n : ℕ) := MvPolynomial (Fin n) Seeds
abbrev Over (n : ℕ) := MvPolynomial (Fin n) SeedField
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
abbrev rawToIntegral (n : ℕ) : Raw n →+* Integral n :=
  MvPolynomial.map MvPolynomial.C
abbrev relation {n : ℕ} (i : Fin n) : Integral n :=
  MvPolynomial.X i - MvPolynomial.C (MvPolynomial.X (1 : Fin 2))
abbrev integralIdeal {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) : Ideal (Integral n) :=
  I.map (rawToIntegral n) ⊔ Ideal.span {relation i}
abbrev integralQuot {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :=
  Integral n ⧸ integralIdeal I i
abbrev coord {n : ℕ} (I : Ideal (Raw n)) (k : Fin n) : CoordinateRing I :=
  Ideal.Quotient.mk I (MvPolynomial.X k)
def parameter {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Seeds →+* Polynomial (CoordinateRing I) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
    ![Polynomial.X, Polynomial.C (coord I i)]
def eliminate {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Integral n →+* Polynomial (CoordinateRing I) :=
  MvPolynomial.eval₂Hom (parameter I i) (fun k => Polynomial.C (coord I k))
private theorem eliminate_raw {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    (eliminate I i).comp (rawToIntegral n) = Polynomial.C.comp (Ideal.Quotient.mk I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [eliminate, parameter]
    rfl
  · intro k
    simp [eliminate]
private def rawQuotToIntegralQuot {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    CoordinateRing I →+* integralQuot I i :=
  Ideal.quotientMap (integralIdeal I i) (rawToIntegral n)
    (Ideal.map_le_iff_le_comap.mp le_sup_left)
private def restore {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Polynomial (CoordinateRing I) →+* integralQuot I i :=
  Polynomial.eval₂RingHom (rawQuotToIntegralQuot I i)
    (Ideal.Quotient.mk (integralIdeal I i) (MvPolynomial.C (MvPolynomial.X (0 : Fin 2))))
private theorem integral_relation_eq {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    Ideal.Quotient.mk (integralIdeal I i) (MvPolynomial.X i) =
      Ideal.Quotient.mk (integralIdeal I i) (MvPolynomial.C (MvPolynomial.X (1 : Fin 2))) := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact (show Ideal.span {relation i} ≤ integralIdeal I i from le_sup_right)
    (Ideal.mem_span_singleton_self _)
private theorem restore_eliminate {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    (restore I i).comp (eliminate I i) = Ideal.Quotient.mk (integralIdeal I i) := by
  apply MvPolynomial.ringHom_ext
  · intro s
    have h : (restore I i).comp (parameter I i) =
        (Ideal.Quotient.mk (integralIdeal I i)).comp MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [parameter, restore, rawQuotToIntegralQuot, MvPolynomial.algebraMap_eq]
      · intro k
        fin_cases k
        · simp [parameter, restore]
        · simpa [parameter, restore, rawQuotToIntegralQuot] using integral_relation_eq I i
    simpa [eliminate] using RingHom.congr_fun h s
  · intro k
    simp [eliminate, restore, rawQuotToIntegralQuot]
theorem mem_integralIdeal_iff {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) (f : Integral n) :
    f ∈ integralIdeal I i ↔ eliminate I i f = 0 := by
  constructor
  · change f ∈ integralIdeal I i → f ∈ RingHom.ker (eliminate I i)
    apply (show integralIdeal I i ≤ RingHom.ker (eliminate I i) from ?_)
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro p hp
      change ((eliminate I i).comp (rawToIntegral n)) p = 0
      rw [eliminate_raw]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    · rintro p (rfl : p = relation i)
      simp [eliminate, parameter, RingHom.mem_ker]
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← restore_eliminate I i]
    simp [h]
end
end K1_14_2_3_2_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace K1_14_2_3_2_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_3
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
local instance (n : ℕ) (I : Ideal (Raw n)) : CommRing (Polynomial (CoordinateRing I)) :=
  @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private abbrev keep : Fin 3 → Fin 4 := Fin.castLE (by decide : 3 ≤ 4)
private abbrev incl (R : Type) [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.rename keep
private abbrev extendCoeffs (n : ℕ) : Raw n →+* Over n :=
  MvPolynomial.map (algebraMap FX SeedField)
private abbrev localize (n : ℕ) : Integral n →+* Over n :=
  algebraMap (Integral n) (Over n)
private abbrev denominators (n : ℕ) : Submonoid (Integral n) :=
  (nonZeroDivisors Seeds).map MvPolynomial.C
private abbrev sectionIdeal {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) : Ideal (Over n) :=
  I.map (extendCoeffs n) ⊔ Ideal.span {ySection i}
private theorem map_integralIdeal {n : ℕ} (I : Ideal (Raw n)) (i : Fin n) :
    (integralIdeal I i).map (localize n) = sectionIdeal I i := by
  rw [integralIdeal, Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton]
  have h : (localize n).comp (rawToIntegral n) = extendCoeffs n := by
    have hbase : (algebraMap Seeds SeedField).comp (MvPolynomial.C : FX →+* Seeds) =
        algebraMap FX SeedField :=
      (IsScalarTower.algebraMap_eq FX Seeds SeedField).symm
    apply RingHom.ext
    intro f
    change MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.map MvPolynomial.C f) =
      MvPolynomial.map (algebraMap FX SeedField) f
    rw [MvPolynomial.map_map, hbase]
  rw [h]
  have hr : localize n (relation i) = ySection i := by
    change MvPolynomial.map (algebraMap Seeds SeedField) (relation i) = ySection i
    simp only [relation, ySection, map_sub, MvPolynomial.map_X, MvPolynomial.map_C, generic]
  rw [hr]
private def rawToJet (I : Ideal Ambient) : CoordinateRing (rootImage I) →+* CoordinateRing I :=
  Ideal.quotientMap I rootIncl le_rfl
private theorem rawToJet_injective (I : Ideal Ambient) : Function.Injective (rawToJet I) :=
  Ideal.quotientMap_injective
private theorem rawToJet_coord (I : Ideal Ambient) (k : Fin 3) :
    rawToJet I (coord (rootImage I) k) = coord I (keep k) := by
  simp [rawToJet, rootIncl]
private theorem eliminate_incl (I : Ideal Ambient) :
    (eliminate I 2).comp (incl Seeds).toRingHom =
      (Polynomial.mapRingHom (rawToJet I)).comp (eliminate (rootImage I) 2) := by
  have hp : (Polynomial.mapRingHom (rawToJet I)).comp (parameter (rootImage I) 2) =
      parameter I 2 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [parameter, rawToJet, rootIncl, MvPolynomial.algebraMap_eq]
      rfl
    · intro k
      fin_cases k
      · simp [parameter]
      · simpa [parameter, show keep (2 : Fin 3) = (2 : Fin 4) from rfl] using
          congrArg Polynomial.C (rawToJet_coord I 2)
  apply MvPolynomial.ringHom_ext
  · intro s
    simpa [eliminate] using (RingHom.congr_fun hp s).symm
  · intro k
    simpa [eliminate] using (congrArg Polynomial.C (rawToJet_coord I k)).symm
private theorem integral_mem_of_incl (I : Ideal Ambient) (f : Integral 3)
    (hf : incl Seeds f ∈ integralIdeal I 2) : f ∈ integralIdeal (rootImage I) 2 := by
  rw [mem_integralIdeal_iff] at hf ⊢
  have h := RingHom.congr_fun (eliminate_incl I) f
  exact (Polynomial.map_eq_zero_iff (rawToJet_injective I)).mp (h.symm.trans hf)
private theorem localize_incl (f : Integral 3) :
    incl SeedField (localize 3 f) = localize 4 (incl Seeds f) :=
  (MvPolynomial.map_rename (algebraMap Seeds SeedField) keep f).symm
private theorem section_le (I : Ideal Ambient) :
    sectionIdeal (rootImage I) 2 ≤ (sectionIdeal I 2).comap (incl SeedField).toRingHom := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change incl SeedField (extendCoeffs 3 p) ∈ sectionIdeal I 2
    rw [← MvPolynomial.map_rename]
    exact (show I.map (extendCoeffs 4) ≤ sectionIdeal I 2 from le_sup_left)
      (Ideal.mem_map_of_mem (extendCoeffs 4) hp)
  · rintro q (rfl : q = ySection (2 : Fin 3))
    change incl SeedField (ySection (2 : Fin 3)) ∈ sectionIdeal I 2
    have hy : incl SeedField (ySection (2 : Fin 3)) = ySection (2 : Fin 4) := by
      simp [ySection, show keep (2 : Fin 3) = (2 : Fin 4) from rfl]
    rw [hy]
    exact (show Ideal.span {ySection (2 : Fin 4)} ≤ sectionIdeal I 2 from le_sup_right)
      (Ideal.mem_span_singleton_self _)
private theorem localized_mem_of_incl (I : Ideal Ambient) (f : Integral 3)
    (hf : localize 4 (incl Seeds f) ∈ sectionIdeal I 2) :
    localize 3 f ∈ sectionIdeal (rootImage I) 2 := by
  rw [← map_integralIdeal] at hf ⊢
  obtain ⟨_, ⟨d, hd, rfl⟩, hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (denominators 4)
      (Over 4) (integralIdeal I 2) (incl Seeds f)).mp hf
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (denominators 3)]
  refine ⟨MvPolynomial.C d, Submonoid.mem_map_of_mem _ hd, ?_⟩
  apply integral_mem_of_incl I
  simpa only [map_mul, MvPolynomial.rename_C] using hmem
private theorem section_mem_of_incl (I : Ideal Ambient) (f : Over 3)
    (hf : incl SeedField f ∈ sectionIdeal I 2) :
    f ∈ sectionIdeal (rootImage I) 2 := by
  obtain ⟨⟨g, m⟩, hm⟩ := IsLocalization.surj
    (M := denominators 3) f
  obtain ⟨d, hd, hdm⟩ := m.property
  have heq : f * MvPolynomial.C (algebraMap Seeds SeedField d) = localize 3 g := by
    simpa only [← hdm, MvPolynomial.algebraMap_def, MvPolynomial.map_C] using hm
  have hg : localize 4 (incl Seeds g) ∈ sectionIdeal I 2 := by
    rw [← localize_incl, ← heq, map_mul]
    exact Ideal.mul_mem_right _ _ hf
  have hu : IsUnit (MvPolynomial.C (σ := Fin 3) (algebraMap Seeds SeedField d)) :=
    (IsLocalization.map_units SeedField (⟨d, hd⟩ : nonZeroDivisors Seeds)).map MvPolynomial.C
  apply (Ideal.mul_unit_mem_iff_mem _ hu).mp
  rw [heq]
  exact localized_mem_of_incl I g hg
private def toJet (I : Ideal Ambient) : RootYSection (rootImage I) →ₐ[SeedField] JetYSection I :=
  Ideal.quotientMapₐ (sectionIdeal I 2) (incl SeedField) (section_le I)
theorem proof : K1_14_2_3_2.c2 := by
  intro I
  refine ⟨toJet I, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply section_mem_of_incl I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [toJet, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk] using hx
end
end K1_14_2_3_2_2
end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
namespace K1_14_2_1_1
noncomputable section
open K1_14 K1_14_2 Polynomial
abbrev OtherSeed := MvPolynomial (Fin 1) FX
abbrev Fixed := Polynomial (Polynomial OtherSeed)
private def seedPerm (i : Fin 2) : Fin 2 ≃ Fin 2 := Equiv.swap i 0
private theorem seedPerm_active (i : Fin 2) : seedPerm i i = 0 :=
  Equiv.swap_apply_left i 0
private def seedView (i : Fin 2) : Seeds ≃ₐ[FX] Polynomial OtherSeed :=
  (MvPolynomial.renameEquiv FX (seedPerm i)).trans (MvPolynomial.finSuccEquiv FX 1)
private theorem seedView_degree (i : Fin 2) (f : Seeds) :
    (seedView i f).natDegree = f.degreeOf i := by
  change (MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (seedPerm i) f)).natDegree = _
  rw [MvPolynomial.natDegree_finSuccEquiv, ← seedPerm_active i]
  exact MvPolynomial.degreeOf_rename_of_injective (seedPerm i).injective i
private theorem seedView_C (i : Fin 2) (a : FX) :
    seedView i (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  change MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (seedPerm i) (MvPolynomial.C a)) = _
  rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
  rfl
private theorem seedView_X (i j : Fin 2) :
    seedView i (MvPolynomial.X j) =
      if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X 0) := by
  change MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (seedPerm i) (MvPolynomial.X j)) = _
  rw [MvPolynomial.rename_X]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, seedPerm_active, MvPolynomial.finSuccEquiv_X_zero]
  · have hj : seedPerm i j ≠ 0 := by
      intro hz
      exact h ((seedPerm i).injective (hz.trans (seedPerm_active i).symm))
    have h1 : seedPerm i j = (0 : Fin 1).succ := by
      apply Fin.ext
      have hjv : (seedPerm i j).val ≠ 0 := fun hz => hj (Fin.ext hz)
      have hb := (seedPerm i j).isLt
      change (seedPerm i j).val = 1
      omega
    rw [ite_eq_right h, h1, MvPolynomial.finSuccEquiv_X_succ]
private theorem seedView_translate (i : Fin 2) (f : Seeds) :
    (translateSeed i f).map (seedView i).toRingHom =
      taylor (Polynomial.X : Polynomial OtherSeed) ((seedView i f).map Polynomial.C) := by
  let lhs := (mapRingHom (seedView i).toRingHom).comp (translateSeed i)
  let rhs := (taylorAlgHom (Polynomial.X : Polynomial OtherSeed)).toRingHom.comp
    ((mapRingHom (Polynomial.C : OtherSeed →+* Polynomial OtherSeed)).comp
      (seedView i).toRingHom)
  suffices h : lhs = rhs from RingHom.congr_fun h f
  apply MvPolynomial.ringHom_ext
  · intro a
    change (translateSeed i (MvPolynomial.C a)).map (seedView i).toRingHom =
      taylor _ ((seedView i (MvPolynomial.C a)).map Polynomial.C)
    simp [translateSeed, seedView_C]
  · intro j
    change (translateSeed i (MvPolynomial.X j)).map (seedView i).toRingHom =
      taylor _ ((seedView i (MvPolynomial.X j)).map Polynomial.C)
    by_cases h : j = i
    · simp [translateSeed, seedView_X, h]
      try ring
    · simp [translateSeed, seedView_X, h]
private theorem seedView_coeff_translate (i : Fin 2) (r : ℕ) (f : Seeds) :
    seedView i ((translateSeed i f).coeff r) = hasseDeriv r (seedView i f) := by
  calc
    _ = ((translateSeed i f).map (seedView i).toRingHom).coeff r := (coeff_map _ _).symm
    _ = _ := by rw [seedView_translate, taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]
private theorem swapped_coeff {A : Type*} [CommSemiring A]
    (F : Polynomial (Polynomial A)) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp, hq]
  | monomial n P =>
    induction P using Polynomial.induction_on' with
    | add P Q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [Polynomial.coeff_monomial, hi, hj]
def view (i : Fin 2) : Jet ≃+* Polynomial Fixed :=
  let inner := ((Polynomial.mapEquiv (seedView i).toRingEquiv).trans
    (Bivariate.swap (R := OtherSeed)).toRingEquiv)
  (Polynomial.mapEquiv inner).trans (Bivariate.swap (R := Polynomial OtherSeed)).toRingEquiv
private theorem view_coeff (i : Fin 2) (F : Jet) (n j k : ℕ) :
    (((view i F).coeff n).coeff j).coeff k = (seedView i ((F.coeff j).coeff k)).coeff n := by
  let inner := ((Polynomial.mapEquiv (seedView i).toRingEquiv).trans
    (Bivariate.swap (R := OtherSeed)).toRingEquiv)
  change (((Bivariate.swap (F.map inner.toRingHom)).coeff n).coeff j).coeff k = _
  rw [swapped_coeff, coeff_map]
  change ((Bivariate.swap ((F.coeff j).map (seedView i).toRingHom)).coeff n).coeff k = _
  rw [swapped_coeff, coeff_map]
  rfl
private theorem coeff_sum_monomial_map {A B : Type*} [Semiring A] [Semiring B]
    (F : Polynomial A) (f : A → B) (h0 : f 0 = 0) (n : ℕ) :
    (F.sum fun k c => monomial k (f c)).coeff n = f (F.coeff n) := by
  classical
  rw [coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    simp [coeff_monomial, Finsupp.single_apply, hkn]
  · intro hn
    rw [notMem_support_iff.mp hn, h0, monomial_zero_right, coeff_zero]
private theorem seedHasse_coeff (i : Fin 2) (r : ℕ) (F : Jet) (j k : ℕ) :
    ((seedHasse i r F).coeff j).coeff k = (translateSeed i ((F.coeff j).coeff k)).coeff r := by
  unfold seedHasse
  rw [coeff_sum_monomial_map, coeff_sum_monomial_map]
  · simp
  · simp
theorem view_seedHasse (i : Fin 2) (r : ℕ) (F : Jet) :
    view i (seedHasse i r F) = hasseDeriv r (view i F) := by
  refine Polynomial.ext fun n => Polynomial.ext fun j => Polynomial.ext fun k => ?_
  rw [view_coeff, seedHasse_coeff, seedView_coeff_translate, hasseDeriv_coeff]
  simp only [hasseDeriv_coeff, coeff_natCast_mul, view_coeff]
theorem view_degree_le (i : Fin 2) (F : Jet) (U : ℕ)
    (hbound : ∀ j k, ((F.coeff j).coeff k).totalDegree ≤ U) :
    (view i F).natDegree ≤ U := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  refine Polynomial.ext fun j => Polynomial.ext fun k => ?_
  rw [view_coeff]
  simp only [Polynomial.coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  rw [seedView_degree]
  exact ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hbound j k)).trans_lt hn
theorem exists_view_degree_pos (F : Jet) (hf : UsesSeed F) :
    ∃ i : Fin 2, 0 < (view i F).natDegree := by
  obtain ⟨j, k, h⟩ := hf
  obtain ⟨d, hd, hp⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra! hzero
    have hz : d = 0 := Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hzero i)
    simp [hz] at hp
  have hseed : 0 < (seedView i ((F.coeff j).coeff k)).natDegree := by
    rw [seedView_degree]
    exact hi.trans_le (MvPolynomial.monomial_le_degreeOf i hd)
  refine ⟨i, hseed.trans_le (le_natDegree_of_ne_zero ?_)⟩
  intro hz
  have hc := view_coeff i F (seedView i ((F.coeff j).coeff k)).natDegree j k
  rw [hz, Polynomial.coeff_zero, Polynomial.coeff_zero] at hc
  have hn : seedView i ((F.coeff j).coeff k) ≠ 0 := by
    intro hn
    simp [hn] at hseed
  exact (leadingCoeff_ne_zero.mpr hn) hc.symm
end
end K1_14_2_1_1
end
section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
namespace K1_14_2_1_1
noncomputable section
open K1 K1_14 Polynomial
theorem dvd_pow_of_dvd_hasse {A : Type*} [CommRing A] {g f : Polynomial A}
    (hg : Prime g) (hd : ¬ g ∣ g.derivative) (e : ℕ)
    (hall : ∀ r < e, g ∣ hasseDeriv r f) : g ^ e ∣ f := by
  let I : Ideal (Polynomial A) := Ideal.span ({g} : Set (Polynomial A))
  let : I.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg
  let q := Ideal.Quotient.mk I
  have hq (s : Polynomial A) : q s = 0 ↔ g ∣ s :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let shift : Polynomial A →+* Polynomial (Polynomial A ⧸ I) :=
    (taylorAlgHom (q Polynomial.X)).toRingHom.comp (mapRingHom (q.comp Polynomial.C))
  have hcoeff (s : Polynomial A) (r : ℕ) :
      (shift s).coeff r = q (hasseDeriv r s) := by
    change (taylor (q Polynomial.X) (s.map (q.comp Polynomial.C))).coeff r = _
    rw [taylor_coeff, hasseDeriv_map, eval_map, ← Polynomial.hom_eval₂, eval₂_C_X]
  have hzero (s : Polynomial A) : (shift s).coeff 0 = q s := by
    rw [hcoeff, hasseDeriv_zero']
  have hone : (shift g).coeff 1 ≠ 0 := by
    rw [hcoeff, hasseDeriv_one']
    exact mt (hq _).mp hd
  obtain ⟨T, hT⟩ : (Polynomial.X : Polynomial (Polynomial A ⧸ I)) ∣ shift g := by
    rw [Polynomial.X_dvd_iff, hzero]
    exact (hq g).mpr (dvd_refl g)
  have hT0 : T.coeff 0 ≠ 0 := by
    rw [hT, Polynomial.coeff_X_mul T 0] at hone
    exact hone
  have horder (a : ℕ) (s : Polynomial A) :
      (shift (g ^ a * s)).coeff a = T.coeff 0 ^ a * (shift s).coeff 0 := by
    rw [map_mul, map_pow, hT, mul_pow]
    have hprod : (Polynomial.X ^ a * T ^ a) * shift s =
        (T ^ a * shift s) * Polynomial.X ^ a := by ac_rfl
    rw [hprod]
    calc
      _ = (T ^ a * shift s).coeff 0 := by
        simpa only [Nat.zero_add] using Polynomial.coeff_mul_X_pow (T ^ a * shift s) a 0
      _ = _ := by
        change constantCoeff (T ^ a * shift s) = constantCoeff T ^ a * constantCoeff (shift s)
        rw [map_mul, map_pow]
  induction e with
  | zero => simp
  | succ a ih =>
    obtain ⟨s, hs⟩ := ih (fun r hr => hall r (Nat.lt_succ_of_lt hr))
    have hz := (hq _).mpr (hall a (Nat.lt_succ_self a))
    rw [hs, ← hcoeff, horder, hzero] at hz
    have hdiv := (hq s).mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hT0))
    obtain ⟨t, ht⟩ := hdiv
    exact ⟨t, by rw [hs, ht, pow_succ, mul_assoc]⟩
theorem derivative_not_dvd {A : Type*} [CommRing A] [IsDomain A] {q : ℕ} [CharP A q]
    (g : Polynomial A) (hpos : 0 < g.natDegree) (hsmall : g.natDegree < q) :
    ¬ g ∣ g.derivative := by
  have hc : (g.natDegree : A) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff A q _).mp hz))
  have hlead : g.leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    intro hz
    simp [hz] at hpos
  have hcoeff : g.derivative.coeff (g.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
    exact mul_ne_zero hlead hc
  have hn : g.derivative ≠ 0 := by
    intro hz
    exact hcoeff (by simp [hz])
  intro hdiv
  exact (not_le_of_gt (natDegree_derivative_lt hpos.ne')) (natDegree_le_of_dvd hdiv hn)
theorem proof : K1_14_2_1.c1 := by
  intro G P R U e hG _ hmove hP hGP hsmall hcaps hhasse
  obtain ⟨i, hpos⟩ := exists_view_degree_pos G hmove
  have hbound : (view i G).natDegree < p :=
    ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hGP)
      ((view i).map_ne_zero_iff.mpr hP)).trans (view_degree_le i P U hcaps)).trans_lt hsmall
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP OtherSeed p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
  have hirr : Irreducible (view i G) := (MulEquiv.irreducible_iff (view i)).mpr hG
  have hprime : Prime (view i G) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  apply (map_dvd_iff (view i)).mp
  rw [map_pow]
  apply dvd_pow_of_dvd_hasse hprime (derivative_not_dvd _ hpos hbound)
  intro r hr
  rw [← view_seedHasse]
  exact (map_dvd_iff (view i)).mpr (hhasse i r hr)
end
end K1_14_2_1_1
end
section
namespace K1_14_3R_1
open K1_14_3 Polynomial
theorem fibre_pow_of_hasse (F : FibreJet) (y v : SeedClosure) (k : ℕ)
    (h : ∀ a b : ℕ, a + b < k →
      (hasseDeriv a ((hasseDeriv b F).eval (C v))).eval y = 0) :
    F ∈ fibrePoint y v ^ k := by
  let I := fibrePoint y v
  let yDiff := Polynomial.X (R := SeedClosure) - C y
  let vDiff := Polynomial.X (R := Polynomial SeedClosure) - C (C v)
  have hY : C yDiff ∈ I := Ideal.subset_span (by simp [yDiff])
  have hV : vDiff ∈ I := Ideal.subset_span (by simp [vDiff])
  suffices hsum : (taylor (C v) F).sum (fun b B => C B * vDiff ^ b) ∈ I ^ k by
    simpa only [vDiff, sum_taylor_eq] using hsum
  unfold Polynomial.sum
  apply Ideal.sum_mem
  intro b _
  let B := (taylor (C v) F).coeff b
  change C B * vDiff ^ b ∈ I ^ k
  have hB : (taylor y B).sum (fun a c => C c * yDiff ^ a) = B :=
    sum_taylor_eq B y
  rw [← hB]
  unfold Polynomial.sum
  rw [map_sum, Finset.sum_mul]
  apply Ideal.sum_mem
  intro a _
  rw [map_mul, map_pow, mul_assoc]
  by_cases hab : a + b < k
  · have hc : (taylor y B).coeff a = 0 := by
      simpa only [B, taylor_coeff] using h a b hab
    simp [hc]
  · apply Ideal.mul_mem_left
    apply Ideal.pow_le_pow_right (le_of_not_gt hab)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hY a) (Ideal.pow_mem_pow hV b)
end K1_14_3R_1
end
end
end UnitLegacyPart158
