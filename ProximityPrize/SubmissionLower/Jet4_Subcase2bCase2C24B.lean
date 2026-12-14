import ProximityPrize.SubmissionLower.Jet4_Case2C
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGeom
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4

set_option autoImplicit false
set_option Elab.async false

namespace Koala6978.Jet4.Subcase2bCase2C24B

noncomputable section

open Koala6978.Jet4.Case2C
section DivisorsPart2

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

open Polynomial Finset MvPolynomial
open P3 (K I node)
open K1_13 (Geom Row Shape shape InBox embed extend atJet jet OnFactor OrderAt indexDegree
  chart ceilDiv taylorLength)
open K1_13_6 (GeoJets GeoField GenericField toGeneric genericCoeffs evalGeneric separant partialFlow
  flowNumerator intersectionIdeal divisorIdeal cycleLength CanonicalChart Invariant markIdeal Pieces
  CurveSections SurfaceSections jetNumerator eval_jetNumerator membershipTest nextTest)
open K1_13_6_3 (CoeffRing CoeffIdeal JetIdeal FreshCoeffRing dimension extendIdeal freshJetMap
  freshImage FreshBirational FreshRegular SimpleCut Integrated
  componentConstants onComponent JetField coeffPoint markPoint marksOn mem_marksOn
  degreeAllowance degreeAllowance_pos piecesOf mem_piecesOf piecesOf_le_degree
  curveSections_of_prime surfaceSections_of_prime valueCut valueCut_degree valueCut_eval
  geomConstants genericArgument jetLinear coefficientKernel trajectory)
open K1_13_6_3_2 (chartTaylor componentRow)
open K1_13_7 (LowerCaps RegularAt)
open K1_13_7_2 (LiftedSurface liftLower lowerFlow eval_liftLower ThreefoldSections ThreefoldPieces)
open K1_13_7_2_5 (wholeComponents properComponents)
open Koala6978.Jet4 (Messages6978)
open scoped BigOperators Polynomial WithZero

/-! ### 6.1 Threefold Incidence Capacity & Prime Threefold Sections -/

private theorem proper_cut_78 {Γ : Finset K} {s : K → Polynomial K} {A : CoeffIdeal} {x a : K}
    (hdegree : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength)
    (hpoints : ∀ γ ∈ Γ, markPoint s γ ∈ zeroLocus Geom A)
    (hmiss : ∃ γ ∈ Γ, (s γ).eval x ≠ a) : valueCut x a ∉ A := by
  obtain ⟨γ, hγ, hne⟩ := hmiss
  exact fun hmem => hne ((valueCut_eval (hdegree γ hγ)).mp (hpoints γ hγ _ hmem))

private theorem mark_on_cut_78 {s : K → Polynomial K} {A : CoeffIdeal} {x a γ : K}
    (hdegree : (s γ).natDegree < taylorLength) (hpoint : markPoint s γ ∈ zeroLocus Geom A)
    (hvalue : (s γ).eval x = a) :
    markPoint s γ ∈ zeroLocus Geom (A ⊔ Ideal.span {valueCut x a}) :=
  mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoint, (valueCut_eval hdegree).mpr hvalue⟩

private theorem threefoldSections_of_prime_78 {Γ : Finset K} {s : K → Polynomial K} {A : CoeffIdeal}
    (hp : A.IsPrime) (hdim : dimension A = 3)
    (hdegree : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength)
    (hdistinct : Set.InjOn (markPoint s) (Γ : Set K))
    (hpoints : ∀ γ ∈ Γ, markPoint s γ ∈ zeroLocus Geom A) :
    ThreefoldSections Γ s (degreeAllowance A) := by
  classical
  let _ := hp
  intro x a hmiss
  let H := Γ.filter fun γ => (s γ).eval x = a
  let J := A ⊔ Ideal.span {valueCut x a}
  let T := J.minimalPrimesFinset.filter fun B => (marksOn H s B).Nonempty
  have hproper := proper_cut_78 hdegree hpoints hmiss
  have hsubset (B : CoeffIdeal) (_ : B ∈ T) : marksOn H s B ⊆ H :=
    fun _ h => (mem_marksOn.mp h).1
  have hprime (B : CoeffIdeal) (hB : B ∈ T) : J.IsMinimalPrime B :=
    Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hB).1
  refine ⟨piecesOf T (marksOn H s) hsubset, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨hΓ, hvalue⟩ := Finset.mem_filter.mp hγ
    have hzero : markPoint s γ ∈ zeroLocus Geom J :=
      mark_on_cut_78 (hdegree γ hΓ) (hpoints γ hΓ) hvalue
    obtain ⟨B, hB, hxB⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus
      J (1 : CoeffRing) _ hzero (by simp)
    have hmarks : γ ∈ marksOn H s B := mem_marksOn.mpr ⟨hγ, hxB⟩
    exact mem_piecesOf.mpr ⟨B, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr
      (Ideal.mem_retainedMinimalPrimes.mp hB).1, ⟨γ, hmarks⟩⟩, hmarks⟩
  · intro i
    let B := T.equivFin.symm i
    have hm := hprime B B.property
    have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hproper hm
    change dimension (B : CoeffIdeal) + 1 = dimension A at hd
    have hdimB : dimension (B : CoeffIdeal) = 2 := by omega
    apply surfaceSections_of_prime hm.isPrime hdimB
    · exact fun γ hγ => hdegree γ (Finset.mem_filter.mp (mem_marksOn.mp hγ).1).1
    · exact hdistinct.mono fun γ hγ => (Finset.mem_filter.mp (mem_marksOn.mp hγ).1).1
    · exact fun _ hγ => (mem_marksOn.mp hγ).2
  · intro i
    let B := T.equivFin.symm i
    exact degreeAllowance_pos (hprime B B.property).isPrime
      (Finset.mem_filter.mp B.property).2
  · apply Nat.le_floor
    have hsum := principalCut_sum_affineDegree_minimalPrimes_le hproper (valueCut_degree x a)
    exact piecesOf_le_degree.trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun B _ _ => affineDegree_nonneg B).trans
      (by simpa only [Nat.cast_one, one_mul] using hsum))

/-! ### 6.2 Whole-Component Properties, `SimpleCut` Invariance, and Integration of `f` -/

private theorem generic_degree_le_78 (g : Row 4) : (toGeneric g).totalDegree ≤ g.totalDegree := by
  rw [toGeneric, MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

private theorem generic_ne_zero_78 {f : Row 4} (hf : Irreducible f) : toGeneric f ≠ 0 := by
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  exact (map_ne_zero_iff (MvPolynomial.map genericCoeffs) (MvPolynomial.map_injective _ hinj)).mpr
    hf.ne_zero

private theorem whole_dimension_78 {f : Row 4} {component : JetIdeal} (hf : Irreducible f)
    (hZ : (Ideal.span {toGeneric f}).IsMinimalPrime component) : dimension component = 3 := by
  have h := natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton
    (generic_ne_zero_78 hf) hZ
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  change dimension component + 1 = 4 at h
  omega

private theorem whole_sum_78 {f : Row 4} (hf : Irreducible f) :
    ∑ component ∈ wholeComponents f, affineDegree component ≤ ((shape f).chamber.b : ℚ) := by
  have hn : toGeneric f ∉ (⊥ : JetIdeal) := fun h => generic_ne_zero_78 hf (Ideal.mem_bot.mp h)
  have hd : (toGeneric f).totalDegree ≤ (shape f).chamber.b :=
    (generic_degree_le_78 f).trans (Nat.le_max_left _ _)
  simpa only [wholeComponents, bot_sup_eq, affineDegree_bot, mul_one] using
    principalCut_sum_affineDegree_minimalPrimes_le (P := (⊥ : JetIdeal)) hn hd

private theorem whole_invariant_78 {f : Row 4} (hf : Irreducible f) {P : JetIdeal}
    (hP : (Ideal.span {toGeneric f}).IsMinimalPrime P) : Invariant f P := by
  let : P.IsPrime := hP.isPrime
  have hmem : toGeneric f ∈ P := hP.le (Ideal.subset_span (Set.mem_singleton _))
  have hne : P ≠ ⊥ := fun h => generic_ne_zero_78 hf (Ideal.mem_bot.mp (h ▸ hmem))
  have hheight : P.height = 1 := by
    apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
    exact Order.one_le_iff_ne_zero.mpr (fun h => hne (Ideal.height_eq_zero_iff_eq_bot.mp h))
  obtain ⟨r, hrP, hr⟩ := hP.isPrime.exists_mem_prime_of_ne_bot hne
  have he := P.eq_span_singleton_of_height_eq_one hheight hrP hr
  have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp (he ▸ hmem)
  obtain ⟨a, ha, haeq⟩ := K1_13_7_2_1.comap_span_prime hr hf.ne_zero hrf
  have hc : P.comap (MvPolynomial.map genericCoeffs) = Ideal.span {a} := by
    rw [he]; exact haeq
  have had : a ∣ f := Ideal.mem_span_singleton.mp (hc ▸ (show f ∈ P.comap (MvPolynomial.map genericCoeffs) from hmem))
  have hassoc := ha.irreducible.associated_of_dvd hf had
  have hcontr : P.comap (MvPolynomial.map genericCoeffs) = Ideal.span {f} :=
    hc.trans (le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd')
      (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd))
  intro Q hQ
  have hQmem : Q ∈ Ideal.span {f} := hcontr ▸ hQ
  obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.mp hQmem
  change flowNumerator f (f * R) ∈ P.comap (MvPolynomial.map genericCoeffs)
  rw [hcontr, K1_13_7_2_1.flow_mul, K1_13_7_2_1.flow_self, mul_zero, add_zero,
    Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private theorem simple_saturation_78 (g : Row 4) (surface P : JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo, ∃ t ∉ P.comap K1_13_6_3_1.sepToGeo,
      t * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔
        Ideal.span {K1_13_6_3_1.rowToSep (membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets :=
    MvPolynomial.algebraMvPolynomial (R := K1_13_6_3_1.SepField) (S := GeoField)
  have : P.IsPrime := hsimple.minimal.isPrime
  let q := P.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : P.LiesOver q := ⟨rfl⟩
  let A := Localization.AtPrime q
  let B := Localization.AtPrime P
  let _ : Algebra A B := Localization.AtPrime.algebraOfLiesOver q P
  have : Module.Flat K1_13_6_3_1.SepJets GeoJets := P0_9_6_3.flat_sepToGeo
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom q P K1_13_6_3_1.sepToGeo rfl)
    infer_instance
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal K1_13_6_3_1.SepJets :=
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
    rw [Ideal.map_sup, hdesc, Ideal.map_span, Set.image_singleton,
      K1_13_6_3_1.sepToGeo_rowToSep, divisorIdeal]
  have hJB : (J.map (algebraMap K1_13_6_3_1.SepJets A)).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_eq K1_13_6_3_1.SepJets GeoJets B, ← Ideal.map_map, hJ]
    exact P0_9_6_3.map_eq_maximal_of_length_one _ P hsimple.one
  intro x hx
  have hxB : algebraMap A B (algebraMap K1_13_6_3_1.SepJets A x) ∈ IsLocalRing.maximalIdeal B := by
    rw [← IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets A B,
      IsScalarTower.algebraMap_apply K1_13_6_3_1.SepJets GeoJets B,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx
  rw [← hJB] at hxB
  have hxA : algebraMap K1_13_6_3_1.SepJets A x ∈ J.map (algebraMap K1_13_6_3_1.SepJets A) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B)
      (J.map (algebraMap K1_13_6_3_1.SepJets A))]
    exact hxB
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A J x).mp hxA

private theorem simpleCut_invariant_78 {f Q : Row 4} {surface P : JetIdeal}
    (hz : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hlen : cycleLength (intersectionIdeal f Q) surface hz.isPrime < (K1.p : ℕ∞))
    (hsep : toGeneric (separant f) ∉ surface)
    (hI : Invariant f surface)
    (hcut : SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (membershipTest f)
  have : T.IsPrime := hz.isPrime.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hz.isPrime hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_78 f surface P (K1_13_6_3_1_1.proof f Q surface hz hlen) hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.next
  change K1_13_6_3_1.rowToSep (jetNumerator f (taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD taylorLength] at hnext
  change s * D e - (↑(2 * taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
  have hDe : D e ∈ q :=
    (‹q.IsPrime›.mem_or_mem ((q.sub_mem_iff_left (q.mul_mem_left _ he)).mp hnext)).resolve_left hs'
  intro U hU
  have hU' : K1_13_6_3_1.rowToSep U ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep U) ∈ P
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hflow : D (K1_13_6_3_1.rowToSep U) ∈ q :=
    P0_9_6_3.stable_of_simple_cut T q hle D hstable he hDe hsat _ hU'
  rw [← K1_13_6_3_1.sepToGeo_rowToSep]
  change K1_13_6_3_1.rowToSep (flowNumerator f U) ∈ q
  exact (hD U) ▸ hflow

private theorem fresh_mem_of_points_78 {A : CoeffIdeal} (hA : A.IsPrime)
    (T : Polynomial CoeffRing)
    (hT : ∀ a ∈ zeroLocus Geom A, T.map (MvPolynomial.eval a) = 0) :
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument) T ∈
      extendIdeal A := by
  have hc (n : ℕ) : T.coeff n ∈ A := by
    rw [← hA.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Geom)]
    intro a ha
    change MvPolynomial.eval a (T.coeff n) = 0
    rw [← Polynomial.coeff_map, hT a ha, Polynomial.coeff_zero]
  let ev : Polynomial CoeffRing →+* FreshCoeffRing :=
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
  change ev T ∈ extendIdeal A
  rw [congrArg ev T.as_sum_range, map_sum]
  apply Ideal.sum_mem
  intro n _
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))

private def universalPoly78 : Polynomial CoeffRing :=
  ∑ j : Fin taylorLength, Polynomial.monomial j.val (MvPolynomial.X j)

private def universalJets78 (R : Row 4) : Polynomial CoeffRing :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : Geom →+* CoeffRing))
    (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPoly78) R

private def pointPoly78 (a : Fin taylorLength → Geom) : Polynomial Geom :=
  ∑ j : Fin taylorLength, Polynomial.monomial j.val (a j)

private theorem pointPoly78_degree (a : Fin taylorLength → Geom) :
    (pointPoly78 a).natDegree < taylorLength := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ (n := taylorLength - 1) _ ?_) (by decide)
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_pred_of_lt j.isLt)

private theorem pointPoly78_coeff (a : Fin taylorLength → Geom) (i : Fin taylorLength) :
    (pointPoly78 a).coeff i.val = a i := by
  classical
  simp only [pointPoly78, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_monomial]
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    simp [Polynomial.coeff_monomial, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem map_universalJets78 (a : Fin taylorLength → Geom) (R : Row 4) :
    (universalJets78 R).map (MvPolynomial.eval a) = atJet R (pointPoly78 a) := by
  have hU : universalPoly78.map (MvPolynomial.eval a) = pointPoly78 a := by
    rw [← Polynomial.coe_mapRingHom]
    simp only [universalPoly78, pointPoly78, map_sum, Polynomial.coe_mapRingHom,
      Polynomial.map_monomial, MvPolynomial.eval_X]
  rw [← Polynomial.coe_mapRingHom, universalJets78, MvPolynomial.hom_eval₂, atJet]
  refine congrArg₂ (fun f g => MvPolynomial.eval₂ f g R) ?_ ?_
  · rw [Polynomial.mapRingHom_comp]
    have h : (MvPolynomial.eval a).comp (MvPolynomial.C : Geom →+* CoeffRing) = RingHom.id Geom :=
      RingHom.ext fun x => MvPolynomial.eval_C x
    rw [h, Polynomial.mapRingHom_id]
  · funext i
    simp only [Polynomial.coe_mapRingHom, ← Polynomial.hasseDeriv_map, hU, jet]

private theorem evaluateFresh_universalJets78 (R : Row 4) :
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
      (universalJets78 R) = freshJetMap (toGeneric R) := by
  let ev : Polynomial CoeffRing →+* FreshCoeffRing :=
    Polynomial.eval₂RingHom (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
  have hhasse (i : ℕ) : ev (Polynomial.hasseDeriv i universalPoly78) = jetLinear genericArgument i := by
    classical
    simp only [universalPoly78, map_sum, jetLinear]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.hasseDeriv_monomial]
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_natCast, MvPolynomial.map_X, map_pow]
    ac_rfl
  change (ev.comp (MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPoly78))) R =
    (freshJetMap.comp (MvPolynomial.map genericCoeffs)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, freshJetMap, ev]
    change Polynomial.eval₂ (MvPolynomial.map geomConstants) (MvPolynomial.C genericArgument)
        (a.map MvPolynomial.C) = MvPolynomial.C (genericCoeffs a)
    have hm : (MvPolynomial.map geomConstants).comp (MvPolynomial.C : Geom →+* CoeffRing) =
        (MvPolynomial.C : GeoField →+* FreshCoeffRing).comp geomConstants :=
      RingHom.ext fun x => by simp
    rw [Polynomial.eval₂_map, hm, ← Polynomial.hom_eval₂]
    have hx : Polynomial.eval₂RingHom geomConstants genericArgument = genericCoeffs :=
      Polynomial.ringHom_ext (fun b => Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)
    change MvPolynomial.C ((Polynomial.eval₂RingHom geomConstants genericArgument) a) = _
    rw [hx]
  · intro i
    simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      freshJetMap] using hhasse i.val

private theorem point_chart_78 {A : CoeffIdeal} {g : Row 4}
    (hg : toGeneric g ∈ freshImage A) {a : Fin taylorLength → Geom}
    (ha : a ∈ zeroLocus Geom A) : atJet g (pointPoly78 a) = 0 := by
  let fp : FreshCoeffRing →+* GeoField := MvPolynomial.eval (geomConstants ∘ a)
  have hfp_comp : fp.comp (MvPolynomial.map geomConstants) = geomConstants.comp (MvPolynomial.eval a) := by
    apply MvPolynomial.ringHom_ext <;> intro b <;> simp [fp]
  have hfp_ev : fp.comp (Polynomial.eval₂RingHom (MvPolynomial.map geomConstants)
      (MvPolynomial.C genericArgument)) =
      genericCoeffs.comp (Polynomial.mapRingHom (MvPolynomial.eval a)) := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact RingHom.congr_fun hfp_comp b
    · simp [fp, genericArgument]
  have hker : extendIdeal A ≤ RingHom.ker fp := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change (fp.comp (MvPolynomial.map geomConstants)) b = 0
    have h0 : MvPolynomial.eval a b = 0 := ha b hb
    rw [hfp_comp, RingHom.comp_apply, h0, map_zero]
  change freshJetMap (toGeneric g) ∈ extendIdeal A at hg
  rw [← evaluateFresh_universalJets78] at hg
  have hz := hker hg
  change (fp.comp _) (universalJets78 g) = 0 at hz
  rw [hfp_ev, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_universalJets78] at hz
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  exact hinj (hz.trans (map_zero _).symm)

private theorem mem_freshImage_membershipTest_78 {A : CoeffIdeal} (hA : A.IsPrime) {f : Row 4}
    (hf : toGeneric f ∈ freshImage A) : toGeneric (membershipTest f) ∈ freshImage A := by
  change freshJetMap (toGeneric (membershipTest f)) ∈ extendIdeal A
  rw [← evaluateFresh_universalJets78]
  apply fresh_mem_of_points_78 hA
  intro a ha
  rw [map_universalJets78, membershipTest, eval_jetNumerator _ _ (point_chart_78 hf ha),
    Polynomial.iterate_derivative_eq_zero (pointPoly78_degree a), mul_zero]

private theorem integrate_f_tw {f : Row 4} (htw : K1_13.TrueWeightLE f 544035498)
    {P : JetIdeal} (hp : P.IsPrime)
    (hfP : toGeneric f ∈ P) (hsepP : toGeneric (separant f) ∉ P)
    (hmemP : toGeneric (membershipTest f) ∈ P) (hinvP : Invariant f P) :
    ∃ A : CoeffIdeal,
      A.IsPrime ∧ (extendIdeal A).IsPrime ∧ FreshBirational A ∧
      dimension (freshImage A) = dimension A ∧
      freshImage A ≤ P ∧ toGeneric f ∈ freshImage A ∧
      toGeneric (separant f) ∉ freshImage A ∧
      toGeneric (membershipTest f) ∈ freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < taylorLength → P ≤ markIdeal S →
        atJet (separant f) S ≠ 0 → coeffPoint S ∈ zeroLocus Geom A := by
  let _ : P.IsPrime := hp
  let e := K1_13_6_3_2.rowAt P
  let x := K1_13_6_3_2.abscissa e
  let y := K1_13_6_3_2.jetCoordinate e 0
  let k := K1_13_6_3_2.toComponent P
  obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof f P hp hfP hsepP hinvP
  have hs : e (separant f) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
  have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[taylorLength]) y = 0 := by
    have hz := (K1_13_6_3_2.rowAt_eq_zero P (membershipTest f)).mpr hmemP
    change e (jetNumerator f taylorLength) = 0 at hz
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e f D haction] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
  have hcanon : chartTaylor e f = K1_13_6_3_2.differentialTaylor D x y := by
    unfold chartTaylor K1_13_6_3_2.differentialTaylor
    apply congrArg (K1_13_6_3_2.fromTaylor (M := taylorLength) x)
    funext i
    unfold K1_13_6_3_2.dividedIterate
    rw [K1_13_6_3_2.jetNumerator_eq_iterate e f D haction,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k = chartTaylor (componentRow P) f := by
    rw [← hcanon]
    exact P0_9_6_3_1.chartTaylor_toComponent P f
  have hdeg : (chartTaylor (componentRow P) f).natDegree < taylorLength := by
    rw [← hmap]
    exact Polynomial.natDegree_map_le.trans_lt
      (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
  have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
    P0_9_6_3_1.initial_dividedIterate e D hshift i
  have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = componentConstants P :=
    RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
  have htraj : trajectory (componentConstants P) f (chartTaylor (componentRow P) f) = 0 := by
    have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
        (fun i => K1_13_6_3_2.dividedIterate D y i.val) f = 0 := by
      simp only [hinitial]
      exact (P0_9_6_3_1.rowAt_eval P f).trans ((K1_13_6_3_2.rowAt_eq_zero P f).mpr hfP)
    have hh := congrArg (fun U : Polynomial (K1_13_6_3_2.ContractedField P) => U.map k)
      (K1_13_6_3_2_2.proof (K1_13_6_3_2.ContractedField P) D x y hx hM f 544035498
        htw (by decide) hzero)
    rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
    exact hh
  have hjet (i : Fin 4) :
      (Polynomial.hasseDeriv i.val (chartTaylor (componentRow P) f)).eval
        (onComponent P (MvPolynomial.C genericArgument)) = onComponent P (MvPolynomial.X i) := by
    rw [← hmap]
    change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
      (onComponent P (MvPolynomial.C genericArgument)) = _
    rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
    change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
    rw [Polynomial.eval_map_apply]
    have hT := K1_13_6_3_2.fromTaylor_hasse x
      (fun j : Fin taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
      (i.castLE (by decide : 4 ≤ taylorLength))
    change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
      K1_13_6_3_2.dividedIterate D y i.val at hT
    rw [hT, hinitial]
    exact K1_13_6_3_2.toComponent_jetCoordinate P i
  let U := chartTaylor (componentRow P) f
  let A := coefficientKernel (componentConstants P) U
  have hspec := K1_13_6_3_2_3.proof f P hfP hsepP
  have hint : @Integrated f f f P hp U := ⟨hdeg, hjet, htraj, htraj, htraj, hspec⟩
  have hAprime : A.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
  obtain ⟨_, hfresh_le, hfA, hsepA⟩ := K1_13_6_3_3.trajectory_to_fresh hint hsepP
  have hbir : FreshBirational A :=
    P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hfA hsepA
  have hdim_eq : dimension (freshImage A) = dimension A :=
    (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hfA hsepA).trans hAdim_ext
  have hmemA : toGeneric (membershipTest f) ∈ freshImage A :=
    mem_freshImage_membershipTest_78 hAprime hfA
  exact ⟨A, hAprime, hAe, hbir, hdim_eq, hfresh_le, hfA, hsepA, hmemA, hspec⟩

private theorem le_of_freshImage_le_78 {f : Row 4} {A B : CoeffIdeal}
    (hA : A.IsPrime) (hAe : (extendIdeal A).IsPrime)
    (hB : B.IsPrime) (hBe : (extendIdeal B).IsPrime)
    (hfB : toGeneric f ∈ freshImage B) (hsepB : toGeneric (separant f) ∉ freshImage B)
    (hfA : toGeneric f ∈ freshImage A) (hsepA : toGeneric (separant f) ∉ freshImage A)
    (hle : freshImage B ≤ freshImage A) : B ≤ A := by
  obtain ⟨_, _, hAc⟩ := K1_13_6_3_3_1.proof A hA
  obtain ⟨_, _, hBc⟩ := K1_13_6_3_3_1.proof B hB
  rw [← hAc, ← hBc]
  apply Ideal.comap_mono
  intro h hh
  have hrec : ∀ p : FreshCoeffRing, ∃ (u : GeoJets) (e : ℕ),
      ∀ D : CoeffIdeal, D.IsPrime → (extendIdeal D).IsPrime →
        toGeneric f ∈ freshImage D → toGeneric (separant f) ∉ freshImage D →
        p * freshJetMap (toGeneric (separant f)) ^ e - freshJetMap u ∈ extendIdeal D := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C a, 0, fun D _ _ _ _ => ?_⟩
      simp [freshJetMap]
    | add p p' ih ih' =>
      obtain ⟨u, e, hu⟩ := ih
      obtain ⟨v, d, hv⟩ := ih'
      let s := toGeneric (separant f)
      refine ⟨u * s ^ d + v * s ^ e, e + d, fun D hDp hDe hg hs => ?_⟩
      let q := Ideal.Quotient.mk (extendIdeal D)
      have hu' := Ideal.Quotient.eq_zero_iff_mem.mpr (hu D hDp hDe hg hs)
      have hv' := Ideal.Quotient.eq_zero_iff_mem.mpr (hv D hDp hDe hg hs)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (p * freshJetMap s ^ e - freshJetMap u) = 0 at hu'
      change q (p' * freshJetMap s ^ d - freshJetMap v) = 0 at hv'
      change q ((p + p') * freshJetMap s ^ (e + d) - freshJetMap (u * s ^ d + v * s ^ e)) = 0
      simp only [map_add, map_mul, map_sub, map_pow, pow_add] at hu' hv' ⊢
      linear_combination q (freshJetMap s) ^ d * hu' + q (freshJetMap s) ^ e * hv'
    | mul_X p i ih =>
      obtain ⟨u, e, hu⟩ := ih
      obtain ⟨v, d, hv⟩ := K1_13_6_3_3_2.proof f i
      let s := toGeneric (separant f)
      refine ⟨u * v, e + d, fun D hDp hDe hg hs => ?_⟩
      let q := Ideal.Quotient.mk (extendIdeal D)
      have hu' := Ideal.Quotient.eq_zero_iff_mem.mpr (hu D hDp hDe hg hs)
      have hv' := Ideal.Quotient.eq_zero_iff_mem.mpr (hv D hDp hDe hg hs)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (p * freshJetMap s ^ e - freshJetMap u) = 0 at hu'
      change q (MvPolynomial.X i * freshJetMap s ^ d - freshJetMap v) = 0 at hv'
      change q ((p * MvPolynomial.X i) * freshJetMap s ^ (e + d) - freshJetMap (u * v)) = 0
      simp only [map_mul, map_sub, map_pow, pow_add, sub_eq_zero] at hu' hv' ⊢
      calc
        _ = (q p * q (freshJetMap s) ^ e) * (q (MvPolynomial.X i) * q (freshJetMap s) ^ d) := by ac_rfl
        _ = _ := by rw [hu', hv']
  obtain ⟨u, e, hrel⟩ := hrec h
  let s := freshJetMap (toGeneric (separant f))
  have hdiffB : h * s ^ e - freshJetMap u ∈ extendIdeal B := hrel B hB hBe hfB hsepB
  have hdiffA : h * s ^ e - freshJetMap u ∈ extendIdeal A := hrel A hA hAe hfA hsepA
  have huB : u ∈ freshImage B :=
    ((extendIdeal B).sub_mem_iff_right (Ideal.mul_mem_right (s ^ e) _ hh)).1 hdiffB
  have huA : freshJetMap u ∈ extendIdeal A := hle huB
  have hns : s ^ e ∉ extendIdeal A := fun hp => hsepA (hAe.mem_of_pow_mem e hp)
  exact (hAe.mem_or_mem (((extendIdeal A).sub_mem_iff_left huA).1 hdiffA)).resolve_right hns

/-! ### 6.3 `surface_degree_bound_78` (`dim A = 2`, at `K1_13.taylorLength = 133,672`) -/

private theorem surface_boundary_degree_78 : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp embed).injective K1.p
  have hdeg : D.polynomial.natDegree < taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : genericArgument ≠ 0 := by
    have hinj : Function.Injective genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp
        (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
  have hcoeff : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients =
      ∑ i, B.multiplicity i *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.poleOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value D.coefficients =
          ∑ i, B.multiplicity i * K1_13_6_3_5_3.poleOrder v.value (z i) := (hv v).1
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).1)
  have hjet : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ =
      ∑ i, min (B.multiplicity i) 2 *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.zeroOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value r₃ =
          ∑ i, min (B.multiplicity i) 2 * K1_13_6_3_5_3.zeroOrder v.value (z i) := (hv v).2
    unfold K1_13_6_3_5_3.tupleHeight
    simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).2.1)
  have hmore : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ ≤
      K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ :=
    K1_13_6_3_5_3.tupleHeight_le_of_inclusion hdivD r₃ r₄ (Fin.castLE (by decide : 3 ≤ 4))
      (fun _ => rfl)
  have hcmp : 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ := by
    refine le_trans ?_ (Nat.mul_le_mul_left 133671 hmore)
    rw [hcoeff, hjet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hdivD (z i)).2.2.1, ← mul_assoc, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have hm : B.multiplicity i ≤ 133671 := (B.le_degree i).trans D.degree_le
    omega
  let u := D.coefficients
  let v := D.jets (n := 4)
  have hcone : extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
  have hi : u i = 1 := by
    simp [u, i, K1_13_6_3_5_3.FreshCurve.coefficients, K1_13_6_3_5_3.coefficientTuple,
      Polynomial.coeff_natDegree, D.monic.leadingCoeff]
  have hu : K1_13_6_3_5_3.ratios u i = u := by funext j; simp [K1_13_6_3_5_3.ratios, hi]
  have hv₀ : v 0 ≠ 0 := K1_13_6_3_5_3.jet_zero_nonzero D 0 rfl
  have hgen : K1_13_6_3_5_3.ratioField GeoField u i = ⊤ := by
    rw [K1_13_6_3_5_3.ratioField, hu]
    exact D.generates
  obtain ⟨hpositive, hsource⟩ := hproj GeoField D.Fresh _ D.freshCurve hdivD u i (by simp [hi])
  have hpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u := by
    rw [← hu]
    exact hpositive.mp (by rw [hu]; exact D.nonconstant)
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp
    omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = freshImage R := by
    rw [freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 freshJetMap (by simp [hi])
    hv₀ hgen (K1_13_6_3_5_3.cone_eval_jets D)
  rw [← hcone] at hrank
  obtain ⟨hdim', ht⟩ := (hproj GeoField D.Fresh _ D.freshCurve hdivD v 0 hv₀).2 hjpos
  rw [himage, ← hrank] at ht
  refine ⟨himage ▸ hdim', ?_⟩
  have hcmp' : 2 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) ≤
      133671 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) : ℚ) := by
    exact_mod_cast hcmp
  rw [hs, ht] at hcmp'
  simpa only [mul_assoc] using hcmp'

private theorem surface_degree_bound_78 (A : CoeffIdeal) (hA : A.IsPrime)
    (hAe : (extendIdeal A).IsPrime) (hdim : dimension A = 2) (hbir : FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof
  have h3 := surface_boundary_degree_78
  have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := extendIdeal A
  let C := freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal FreshCoeffRing) : JetIdeal := P.comap freshJetMap
  let weight (P : Ideal FreshCoeffRing) : ℕ :=
    K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (extendIdeal A)
    simp only [affineDegree, hpoly]
  have hbirB : K1_13_6_3_5.IsBirationalOn K1_13_6_3_5.freshProjection B := hbir
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection
    K1_13_6_3_5.freshProjection_linear B hAe hdimB hbirB
  have hC : C.IsPrime := by
    let _ : B.IsPrime := hAe
    exact Ideal.IsPrime.comap freshJetMap
  have hheight (P : Ideal FreshCoeffRing) (hP : P ∈ S) :
      dimension (image P) = 2 ∧
      2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr
      (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : JetIdeal) (hQ : Q ∈ T) :
      (∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P) ≤
        K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q :=
    h5 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hbirB Q
      (Ideal.mem_minimalPrimesFinset.mp hQ)
  calc
    2 * affineDegree A = 2 * ∑ P ∈ S, (weight P : ℚ) * affineDegree P := by
      rw [hdegree, (h1 _ _ B hAe hdimB).2]
    _ ≤ ∑ P ∈ S, 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P hP => ?_
      push_cast
      calc
        2 * ((weight P : ℚ) * affineDegree P) = (weight P : ℚ) * (2 * affineDegree P) := by ring
        _ ≤ (weight P : ℚ) * (133671 * (rank P : ℚ) * affineDegree (image P)) :=
          mul_le_mul_of_nonneg_left (hheight P hP).2 (by positivity)
        _ = _ := by ring
    _ = ∑ Q ∈ T, ∑ P ∈ S.filter (fun P => image P = Q),
        133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ Q ∈ T, 133671 *
        (K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q : ℚ) * affineDegree Q := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      calc
        _ = ∑ P ∈ S.filter (fun P => image P = Q),
            133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree Q :=
          Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = 133671 * ((∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P : ℕ) : ℚ) *
            affineDegree Q := by rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hfibre Q hQ) (by positivity))
          (affineDegree_nonneg Q)
    _ = 133671 * affineDegree C := by
      rw [(h1 _ _ C hC hdimC).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

/-! ### 6.4 `threefold_degree_bound_78` (`dim A = 3`, at `K1_13.taylorLength = 133,672`) -/

private def clearedJet78 (g : Row 4) (j : Fin taylorLength) : Row 4 :=
  MvPolynomial.C (Polynomial.C (↑j.val.factorial : Geom)⁻¹) *
    (separant g ^ (2 * (taylorLength - j.val)) * jetNumerator g j.val)

private def translatedCoeff78 (g : Row 4) (i : Fin taylorLength) : Row 4 :=
  (Polynomial.taylor (-MvPolynomial.C (Polynomial.X : Polynomial Geom))
    (∑ j : Fin taylorLength, Polynomial.monomial j.val (clearedJet78 g j))).coeff i.val

private theorem clearedJet78_degree (g : Row 4) (j : Fin taylorLength) :
    (clearedJet78 g j).totalDegree ≤ (chart (taylorLength + 4) (shape g).chamber).b := by
  let p := (shape g).chamber
  have hgb : g.totalDegree ≤ p.b := Nat.le_max_left _ _
  have hsep : (separant g).totalDegree ≤ p.b - 1 := by
    have h1 := MvPolynomial.weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) 3 g
    rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, Pi.one_apply] at h1
    exact h1.trans (Nat.sub_le_sub_right hgb 1)
  have hjet := P0_9_6_3.jetNumerator_degree hgb j.val
  have hpow : (separant g ^ (2 * (taylorLength - j.val))).totalDegree ≤
      2 * (taylorLength - j.val) * (p.b - 1) :=
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hsep)
  have hcj : (clearedJet78 g j).totalDegree ≤ 1 + 2 * taylorLength * (p.b - 1) := by
    unfold clearedJet78
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsum : 2 * (taylorLength - j.val) * (p.b - 1) + (1 + 2 * j.val * (p.b - 1)) =
        1 + 2 * taylorLength * (p.b - 1) := by
      have hj : j.val ≤ taylorLength := j.isLt.le
      calc
        _ = 1 + (2 * (taylorLength - j.val) + 2 * j.val) * (p.b - 1) := by ring
        _ = 1 + 2 * ((taylorLength - j.val) + j.val) * (p.b - 1) := by ring
        _ = 1 + 2 * taylorLength * (p.b - 1) := by rw [Nat.sub_add_cancel hj]
    omega
  have hch : 1 + 2 * taylorLength * (p.b - 1) ≤ (chart (taylorLength + 4) p).b := by
    refine le_trans ?_ (le_max_left _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by decide))) 1
  exact hcj.trans hch

private theorem translatedCoeff78_degree (g : Row 4) (i : Fin taylorLength) :
    (translatedCoeff78 g i).totalDegree ≤ (chart (taylorLength + 4) (shape g).chamber).b := by
  let b := (chart (taylorLength + 4) (shape g).chamber).b
  let S := MvPolynomial.restrictTotalDegree (Fin 4) (Polynomial Geom) b
  have hcoeff_mem (P : Polynomial (Row 4)) (hP : ∀ n, P.coeff n ∈ S) (r : Polynomial Geom) (n : ℕ) :
      ((Polynomial.taylor (MvPolynomial.C r) P).coeff n) ∈ S := by
    rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
    apply Submodule.sum_mem
    intro k _
    rw [Polynomial.hasseDeriv_coeff, ← MvPolynomial.C_pow]
    have h1 : (((k + n).choose n : ℕ) : Row 4) * P.coeff (k + n) ∈ S := by
      rw [← map_natCast (MvPolynomial.C : Polynomial Geom →+* Row 4), ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem S _ (hP (k + n))
    simpa only [MvPolynomial.smul_eq_C_mul, mul_comm] using
      Submodule.smul_mem S (r ^ k) h1
  have hsum_mem (n : ℕ) :
      (∑ j : Fin taylorLength, Polynomial.monomial j.val (clearedJet78 g j)).coeff n ∈ S := by
    rw [Polynomial.finsetSum_coeff]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val = n
    · simp only [Polynomial.coeff_monomial, hj, Finsupp.single_eq_same]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (clearedJet78_degree g j)
    · change (Finsupp.single j.val (clearedJet78 g j)) n ∈ S
      rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
      exact Submodule.zero_mem S
  have hmem := hcoeff_mem _ hsum_mem (-Polynomial.X) i.val
  rw [map_neg] at hmem
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hmem

private theorem translatedCoeff78_recovers (g : Row 4) {A : CoeffIdeal} (hA : A.IsPrime)
    (hg : toGeneric g ∈ freshImage A) (i : Fin taylorLength) :
    MvPolynomial.X i * freshJetMap (toGeneric (separant g ^ (2 * taylorLength))) -
      freshJetMap (toGeneric (translatedCoeff78 g i)) ∈ extendIdeal A := by
  let D := separant g ^ (2 * taylorLength)
  let U := translatedCoeff78 g i
  let T : Polynomial CoeffRing :=
    Polynomial.C (MvPolynomial.X i) * universalJets78 D - universalJets78 U
  have hEv : Polynomial.eval₂RingHom (MvPolynomial.map geomConstants)
      (MvPolynomial.C genericArgument) T =
      MvPolynomial.X i * freshJetMap (toGeneric D) - freshJetMap (toGeneric U) := by
    have hx : Polynomial.eval₂RingHom (MvPolynomial.map geomConstants)
        (MvPolynomial.C genericArgument) (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i := by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.map_X]
    simp only [T, map_sub, map_mul, evaluateFresh_universalJets78, hx]
  rw [← hEv]
  apply fresh_mem_of_points_78 hA
  intro a ha
  change (Polynomial.mapRingHom (MvPolynomial.eval a)) T = 0
  simp only [T, map_sub, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C,
    MvPolynomial.eval_X, map_universalJets78]
  let S := pointPoly78 a
  have hSdeg : S.natDegree < taylorLength := pointPoly78_degree a
  have hSg : atJet g S = 0 := point_chart_78 hg ha
  have hcj (j : Fin taylorLength) :
      atJet (clearedJet78 g j) S = atJet D S * Polynomial.hasseDeriv j.val S := by
    have hOrd : (Polynomial.derivative (R := Geom))^[j.val] S =
        Polynomial.C (j.val.factorial : Geom) * Polynomial.hasseDeriv j.val S :=
      K1_13_7_1.ordinary_eq_hasse S j.val
    have hFact : (j.val.factorial : Geom) ≠ 0 :=
      K1_13_7_1.factorial_cast_ne_zero (j.isLt.trans (by decide : taylorLength < K1.p))
    have hinv : Polynomial.C (↑j.val.factorial : Geom)⁻¹ * Polynomial.C (↑j.val.factorial : Geom) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hFact, map_one]
    change MvPolynomial.eval (jet S) (clearedJet78 g j) = _
    unfold clearedJet78 D
    simp only [atJet, map_mul, map_pow, MvPolynomial.eval_C]
    change _ * (atJet (separant g) S ^ (2 * (taylorLength - j.val)) *
      atJet (jetNumerator g j.val) S) = _
    rw [eval_jetNumerator _ _ hSg, hOrd]
    calc
      _ = (Polynomial.C (↑j.val.factorial : Geom)⁻¹ * Polynomial.C (↑j.val.factorial : Geom)) *
          ((atJet (separant g) S ^ (2 * (taylorLength - j.val)) *
            atJet (separant g) S ^ (2 * j.val)) * Polynomial.hasseDeriv j.val S) := by ac_rfl
      _ = _ := by
        rw [hinv, one_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel j.isLt.le]; rfl
  have hU : atJet U S = Polynomial.C (S.coeff i.val) * atJet D S := by
    let E := MvPolynomial.eval (jet S : Fin 4 → Polynomial Geom)
    let Tay := Polynomial.taylor (Polynomial.X : Polynomial Geom)
      (S.map (Polynomial.C : Geom →+* Polynomial Geom))
    have hcoeff (n : ℕ) : Tay.coeff n = Polynomial.hasseDeriv n S := by
      change (Polynomial.taylor _ _).coeff n = _
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map,
        Polynomial.eval₂_C_X]
    have hTdeg : Tay.natDegree < taylorLength := by
      change (Polynomial.taylor _ _).natDegree < _
      rw [Polynomial.natDegree_taylor]
      exact Polynomial.natDegree_map_le.trans_lt hSdeg
    have hsum : (∑ j : Fin taylorLength, Polynomial.monomial j.val (Polynomial.hasseDeriv j.val S)) =
        Tay := by
      simp only [← hcoeff]
      rw [Fin.sum_univ_eq_sum_range (fun n => Polynomial.monomial n (Tay.coeff n))]
      exact (Tay.as_sum_range' _ hTdeg).symm
    have hmap : (∑ j : Fin taylorLength, Polynomial.monomial j.val (clearedJet78 g j)).map E =
        Polynomial.C (atJet D S) * Tay := by
      rw [← hsum, Finset.mul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        _ = Polynomial.monomial j.val (atJet (clearedJet78 g j) S) := Polynomial.map_monomial E
        _ = Polynomial.monomial j.val (atJet D S * Polynomial.hasseDeriv j.val S) :=
          congrArg (Polynomial.monomial j.val) (hcj j)
        _ = _ := Polynomial.C_mul_monomial.symm
    change E (translatedCoeff78 g i) = _
    rw [translatedCoeff78, ← Polynomial.coeff_map, Polynomial.map_taylor, map_neg,
      MvPolynomial.eval_C, hmap, Polynomial.taylor_mul, Polynomial.taylor_C]
    dsimp only [Tay]
    rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
  rw [hU, pointPoly78_coeff, sub_self]

private theorem two_slices_78 (A : CoeffIdeal) (hprime : (extendIdeal A).IsPrime)
    (hdim : dimension A = 3) (d : FreshCoeffRing) (hd : d ∉ extendIdeal A) :
    Nonempty (K1_13_7_2_5_4.TwoSlices A d) := by
  let : Algebra Geom GeoField := geomConstants.toAlgebra
  have hhilb (B : CoeffIdeal) :
      affineHilbertPolynomial (extendIdeal B) = affineHilbertPolynomial B :=
    K1_13_5_5_2.hilbertPolynomial_map (E := GeoField) B
  have hreg_prime {B : Ideal FreshCoeffRing} (hB : B.IsPrime) {p : FreshCoeffRing} (hp : p ∉ B) :
      IsLeftRegular (Ideal.Quotient.mk B p) := by
    let : B.IsPrime := hB
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hnext (B : CoeffIdeal) (hregd : IsLeftRegular (Ideal.Quotient.mk (extendIdeal B) d))
      (hB : 0 < dimension B) :
      ∃ H : K1_13_7_2_5_4.CoeffHyperplane,
        IsLeftRegular (Ideal.Quotient.mk (extendIdeal B) H.freshForm) ∧
        IsLeftRegular (Ideal.Quotient.mk (extendIdeal (K1_13_7_2_5_4.coefficientSurface B H)) d) ∧
        dimension (K1_13_7_2_5_4.coefficientSurface B H) = dimension B - 1 ∧
        affineDegree (extendIdeal (K1_13_7_2_5_4.coefficientSurface B H)) =
          affineDegree (extendIdeal B) := by
    let I := extendIdeal B
    obtain ⟨v, hp, hq, hb⟩ := K1_13_7_2_5_4_1.exists_parameters (k := Geom) I
      (K1_13_7_2_5_4.cut I d) (K1_13_6_3_4.boundaryIdeal I)
    let H : K1_13_7_2_5_4.CoeffHyperplane := ⟨v.1, v.2⟩
    let fs : FreshCoeffRing := ∑ i : Fin taylorLength, MvPolynomial.C (geomConstants (H.slope i)) * MvPolynomial.X i
    have hSlope : K1_13_7_2_5_4_1.slopeMap (k := Geom) v = fs := K1_13_7_2_5_4_1.slopeMap_apply v
    have hfs_hom : fs.IsHomogeneous 1 :=
      K1_13_7_2_5_4_1.linearForm_homogeneous (fun i : Fin taylorLength => geomConstants (H.slope i))
    have hForm_eq : H.freshForm = MvPolynomial.C (geomConstants H.offset) + fs := by
      simp only [fs, K1_13_7_2_5_4.CoeffHyperplane.freshForm, K1_13_7_2_5_4.CoeffHyperplane.form,
        map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    have hForm : K1_13_7_2_5_4_1.formMap (k := Geom) v = H.freshForm := by
      rw [K1_13_7_2_5_4_1.formMap_apply, hSlope, hForm_eq]; rfl
    have hf := K1_13_7_2_5_4_1.regular_of_avoids_associated I H.freshForm
      (fun P hP => hForm ▸ hp P hP)
    have hfd := K1_13_7_2_5_4_1.regular_of_avoids_associated (K1_13_7_2_5_4.cut I d) H.freshForm
      (fun P hP => hForm ▸ hq P hP)
    have he : extendIdeal (K1_13_7_2_5_4.coefficientSurface B H) = K1_13_7_2_5_4.cut I H.freshForm := by
      simp only [extendIdeal, K1_13_7_2_5_4.coefficientSurface, K1_13_7_2_5_4.cut,
        K1_13_7_2_5_4.CoeffHyperplane.freshForm, Ideal.map_sup, Ideal.map_span, Set.image_singleton, I]
    have hm := K1_13_7_2_5_4_1_1.proof (K1_13_6_3_4.boundaryIdeal I) fs
      (K1_13_7_2_5_4_1.boundary_homogeneous I) hfs_hom (fun P hP hi => hSlope ▸ hb P hP hi)
    have hform : IsLeftRegular (Ideal.Quotient.mk I (MvPolynomial.C (geomConstants H.offset) + fs)) := by
      rwa [← hForm_eq]
    have hpoly := K1_13_7_2_5_4_1_2.proof I _ _ hfs_hom hform hm
    rw [← hForm_eq, ← he] at hpoly
    have hBext : 0 < dimension I := by
      change 0 < (affineHilbertPolynomial (extendIdeal B)).natDegree
      rwa [hhilb]
    obtain ⟨hdim', hdeg'⟩ := K1_13_7_2_5_4_1.backwardDifference_degree I _ hBext hpoly
    refine ⟨H, hf, he.symm ▸ K1_13_7_2_5_4_1.denominator_regular_after_cut I d H.freshForm hregd hfd, ?_, hdeg'⟩
    change (affineHilbertPolynomial (extendIdeal (K1_13_7_2_5_4.coefficientSurface B H))).natDegree =
      (affineHilbertPolynomial (extendIdeal B)).natDegree - 1 at hdim'
    rwa [hhilb, hhilb] at hdim'
  obtain ⟨H, hH, hdH, hdimH, hdegH⟩ := hnext A (hreg_prime hprime hd) (by omega)
  let U := K1_13_7_2_5_4.coefficientSurface A H
  have hU : dimension U = 2 := by dsimp [U]; omega
  obtain ⟨G, hG, hdG, hdimG, hdegG⟩ := hnext U hdH (by omega)
  let V := K1_13_7_2_5_4.coefficientCurve A H G
  have hV : dimension V = 1 := by change dimension (K1_13_7_2_5_4.coefficientSurface U G) = 1; omega
  have hs := K1_13_7_2_5_4_1.saturate_eq_of_regular (extendIdeal U) d hdH
  have ht := K1_13_7_2_5_4_1.saturate_eq_of_regular (extendIdeal V) d hdG
  have hs' : K1_13_7_2_5_4.retainedSurface A d H = extendIdeal U := hs
  refine ⟨⟨H, G, ?_, hs'.symm ▸ hG, ?_, ?_, K1_13_7_2_5_4_1.boundary_charts_of_curve V hV⟩⟩
  · let : (extendIdeal A).IsPrime := hprime
    intro hh
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hh] at hH
    exact zero_ne_one (hH (by simp : (0 : FreshCoeffRing ⧸ extendIdeal A) * 0 = 0 * 1))
  · rw [show K1_13_7_2_5_4.retainedCurve A d H G = extendIdeal V from ht]
    change (affineHilbertPolynomial (extendIdeal V)).natDegree = 1
    rwa [hhilb]
  · rw [show K1_13_7_2_5_4.retainedCurve A d H G = extendIdeal V from ht]
    calc
      affineDegree (extendIdeal V) = affineDegree (extendIdeal U) := hdegG
      _ = affineDegree (extendIdeal A) := hdegH
      _ = affineDegree A := by rw [affineDegree, affineDegree, hhilb]

private theorem retained_value_reduction_78 {A : CoeffIdeal} {d : FreshCoeffRing}
    (S : K1_13_7_2_5_4.TwoSlices A d) :
    K1_13_6_3_4.ValueReduction (K1_13_7_2_5_4.retainedCurve A d S.first S.second)
      (jetLinear genericArgument 0) := by
  have hhom : (jetLinear genericArgument 0).IsHomogeneous 1 :=
    K1_13_6_3_4.linear_sum_homogeneous
      fun j : Fin taylorLength => (j.val.choose 0 : GeoField) * genericArgument ^ (j.val - 0)
  apply K1_13_6_3_4_3.value_reduction hhom
  intro x hx hval
  have hmono : K1_13_6_3_4.boundaryIdeal (extendIdeal (K1_13_7_2_5_4.coefficientCurve A S.first S.second)) ≤
      K1_13_6_3_4.boundaryIdeal (K1_13_7_2_5_4.retainedCurve A d S.first S.second) := by
    apply Ideal.span_mono
    rintro _ ⟨p, n, hp, hdeg, rfl⟩
    exact ⟨p, n, K1_13_7_2_5_4.le_saturate _ d hp, hdeg, rfl⟩
  have hx' : x ∈ zeroLocus GeoField
      (K1_13_6_3_4.boundaryIdeal (extendIdeal (K1_13_7_2_5_4.coefficientCurve A S.first S.second))) :=
    zeroLocus_anti_mono hmono hx
  let : Algebra Geom GeoField := geomConstants.toAlgebra
  funext i
  change x i = 0
  by_contra hi
  let C_crv := K1_13_7_2_5_4.coefficientCurve A S.first S.second
  let b : Fin taylorLength → GeoField := fun j => (x i)⁻¹ * x j
  have hb : b ∈ zeroLocus GeoField (K1_13_6_3_4.boundaryChart C_crv i) := by
    change K1_13_6_3_4.boundaryChart C_crv i ≤ RingHom.ker (MvPolynomial.eval₂Hom geomConstants b)
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨p, n, hp, hn, rfl⟩
      have he := hx' (MvPolynomial.map geomConstants (MvPolynomial.homogeneousComponent n p))
        (K1_13_6_3_4.map_boundary_generator geomConstants C_crv hp hn)
      change (MvPolynomial.map geomConstants (MvPolynomial.homogeneousComponent n p)).eval x = 0 at he
      rw [MvPolynomial.eval_map] at he
      change MvPolynomial.eval₂ geomConstants b (MvPolynomial.homogeneousComponent n p) = 0
      rw [K1_13_6_3_4.eval₂_scale geomConstants x ((x i)⁻¹)
        (MvPolynomial.homogeneousComponent_isHomogeneous ..), he, mul_zero]
    · apply Ideal.span_le.mpr
      rintro _ (rfl : _ = MvPolynomial.X i - 1)
      change MvPolynomial.eval₂ geomConstants b (MvPolynomial.X i - 1) = 0
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hi)
  choose a ha using fun j =>
    K1_13_6_3_4.finite_chart_coordinates (K1_13_6_3_4.boundaryChart C_crv i) (S.boundary_finite i) hb j
  have he : geomConstants ∘ a = b := funext ha
  have hai : a i ≠ 0 := by
    intro ha₀
    have hz := ha i
    change geomConstants (a i) = (x i)⁻¹ * x i at hz
    rw [ha₀, map_zero, inv_mul_cancel₀ hi] at hz
    exact zero_ne_one hz
  have hinj : Function.Injective genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  have hne := K1_13_6_3_4.polynomial_value_ne_zero genericCoeffs hinj Fin.val Fin.val_injective a hai
  apply hne
  have hscale := K1_13_6_3_4.eval_scale_zero x ((x i)⁻¹) hhom hval
  change MvPolynomial.eval b (jetLinear genericArgument 0) = 0 at hscale
  rw [← he] at hscale
  rw [← hscale]
  unfold jetLinear
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero, Function.comp_apply, genericArgument, geomConstants,
    RingHom.comp_apply]

private theorem threefold_degree_bound_of_chart_78 (A : CoeffIdeal)
    (hAe : (extendIdeal A).IsPrime) (hdim : dimension A = 3)
    (hdim_eq : dimension (freshImage A) = dimension A)
    (D : GeoJets) (N : Fin taylorLength → GeoJets) (b : ℕ)
    (hD_deg : D.totalDegree ≤ b) (hN_deg : ∀ i, (N i).totalDegree ≤ b)
    (hD_not : freshJetMap D ∉ extendIdeal A)
    (hrec : ∀ i : Fin taylorLength, MvPolynomial.X i * freshJetMap D - freshJetMap (N i) ∈ extendIdeal A) :
    affineDegree A ≤ affineDegree (freshImage A) * (b : ℚ) ^ 2 := by
  let d : FreshCoeffRing := freshJetMap D
  obtain ⟨S⟩ := two_slices_78 A hAe hdim d hD_not
  let B := K1_13_7_2_5_4.retainedSurface A d S.first
  let C := K1_13_7_2_5_4.retainedCurve A d S.first S.second
  let Q := B.comap freshJetMap
  let R := C.comap freshJetMap
  let jetCut78 (H : K1_13_7_2_5_4.CoeffHyperplane) : GeoJets :=
    MvPolynomial.C (geomConstants H.offset) * D +
      ∑ i : Fin taylorLength, MvPolynomial.C (geomConstants (H.slope i)) * N i
  have hjetCut_deg (H : K1_13_7_2_5_4.CoeffHyperplane) : (jetCut78 H).totalDegree ≤ b := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    apply Submodule.add_mem
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hD_deg)
    · apply Submodule.sum_mem
      intro i _
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hN_deg i))
  have hjetCut_mk {I : Ideal FreshCoeffRing} (hAI : extendIdeal A ≤ I)
      (H : K1_13_7_2_5_4.CoeffHyperplane) :
      Ideal.Quotient.mk I (freshJetMap (jetCut78 H)) =
        Ideal.Quotient.mk I d * Ideal.Quotient.mk I H.freshForm := by
    let e := Ideal.Quotient.mk I
    have hC (a : GeoField) : freshJetMap (MvPolynomial.C a) = MvPolynomial.C a :=
      MvPolynomial.eval₂Hom_C _ _ a
    have hre (i : Fin taylorLength) :
        e (freshJetMap (N i)) = e d * e (MvPolynomial.X i) := by
      rw [← map_mul, mul_comm, eq_comm]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (hAI (hrec i))
    change e (freshJetMap (jetCut78 H)) = e d * e H.freshForm
    simp only [jetCut78, K1_13_7_2_5_4.CoeffHyperplane.freshForm,
      K1_13_7_2_5_4.CoeffHyperplane.form, map_add, map_mul, map_sum,
      MvPolynomial.map_C, MvPolynomial.map_X, hC, hre, d]
    rw [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ac_rfl)
  have hjetCut_mem {I : Ideal FreshCoeffRing} (hAI : extendIdeal A ≤ I)
      {H : K1_13_7_2_5_4.CoeffHyperplane} (hH : H.freshForm ∈ I) :
      jetCut78 H ∈ I.comap freshJetMap := by
    change freshJetMap (jetCut78 H) ∈ I
    rw [← Ideal.Quotient.eq_zero_iff_mem, hjetCut_mk hAI,
      Ideal.Quotient.eq_zero_iff_mem.mpr hH, mul_zero]
  have hjetCut_reg {I : Ideal FreshCoeffRing} (hAI : extendIdeal A ≤ I)
      {H : K1_13_7_2_5_4.CoeffHyperplane}
      (hDr : IsLeftRegular (Ideal.Quotient.mk I d))
      (hHr : IsLeftRegular (Ideal.Quotient.mk I H.freshForm)) :
      IsLeftRegular (Ideal.Quotient.mk (I.comap freshJetMap) (jetCut78 H)) := by
    let φ : (GeoJets ⧸ I.comap freshJetMap) →+* (FreshCoeffRing ⧸ I) :=
      Ideal.quotientMap I freshJetMap le_rfl
    have hφ : Function.Injective φ := Ideal.quotientMap_injective
    have hmap : φ (Ideal.Quotient.mk _ (jetCut78 H)) =
        Ideal.Quotient.mk I d * Ideal.Quotient.mk I H.freshForm := hjetCut_mk hAI H
    intro x y hxy
    exact hφ (hDr.mul hHr (by simpa only [map_mul, hmap] using congrArg φ hxy))
  have hAB : extendIdeal A ≤ B :=
    (Ideal.map_mono (K1_13_7_2_5_4.le_cut A S.first.form)).trans (K1_13_7_2_5_4.le_saturate _ d)
  have hBC : B ≤ C :=
    K1_13_7_2_5_4.saturate_mono (Ideal.map_mono (K1_13_7_2_5_4.le_cut _ S.second.form)) d
  have hfirst : S.first.freshForm ∈ B :=
    K1_13_7_2_5_4.le_saturate _ d (Ideal.mem_map_of_mem _ (K1_13_7_2_5_4.mem_cut A S.first.form))
  have hsecond : S.second.freshForm ∈ C :=
    K1_13_7_2_5_4.le_saturate _ d (Ideal.mem_map_of_mem _ (K1_13_7_2_5_4.mem_cut _ S.second.form))
  have hJQ : K1_13_7_2_5_4.cut (freshImage A) (jetCut78 S.first) ≤ Q :=
    sup_le (Ideal.comap_mono hAB)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hjetCut_mem hAB hfirst))
  have hQR : K1_13_7_2_5_4.cut Q (jetCut78 S.second) ≤ R :=
    sup_le (Ideal.comap_mono hBC)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hjetCut_mem (hAB.trans hBC) hsecond))
  have hreg_prime {I : Ideal FreshCoeffRing} (hI : I.IsPrime) {p : FreshCoeffRing} (hp : p ∉ I) :
      IsLeftRegular (Ideal.Quotient.mk I p) := by
    let : I.IsPrime := hI
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hU := K1_13_7_2_5_4.regular_cut_bound hJQ
    (hjetCut_reg le_rfl (hreg_prime hAe hD_not) (hreg_prime hAe S.first_proper))
    (hjetCut_deg S.first)
  have hV := K1_13_7_2_5_4.regular_cut_bound hQR
    (hjetCut_reg hAB (K1_13_7_2_5_4.regular_saturate _ d) S.second_regular)
    (hjetCut_deg S.second)
  have hR_bound : dimension R = dimension C ∧ affineDegree C ≤ affineDegree R := by
    let jetAlg : GeoJets →ₐ[GeoField] FreshCoeffRing :=
      MvPolynomial.aeval (fun i : Fin 4 => jetLinear genericArgument i.val)
    let jetQuot : (GeoJets ⧸ R) →ₐ[GeoField] (FreshCoeffRing ⧸ C) :=
      Ideal.quotientMapₐ C jetAlg (fun _ hp => hp)
    have hgen (i : Fin taylorLength) :
        ∃ a, jetQuot (Ideal.Quotient.mk R D) * Ideal.Quotient.mk C (MvPolynomial.X i) = jetQuot a := by
      refine ⟨Ideal.Quotient.mk R (N i), ?_⟩
      change Ideal.Quotient.mk C d * Ideal.Quotient.mk C (MvPolynomial.X i) =
        Ideal.Quotient.mk C (freshJetMap (N i))
      rw [mul_comm, ← map_mul]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ((hAB.trans hBC) (hrec i))
    have hv : jetQuot (Ideal.Quotient.mk R (MvPolynomial.X (0 : Fin 4))) =
        Ideal.Quotient.mk C (jetLinear genericArgument 0) :=
      congrArg (Ideal.Quotient.mk C) (MvPolynomial.eval₂Hom_X' _ _ _)
    have hinj : Function.Injective jetQuot :=
      Ideal.quotientMap_injective' (H := show R ≤ C.comap jetAlg.toRingHom from le_rfl) le_rfl
    obtain ⟨M, hM⟩ := K1_13_7_2_5_4_2.hilbert_le_shift jetQuot (Ideal.Quotient.mk R D)
      (K1_13_7_2_5_4.regular_saturate _ d) hgen 0 hv (retained_value_reduction_78 S)
    exact K1_13_7_2_5_4_2.degree_le_of_shift jetQuot hinj hM
  have hRdim : dimension R = 1 := hR_bound.1.trans S.curve_dimension
  have hthree : dimension (freshImage A) = 3 := hdim_eq.trans hdim
  have htwo : dimension Q = 2 := by
    have hu := hU.1; have hv := hV.1; omega
  have hfirstDeg := hU.2 (by omega)
  have hsecondDeg := hV.2 (by omega)
  calc
    affineDegree A = affineDegree C := S.curve_degree.symm
    _ ≤ affineDegree R := hR_bound.2
    _ ≤ (b : ℚ) * affineDegree Q := hsecondDeg
    _ ≤ (b : ℚ) * ((b : ℚ) * affineDegree (freshImage A)) :=
      mul_le_mul_of_nonneg_left hfirstDeg (by positivity)
    _ = affineDegree (freshImage A) * (b : ℚ) ^ 2 := by ring

private theorem toGeneric_pow_not_mem {P : JetIdeal} (hP : P.IsPrime) {g : Row 4}
    (hg : toGeneric g ∉ P) (n : ℕ) : toGeneric (g ^ n) ∉ P := by
  rw [toGeneric, map_pow]
  intro hmem
  exact hg (hP.mem_of_pow_mem n hmem)

private theorem threefold_degree_bound_78 (f : Row 4) (A : CoeffIdeal) (hA : A.IsPrime)
    (hAe : (extendIdeal A).IsPrime) (hdim : dimension A = 3)
    (hdim_eq : dimension (freshImage A) = dimension A)
    (hfA : toGeneric f ∈ freshImage A) (hsepA : toGeneric (separant f) ∉ freshImage A) :
    affineDegree A ≤ affineDegree (freshImage A) *
      ((chart (taylorLength + 4) (shape f).chamber).b : ℚ) ^ 2 := by
  let b := (chart (taylorLength + 4) (shape f).chamber).b
  have hD_deg : (toGeneric (separant f ^ (2 * taylorLength))).totalDegree ≤ b := by
    have hgb : f.totalDegree ≤ (shape f).chamber.b := Nat.le_max_left _ _
    have hsep : (separant f).totalDegree ≤ (shape f).chamber.b - 1 := by
      have h1 := MvPolynomial.weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) 3 f
      rw [MvPolynomial.weightedTotalDegree_one, MvPolynomial.weightedTotalDegree_one, Pi.one_apply] at h1
      exact h1.trans (Nat.sub_le_sub_right hgb 1)
    have hpow : (separant f ^ (2 * taylorLength)).totalDegree ≤
        2 * taylorLength * ((shape f).chamber.b - 1) :=
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hsep)
    have hch : 2 * taylorLength * ((shape f).chamber.b - 1) ≤ b := by
      refine le_trans ?_ (le_max_left _ _)
      have : 2 * taylorLength ≤ 2 * (taylorLength + 4) := by decide
      have := Nat.mul_le_mul_right ((shape f).chamber.b - 1) this
      omega
    exact (generic_degree_le_78 _).trans (hpow.trans hch)
  exact threefold_degree_bound_of_chart_78 A hAe hdim hdim_eq
    (toGeneric (separant f ^ (2 * taylorLength)))
    (fun i => toGeneric (translatedCoeff78 f i)) b
    hD_deg (fun i => (generic_degree_le_78 _).trans (translatedCoeff78_degree f i))
    (toGeneric_pow_not_mem (P0_9_6_3.fresh_prime hAe) hsepA (2 * taylorLength))
    (translatedCoeff78_recovers f hA hfA)

/-! ### 6.5 `continued_bound_78` & `divisors_bound_78` -/

def continuedPrice78 (x db : Shape) : ℕ :=
  let p := x.chamber
  let h1 := chart (taylorLength + 1) p
  let h4 := chart (taylorLength + 4) p
  2 * h1.b * p.b * db.b + 4 * ceilDiv (133671 * h1.b * p.b) 2 + 8 * p.b * h4.b ^ 2

private theorem eq_of_le_of_dim_78 {P Q : JetIdeal} (hp : P.IsPrime) (hq : Q.IsPrime)
    (hle : P ≤ Q) (hdim : dimension P ≤ dimension Q) : P = Q := by
  by_contra hne
  have hlt := P0_9_6_3.dim_lt_of_prime_lt hp hq (lt_of_le_of_ne hle hne)
  omega

private theorem sum_biUnion_le_78 {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private theorem surface_dim_two_78 {f : Row 4} (hf : Irreducible f) {q : Row 3}
    (hproper : IsRelPrime (toGeneric f) (toGeneric (liftLower q)))
    {S : JetIdeal} (hSmin : (intersectionIdeal f (liftLower q)).IsMinimalPrime S) :
    dimension S = 2 := by
  let _ : S.IsPrime := hSmin.isPrime
  have hfS : Ideal.span {toGeneric f} ≤ S :=
    Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp)))
  obtain ⟨W, hW, hWS⟩ := Ideal.exists_minimalPrimes_le hfS
  let _ : W.IsPrime := hW.isPrime
  have hWne : W ≠ ⊥ := fun h => generic_ne_zero_78 hf
    (Ideal.mem_bot.mp (h ▸ hW.le (Ideal.subset_span (Set.mem_singleton _))))
  have hWh : W.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ W hW)
    (Order.one_le_iff_ne_zero.mpr fun h => hWne (Ideal.height_eq_zero_iff_eq_bot.mp h))
  obtain ⟨r, hrW, hr⟩ := hW.isPrime.exists_mem_prime_of_ne_bot hWne
  have hWeq := W.eq_span_singleton_of_height_eq_one hWh hrW hr
  have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp
    (hWeq ▸ hW.le (Ideal.subset_span (Set.mem_singleton _)))
  have hnot_in : toGeneric (liftLower q) ∉ W := fun hqW =>
    hr.not_isUnit (hproper hrf (Ideal.mem_span_singleton.mp (hWeq ▸ hqW)))
  have hcut : divisorIdeal W (liftLower q) ≤ S :=
    sup_le hWS (Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp))))
  obtain ⟨S', hS', hS'le⟩ := Ideal.exists_minimalPrimes_le hcut
  have hIS' : intersectionIdeal f (liftLower q) ≤ S' := by
    rw [intersectionIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact hS'.le (Ideal.mem_sup_left (hW.le (Ideal.subset_span (Set.mem_singleton _))))
    · exact hS'.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hSeq : S = S' := le_antisymm (hSmin.2 ⟨hS'.isPrime, hIS'⟩ hS'le) hS'le
  have hdW := whole_dimension_78 hf hW
  have hdS' := principalCut_natDegree_affineHilbertPolynomial_add_one hnot_in hS'
  change dimension S' + 1 = dimension W at hdS'
  rw [hSeq]
  omega

private theorem surface_sum_78 {f : Row 4} (hf : Irreducible f) {q : Row 3} {db : Shape}
    (hproper : IsRelPrime (toGeneric f) (toGeneric (liftLower q)))
    (hqcap : LowerCaps q db.b db.j) (T : Finset JetIdeal)
    (hT : ∀ S ∈ T, (intersectionIdeal f (liftLower q)).IsMinimalPrime S) :
    ∑ S ∈ T, affineDegree S ≤ ((shape f).chamber.b * db.b : ℚ) := by
  classical
  have hqb : (toGeneric (liftLower q)).totalDegree ≤ db.b :=
    (generic_degree_le_78 _).trans (liftLower_box_78 hqcap).1
  have hnot_in (W : JetIdeal) (hW : W ∈ wholeComponents f) :
      toGeneric (liftLower q) ∉ W := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp hW
    let _ : W.IsPrime := hWmin.isPrime
    have hWne : W ≠ ⊥ := fun h => generic_ne_zero_78 hf
      (Ideal.mem_bot.mp (h ▸ hWmin.le (Ideal.subset_span (Set.mem_singleton _))))
    have hWh : W.height = 1 := le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ W hWmin)
      (Order.one_le_iff_ne_zero.mpr fun h => hWne (Ideal.height_eq_zero_iff_eq_bot.mp h))
    obtain ⟨r, hrW, hr⟩ := hWmin.isPrime.exists_mem_prime_of_ne_bot hWne
    have hWeq := W.eq_span_singleton_of_height_eq_one hWh hrW hr
    have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp
      (hWeq ▸ hWmin.le (Ideal.subset_span (Set.mem_singleton _)))
    intro hqW
    have hrq : r ∣ toGeneric (liftLower q) := Ideal.mem_span_singleton.mp (hWeq ▸ hqW)
    exact hr.not_isUnit (hproper hrf hrq)
  let V := (wholeComponents f).biUnion fun W => (divisorIdeal W (liftLower q)).minimalPrimesFinset
  have hTsub : T ⊆ V := by
    intro S hS
    have hSmin := hT S hS
    let _ := hSmin.isPrime
    have hfS : Ideal.span {toGeneric f} ≤ S :=
      Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp)))
    obtain ⟨W, hW, hWS⟩ := Ideal.exists_minimalPrimes_le hfS
    have hcut : divisorIdeal W (liftLower q) ≤ S :=
      sup_le hWS (Ideal.span_le.mpr (by simpa using hSmin.le (Ideal.subset_span (by simp))))
    obtain ⟨S', hS', hS'le⟩ := Ideal.exists_minimalPrimes_le hcut
    have hIS' : intersectionIdeal f (liftLower q) ≤ S' := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact hS'.le (Ideal.mem_sup_left (hW.le (Ideal.subset_span (Set.mem_singleton _))))
      · exact hS'.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hSeq : S = S' := le_antisymm (hSmin.2 ⟨hS'.isPrime, hIS'⟩ hS'le) hS'le
    exact Finset.mem_biUnion.mpr ⟨W, Ideal.mem_minimalPrimesFinset.mpr hW,
      hSeq ▸ Ideal.mem_minimalPrimesFinset.mpr hS'⟩
  calc
    ∑ S ∈ T, affineDegree S ≤ ∑ S ∈ V, affineDegree S :=
      Finset.sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => affineDegree_nonneg _
    _ ≤ ∑ W ∈ wholeComponents f,
        ∑ S ∈ (divisorIdeal W (liftLower q)).minimalPrimesFinset, affineDegree S :=
      sum_biUnion_le_78 _ _ _ affineDegree_nonneg
    _ ≤ ∑ W ∈ wholeComponents f, (db.b : ℚ) * affineDegree W := by
      refine Finset.sum_le_sum fun W hW => ?_
      have hWp := (Ideal.mem_minimalPrimesFinset.mp hW).isPrime
      exact principalCut_sum_affineDegree_minimalPrimes_le (P := W) (hnot_in W hW) hqb
    _ = (db.b : ℚ) * ∑ W ∈ wholeComponents f, affineDegree W := (Finset.mul_sum ..).symm
    _ ≤ (db.b : ℚ) * ((shape f).chamber.b : ℚ) :=
      mul_le_mul_of_nonneg_left (whole_sum_78 hf) (by positivity)
    _ = _ := by ring

theorem continued_bound_tw {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (hf : Irreducible f) (htw : K1_13.TrueWeightLE f 544035498)
    {db : Shape} {D q : Row 3} (hq : ReducedCut78 f D q db)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (hcont : ∀ γ ∈ Γ, ∃ surface P : JetIdeal,
      LiftedSurface f q surface ∧ surface ≤ markIdeal (extend (s γ)) ∧
      toGeneric (lowerFlow q) ∈ surface ∧
      (P = surface ∨ SimpleCut f surface P) ∧
      toGeneric (membershipTest f) ∈ P ∧ P ≤ markIdeal (extend (s γ))) :
    Γ.card ≤ continuedPrice78 (shape f) db := by
  classical
  let p := (shape f).chamber
  let h1 := chart (taylorLength + 1) p
  let h4 := chart (taylorLength + 4) p
  have hdegΓ : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength := fun γ hγ =>
    (hm.degree γ hγ).trans_lt (by decide : 133458 < taylorLength)
  have hinjPt : Set.InjOn (markPoint s) (Γ : Set K) :=
    P0_9_6_3.markPoint_inj hm.distinct hdegΓ
  have hmemDeg : (toGeneric (membershipTest f)).totalDegree ≤ h1.b := by
    have h1' := (generic_degree_le_78 _).trans
      (P0_9_6_3.jetNumerator_degree (Nat.le_max_left _ _ : f.totalDegree ≤ p.b) taylorLength)
    have h2' : 1 + 2 * taylorLength * (p.b - 1) ≤ h1.b := by
      refine le_trans ?_ (le_max_left _ _)
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by decide))) 1
    exact h1'.trans h2'
  -- Step 1: For each γ ∈ Γ, construct a canonical CoeffIdeal A classifying γ into dim 1, 2, or 3
  have hclassify (γ : Γ) :
      ∃ A : CoeffIdeal, A.IsPrime ∧ (extendIdeal A).IsPrime ∧ FreshBirational A ∧
        dimension (freshImage A) = dimension A ∧
        toGeneric f ∈ freshImage A ∧ toGeneric (separant f) ∉ freshImage A ∧
        γ.val ∈ marksOn Γ s A ∧
        ((dimension A = 1 ∧ ∃ surface : JetIdeal, LiftedSurface f q surface ∧
            SimpleCut f surface (freshImage A)) ∨
         (dimension A = 2 ∧ freshImage A ∈ properComponents f (membershipTest f)) ∨
         (dimension A = 3 ∧ freshImage A ∈ wholeComponents f)) := by
    obtain ⟨surface, P, hZ, hsurfS, hflZ, hPcase, hmemP, hPS⟩ := hcont γ.val γ.property
    have hPprime : P.IsPrime := by
      rcases hPcase with rfl | hcut
      · exact hZ.minimal.isPrime
      · exact hcut.minimal.isPrime
    have hsurf_le_P : surface ≤ P := by
      rcases hPcase with rfl | hcut
      · exact le_rfl
      · exact le_sup_left.trans hcut.minimal.le
    have hfP : toGeneric f ∈ P := hsurf_le_P (hZ.minimal.le (Ideal.subset_span (by simp)))
    have hsepP : toGeneric (separant f) ∉ P := fun h =>
      (hmarks γ.val γ.property).2 (K1_13_6_1.mem_markIdeal.mp (hPS h))
    have hsepS : toGeneric (separant f) ∉ surface := fun h => hsepP (hsurf_le_P h)
    have hinvS : Invariant f surface := hq.invariant surface hZ hflZ
    have hinvP : Invariant f P := by
      rcases hPcase with rfl | hcut
      · exact hinvS
      · have hlen := (hq.simple surface hZ).2
        exact simpleCut_invariant_78 hZ.minimal (by rw [hlen]; decide) hsepS hinvS hcut
    obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hAfresh_le, hfA, hsepA, hmemA, hAspec⟩ :=
      integrate_f_tw htw hPprime hfP hsepP hmemP hinvP
    have hγA : γ.val ∈ marksOn Γ s A := by
      refine mem_marksOn.mpr ⟨γ.property, ?_⟩
      exact hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val γ.property)
        hPS (hmarks γ.val γ.property).2
    have hsurf_dim : dimension surface = 2 := surface_dim_two_78 hf hq.proper hZ.minimal
    have hP_dim_ge : 1 ≤ dimension P := by
      rcases hPcase with rfl | hcut
      · omega
      · let _ : surface.IsPrime := hZ.minimal.isPrime
        have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hcut.proper hcut.minimal
        change dimension P + 1 = dimension surface at hd
        omega
    have hAdim_ge : 1 ≤ dimension A := by
      rw [← hAdim_eq]
      exact hP_dim_ge.trans (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAfresh_le)
    by_cases hdim1 : dimension A = 1
    · rcases hPcase with rfl | hcut
      · have h2 : 2 ≤ dimension (freshImage A) :=
          hsurf_dim ▸ MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAfresh_le
        omega
      · have hPdim1 : dimension P = 1 := by
          have : dimension P ≤ dimension (freshImage A) :=
            MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAfresh_le
          omega
        have hPeq : freshImage A = P :=
          eq_of_le_of_dim_78 (P0_9_6_3.fresh_prime hAe) hPprime hAfresh_le (by omega)
        exact ⟨A, hAp, hAe, hAbir, hAdim_eq, hfA, hsepA, hγA,
          Or.inl ⟨hdim1, surface, hZ, hPeq.symm ▸ hcut⟩⟩
    · have hAdim2 : 2 ≤ dimension A := by omega
      have hspan : Ideal.span {toGeneric f} ≤ freshImage A :=
        Ideal.span_le.mpr (by simpa using hfA)
      let _ : (freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
      obtain ⟨comp, hcomp, hcomp_le⟩ := Ideal.exists_minimalPrimes_le hspan
      have hcomp_dim := whole_dimension_78 hf hcomp
      have hsepC : toGeneric (separant f) ∉ comp := fun h => hsepA (hcomp_le h)
      by_cases hmemC : toGeneric (membershipTest f) ∈ comp
      · have hfC : toGeneric f ∈ comp := hcomp.le (Ideal.subset_span (Set.mem_singleton _))
        have hinvC := whole_invariant_78 hf hcomp
        obtain ⟨B, hBp, hBe, hBbir, hBdim_eq, hBfresh_le, hfB, hsepB, _, _⟩ :=
          integrate_f_tw htw hcomp.isPrime hfC hsepC hmemC hinvC
        have hBeq : freshImage B = comp :=
          le_antisymm hBfresh_le (hcomp.2 ⟨P0_9_6_3.fresh_prime hBe,
            Ideal.span_le.mpr (by simpa using hfB)⟩ hBfresh_le)
        have hBA : B ≤ A :=
          le_of_freshImage_le_78 hAp hAe hBp hBe hfB hsepB hfA hsepA (hBeq.symm ▸ hcomp_le)
        have hγB : γ.val ∈ marksOn Γ s B := mem_marksOn.mpr
          ⟨γ.property, fun g hg => (mem_marksOn.mp hγA).2 g (hBA hg)⟩
        have hBdim : dimension B = 3 := by rw [← hBdim_eq, hBeq, hcomp_dim]
        exact ⟨B, hBp, hBe, hBbir, hBdim_eq, hfB, hsepB, hγB,
          Or.inr (Or.inr ⟨hBdim, hBeq ▸ Ideal.mem_minimalPrimesFinset.mpr hcomp⟩)⟩
      · let _ : comp.IsPrime := hcomp.isPrime
        have hcut : divisorIdeal comp (membershipTest f) ≤ freshImage A :=
          sup_le hcomp_le (Ideal.span_le.mpr (by simpa using hmemA))
        obtain ⟨Q', hQ', hQ'le⟩ := Ideal.exists_minimalPrimes_le hcut
        have hdQ' := principalCut_natDegree_affineHilbertPolynomial_add_one hmemC hQ'
        change dimension Q' + 1 = dimension comp at hdQ'
        have hQ'dim : dimension Q' = 2 := by omega
        have hQ'eq : Q' = freshImage A :=
          eq_of_le_of_dim_78 hQ'.isPrime (P0_9_6_3.fresh_prime hAe) hQ'le (by omega)
        have hAdim2' : dimension A = 2 := by rw [← hAdim_eq, ← hQ'eq, hQ'dim]
        have hmemProp : freshImage A ∈ properComponents f (membershipTest f) := by
          rw [← hQ'eq]
          exact Finset.mem_biUnion.mpr ⟨comp,
            Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hcomp, hmemC⟩,
            Ideal.mem_minimalPrimesFinset.mpr hQ'⟩
        exact ⟨A, hAp, hAe, hAbir, hAdim_eq, hfA, hsepA, hγA,
          Or.inr (Or.inl ⟨hAdim2', hmemProp⟩)⟩
  choose fA hAp hAe hAbir hAdim_eq hfA hsepA hγA hcaseA using hclassify
  let U := Γ.attach.image fA
  let U₁ := U.filter fun A => dimension A = 1
  let U₂ := U.filter fun A => dimension A = 2
  let U₃ := U.filter fun A => dimension A = 3
  have hUinfo (A : CoeffIdeal) (hA : A ∈ U) :
      A.IsPrime ∧ (extendIdeal A).IsPrime ∧ FreshBirational A ∧
        dimension (freshImage A) = dimension A ∧
        toGeneric f ∈ freshImage A ∧ toGeneric (separant f) ∉ freshImage A ∧
        (marksOn Γ s A).Nonempty ∧
        ((dimension A = 1 ∧ ∃ surface : JetIdeal, LiftedSurface f q surface ∧
            SimpleCut f surface (freshImage A)) ∨
         (dimension A = 2 ∧ freshImage A ∈ properComponents f (membershipTest f)) ∨
         (dimension A = 3 ∧ freshImage A ∈ wholeComponents f)) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hAdim_eq γ, hfA γ, hsepA γ, ⟨γ.val, hγA γ⟩, hcaseA γ⟩
  have hinjU : Set.InjOn freshImage (U : Set CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA
    have hBi := hUinfo B hB
    exact P0_9_6_3.freshImage_injective f
      ⟨hAi.1, 0, hAi.2.2.2.2.1, hAi.2.2.2.2.2.1⟩
      ⟨hBi.1, 0, hBi.2.2.2.2.1, hBi.2.2.2.2.2.1⟩ heq
  -- Piece 1: dim A = 1 curves
  let C₁ := piecesOf U₁ (marksOn Γ s) (fun _ _ _ h => (mem_marksOn.mp h).1)
  have hC₁_cap : C₁.union.card ≤ 2 * h1.b * p.b * db.b := by
    have hcurves : C₁.curves s := by
      intro i
      let A := U₁.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd1 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact curveSections_of_prime hAi.1 hd1
        (fun γ hγ => hdegΓ γ (mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (mem_marksOn.mp hγ).1)
        (fun γ hγ => (mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₁.degree i := fun i =>
      let A := U₁.equivFin.symm i
      degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.2.1
    have htotQ : (C₁.total : ℚ) ≤ (h1.b * p.b * db.b : ℚ) := by
      have h1_le : (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree A := piecesOf_le_degree
      have hdeg_eq : ∑ A ∈ U₁, affineDegree A = ∑ A ∈ U₁, affineDegree (freshImage A) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
      have hsurf_of (A : U₁) : ∃ surface : JetIdeal, LiftedSurface f q surface ∧
          SimpleCut f surface (freshImage A.val) := by
        have hAi := hUinfo A.val (Finset.mem_filter.mp A.property).1
        have hd1 := (Finset.mem_filter.mp A.property).2
        rcases hAi.2.2.2.2.2.2.2 with ⟨_, srf, hsrf, hcut⟩ | ⟨hd2, _⟩ | ⟨hd3, _⟩
        · exact ⟨srf, hsrf, hcut⟩
        · omega
        · omega
      choose surfOf hSurfOf hCutOf using hsurf_of
      let surfs := U₁.attach.image surfOf
      let allCurves := surfs.biUnion fun S => (divisorIdeal S (membershipTest f)).minimalPrimesFinset
      have himg_sub : U₁.image freshImage ⊆ allCurves := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        let A' : U₁ := ⟨A, hA⟩
        exact Finset.mem_biUnion.mpr ⟨surfOf A', Finset.mem_image.mpr ⟨A', Finset.mem_attach _ _, rfl⟩,
          Ideal.mem_minimalPrimesFinset.mpr (hCutOf A').minimal⟩
      have hnot_surf (S : JetIdeal) (hS : S ∈ surfs) : toGeneric (membershipTest f) ∉ S := by
        obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
        exact (hCutOf A').proper
      calc
        (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree (freshImage A) := hdeg_eq ▸ h1_le
        _ = ∑ P ∈ U₁.image freshImage, affineDegree P :=
          (Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))).symm
        _ ≤ ∑ P ∈ allCurves, affineDegree P :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _
        _ ≤ ∑ S ∈ surfs, ∑ P ∈ (divisorIdeal S (membershipTest f)).minimalPrimesFinset,
            affineDegree P :=
          sum_biUnion_le_78 _ _ _ affineDegree_nonneg
        _ ≤ ∑ S ∈ surfs, (h1.b : ℚ) * affineDegree S := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          let _ := (hSurfOf A').minimal.isPrime
          exact principalCut_sum_affineDegree_minimalPrimes_le (hnot_surf _ hS) hmemDeg
        _ = (h1.b : ℚ) * ∑ S ∈ surfs, affineDegree S := (Finset.mul_sum ..).symm
        _ ≤ (h1.b : ℚ) * (p.b * db.b : ℚ) :=
          mul_le_mul_of_nonneg_left (surface_sum_78 hf hq.proper hq.caps surfs fun S hS => by
            obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
            exact (hSurfOf A').minimal) (by positivity)
        _ = (h1.b * p.b * db.b : ℚ) := by ring
    have htotN : C₁.total ≤ h1.b * p.b * db.b := by
      exact_mod_cast htotQ
    calc
      C₁.union.card ≤ 2 * C₁.total := pieces_curve_capacity_integral_78 C₁ hm hcurves hpos
      _ ≤ 2 * (h1.b * p.b * db.b) := Nat.mul_le_mul_left 2 htotN
      _ = 2 * h1.b * p.b * db.b := by ring
  -- Piece 2: dim A = 2 surfaces
  let C₂ := piecesOf U₂ (marksOn Γ s) (fun _ _ _ h => (mem_marksOn.mp h).1)
  have hC₂_cap : C₂.union.card ≤ 4 * ceilDiv (133671 * h1.b * p.b) 2 := by
    have hsurfs : C₂.surfaces s := by
      intro i
      let A := U₂.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd2 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact surfaceSections_of_prime hAi.1 hd2
        (fun γ hγ => hdegΓ γ (mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (mem_marksOn.mp hγ).1)
        (fun γ hγ => (mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₂.degree i := fun i =>
      let A := U₂.equivFin.symm i
      degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.2.1
    have htotQ : 2 * (C₂.total : ℚ) ≤ (133671 * h1.b * p.b : ℚ) := by
      have h1_le : (C₂.total : ℚ) ≤ ∑ A ∈ U₂, affineDegree A := piecesOf_le_degree
      have himg_sub : U₂.image freshImage ⊆ properComponents f (membershipTest f) := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd2 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨_, hprop⟩ | ⟨hd3, _⟩
        · omega
        · exact hprop
        · omega
      have hprop_sum : ∑ P ∈ properComponents f (membershipTest f), affineDegree P ≤
          (h1.b * p.b : ℚ) := by
        unfold properComponents
        calc
          _ ≤ ∑ W ∈ (wholeComponents f).filter (fun W => toGeneric (membershipTest f) ∉ W),
              ∑ P ∈ (divisorIdeal W (membershipTest f)).minimalPrimesFinset, affineDegree P :=
            sum_biUnion_le_78 _ _ _ affineDegree_nonneg
          _ ≤ ∑ W ∈ (wholeComponents f).filter (fun W => toGeneric (membershipTest f) ∉ W),
              (h1.b : ℚ) * affineDegree W := by
            refine Finset.sum_le_sum fun W hW => ?_
            obtain ⟨hWmin, hnot⟩ := Finset.mem_filter.mp hW
            let _ := (Ideal.mem_minimalPrimesFinset.mp hWmin).isPrime
            exact principalCut_sum_affineDegree_minimalPrimes_le hnot hmemDeg
          _ = (h1.b : ℚ) * ∑ W ∈ (wholeComponents f).filter
              (fun W => toGeneric (membershipTest f) ∉ W), affineDegree W := (Finset.mul_sum ..).symm
          _ ≤ (h1.b : ℚ) * ∑ W ∈ wholeComponents f, affineDegree W :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => affineDegree_nonneg _) (by positivity)
          _ ≤ (h1.b : ℚ) * (p.b : ℚ) := mul_le_mul_of_nonneg_left (whole_sum_78 hf) (by positivity)
      calc
        2 * (C₂.total : ℚ) ≤ 2 * ∑ A ∈ U₂, affineDegree A :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ∑ A ∈ U₂, 2 * affineDegree A := Finset.mul_sum ..
        _ ≤ ∑ A ∈ U₂, 133671 * affineDegree (freshImage A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact surface_degree_bound_78 A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
        _ = 133671 * ∑ A ∈ U₂, affineDegree (freshImage A) := (Finset.mul_sum ..).symm
        _ = 133671 * ∑ P ∈ U₂.image freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ 133671 * ∑ P ∈ properComponents f (membershipTest f), affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ 133671 * ((h1.b : ℚ) * (p.b : ℚ)) :=
          mul_le_mul_of_nonneg_left hprop_sum (by positivity)
        _ = (133671 * h1.b * p.b : ℚ) := by ring
    have htotN : 2 * C₂.total ≤ 133671 * h1.b * p.b := by exact_mod_cast htotQ
    have htot_ceil : C₂.total ≤ ceilDiv (133671 * h1.b * p.b) 2 := by
      unfold ceilDiv; omega
    exact (pieces_surface_capacity_78 C₂ hm hsurfs hpos).trans (Nat.mul_le_mul_left 4 htot_ceil)
  -- Piece 3: dim A = 3 threefolds
  let C₃ := piecesOf U₃ (marksOn Γ s) (fun _ _ _ h => (mem_marksOn.mp h).1)
  have hC₃_cap : C₃.union.card ≤ 8 * p.b * h4.b ^ 2 := by
    have hthrees : ThreefoldPieces C₃ s := by
      intro i
      let A := U₃.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd3 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact threefoldSections_of_prime_78 hAi.1 hd3
        (fun γ hγ => hdegΓ γ (mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (mem_marksOn.mp hγ).1)
        (fun γ hγ => (mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₃.degree i := fun i =>
      let A := U₃.equivFin.symm i
      degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.2.1
    have htotQ : (C₃.total : ℚ) ≤ (p.b * h4.b ^ 2 : ℚ) := by
      have h1_le : (C₃.total : ℚ) ≤ ∑ A ∈ U₃, affineDegree A := piecesOf_le_degree
      have himg_sub : U₃.image freshImage ⊆ wholeComponents f := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd3 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨hd2, _⟩ | ⟨_, hwh⟩
        · omega
        · omega
        · exact hwh
      calc
        (C₃.total : ℚ) ≤ ∑ A ∈ U₃, affineDegree A := h1_le
        _ ≤ ∑ A ∈ U₃, affineDegree (freshImage A) * (h4.b : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact threefold_degree_bound_78 f A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2
            hAi.2.2.2.1 hAi.2.2.2.2.1 hAi.2.2.2.2.2.1
        _ = (∑ A ∈ U₃, affineDegree (freshImage A)) * (h4.b : ℚ) ^ 2 := (Finset.sum_mul ..).symm
        _ = (∑ P ∈ U₃.image freshImage, affineDegree P) * (h4.b : ℚ) ^ 2 := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ (∑ P ∈ wholeComponents f, affineDegree P) * (h4.b : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ (p.b : ℚ) * (h4.b : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right (whole_sum_78 hf) (by positivity)
    have htotN : C₃.total ≤ p.b * h4.b ^ 2 := by exact_mod_cast htotQ
    calc
      C₃.union.card ≤ 8 * C₃.total := threefold_pieces_capacity_78 C₃ hm hthrees hpos
      _ ≤ 8 * (p.b * h4.b ^ 2) := Nat.mul_le_mul_left 8 htotN
      _ = 8 * p.b * h4.b ^ 2 := by ring
  -- Combine all 3 pieces
  have hcover : Γ ⊆ C₁.union ∪ (C₂.union ∪ C₃.union) := by
    intro γ hγ
    let α : Γ := ⟨γ, hγ⟩
    have hAU : fA α ∈ U := Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩
    rcases hcaseA α with ⟨hd1, _⟩ | ⟨hd2, _⟩ | ⟨hd3, _⟩
    · exact Finset.mem_union_left _ (mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd1⟩, hγA α⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd2⟩, hγA α⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (mem_piecesOf.mpr ⟨fA α, Finset.mem_filter.mpr ⟨hAU, hd3⟩, hγA α⟩))
  have hcard : Γ.card ≤ C₁.union.card + C₂.union.card + C₃.union.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le C₁.union (C₂.union ∪ C₃.union)
    have h3 := Finset.card_union_le C₂.union C₃.union
    omega
  change Γ.card ≤ 2 * h1.b * p.b * db.b + 4 * ceilDiv (133671 * h1.b * p.b) 2 + 8 * p.b * h4.b ^ 2
  omega

theorem divisors_bound_tw {w Γ s} (hm : Messages6978 w Γ s) (f : Row 4)
    (hf : Irreducible f) (htpos : 0 < (shape f).t) (htw : K1_13.TrueWeightLE f 544035498)
    {db : Shape} (hdbCh : K1_13_7_1.Chamber db)
    (hdbFl : K1_13_7_1.Chamber ⟨db.b, db.j + 1, 1⟩)
    (hdbB : 1 ≤ db.b) (hdbJ : 2 ≤ db.j) (hdbP : db.b < K1.p)
    (D : Row 3) (hD : D ≠ 0) (hDcap : LowerCaps D db.b db.j)
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)) ∧
      atJet D (extend (s γ)) = 0) :
    Γ.card ≤ nonInvPrice78 (shape f) db + terminalPrice78 (shape f) db +
      continuedPrice78 (shape f) db := by
  classical
  obtain ⟨q, hq⟩ := reduce_78 f hf htpos hdbB hdbJ hdbP D hD hDcap
  let Γ_ni := Γ.filter fun γ =>
    ∃ surface : JetIdeal, LiftedSurface f q surface ∧
      surface ≤ markIdeal (extend (s γ)) ∧ toGeneric (lowerFlow q) ∉ surface
  let Γ_term := Γ.filter fun γ =>
    ∃ b : K1_13_6_2.Branch f (liftLower q) 1,
      b.r = 0 ∧ b.Contains (K1_13_6_2.actualPoint (extend (s γ)))
  let Γ_cont := Γ.filter fun γ =>
    ∃ surface P : JetIdeal, LiftedSurface f q surface ∧
      surface ≤ markIdeal (extend (s γ)) ∧ toGeneric (lowerFlow q) ∈ surface ∧
      (P = surface ∨ SimpleCut f surface P) ∧
      toGeneric (membershipTest f) ∈ P ∧ P ≤ markIdeal (extend (s γ))
  have hcover : Γ ⊆ Γ_ni ∪ (Γ_term ∪ Γ_cont) := by
    intro γ hγ
    have hγm := hmarks γ hγ
    have hqS : atJet q (extend (s γ)) = 0 := hq.roots _ hγm.2.2
    have hI : intersectionIdeal f (liftLower q) ≤ markIdeal (extend (s γ)) := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact K1_13_6_1.mem_markIdeal.mpr hγm.1.1
      · exact K1_13_6_1.mem_markIdeal.mpr (by rw [eval_liftLower]; exact hqS)
    let _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨surface, hmin, hsurfS⟩ := Ideal.exists_minimalPrimes_le hI
    have hleadS : toGeneric (liftLower (K1_13_1.anchorLead f)) ∉ surface := fun h => by
      have hm := K1_13_6_1.mem_markIdeal.mp (hsurfS h)
      rw [eval_liftLower, K1_13_1.eval_anchorLead] at hm
      exact hγm.1.2 hm
    have hsepS : toGeneric (separant f) ∉ surface := fun h =>
      hγm.2.1 (K1_13_6_1.mem_markIdeal.mp (hsurfS h))
    have hZ : LiftedSurface f q surface := ⟨hmin, hleadS, hsepS⟩
    by_cases hfl : toGeneric (lowerFlow q) ∈ surface
    · by_cases hmem : toGeneric (membershipTest f) ∈ surface
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hγ, surface, surface, hZ, hsurfS, hfl, Or.inl rfl, hmem, hsurfS⟩))
      · have hdegLt : (extend (s γ)).natDegree < taylorLength := by
          rw [Polynomial.natDegree_map]
          exact (hm.degree γ hγ).trans_lt (by decide)
        have hmemS : atJet (membershipTest f) (extend (s γ)) = 0 := by
          rw [membershipTest, eval_jetNumerator _ _ hγm.1.1,
            Polynomial.iterate_derivative_eq_zero hdegLt, mul_zero]
        have hdiv : divisorIdeal surface (membershipTest f) ≤ markIdeal (extend (s γ)) :=
          sup_le hsurfS (Ideal.span_le.mpr (by simpa using K1_13_6_1.mem_markIdeal.mpr hmemS))
        obtain ⟨P, hPmin, hPS⟩ := Ideal.exists_minimalPrimes_le hdiv
        by_cases hsimp : cycleLength (divisorIdeal surface (membershipTest f)) P hPmin.isPrime = 1 ∧
            toGeneric (nextTest f) ∈ P
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hγ, surface, P, hZ, hsurfS, hfl,
              Or.inr ⟨hmem, hPmin, hsimp.1, hsimp.2⟩,
              hPmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)), hPS⟩))
        · have hterm_disj : cycleLength (divisorIdeal surface (membershipTest f)) P hPmin.isPrime ≠ 1 ∨
              toGeneric (nextTest f) ∉ P := not_and_or.mp hsimp
          have hsepP : toGeneric (separant f) ∉ P := fun h =>
            hγm.2.1 (K1_13_6_1.mem_markIdeal.mp (hPS h))
          have hchart : CanonicalChart f surface 0 :=
            ⟨htpos, fun i hi => by
              have : i = 0 := by omega
              subst this; exact hmin.le (Ideal.subset_span (by simp)), hsepS⟩
          have hlen1 : (1 : ℕ∞) ≤ cycleLength (intersectionIdeal f (liftLower q)) surface hmin.isPrime := by
            rw [(hq.simple surface hZ).2]
          let br : K1_13_6_2.Branch f (liftLower q) 1 :=
            ⟨surface, 0, hmin, hlen1, hchart, hq.invariant surface hZ hfl, hmem, P, hPmin, hsepP, hterm_disj⟩
          have hcont_br : br.Contains (K1_13_6_2.actualPoint (extend (s γ))) :=
            ⟨hPS, fun h => hγm.2.1 (K1_13_6_1.mem_markIdeal.mp h)⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγ, br, rfl, hcont_br⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, surface, hZ, hsurfS, hfl⟩)
  have h1 := nonInv_bound_78 (hm.mono (Finset.filter_subset _ Γ)) f htpos hdbCh hdbFl hq
    (fun γ hγ => let hm := hmarks γ (Finset.mem_filter.mp hγ).1; ⟨hm.1, hm.2.1⟩)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h2 := terminal_bound_78 (hm.mono (Finset.filter_subset _ Γ)) f hf htpos hdbCh hq
    (fun γ hγ => let hm := hmarks γ (Finset.mem_filter.mp hγ).1; ⟨hm.1, hm.2.1⟩)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h3 := continued_bound_tw (hm.mono (Finset.filter_subset _ Γ)) f hf htw hq
    (fun γ hγ => let hm := hmarks γ (Finset.mem_filter.mp hγ).1; ⟨hm.1, hm.2.1⟩)
    (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hcard : Γ.card ≤ Γ_ni.card + Γ_term.card + Γ_cont.card := by
    have ha := Finset.card_le_card hcover
    have hb := Finset.card_union_le Γ_ni (Γ_term ∪ Γ_cont)
    have hc := Finset.card_union_le Γ_term Γ_cont
    omega
  change Γ_ni.card ≤ _ at h1
  change Γ_term.card ≤ _ at h2
  change Γ_cont.card ≤ _ at h3
  omega

end DivisorsPart2

/-- Generalized `totalPrice78` bound for ANY irreducible `Row 4` factor `R` with
    `1 ≤ (shape R).t ≤ 3` and `TrueWeightLE R 544035498` (covers ALL 316 `maxPersistentB24B`
    shapes for `T1` AND all 289 `maxPersistentB` shapes for `badR2`!). -/
theorem case2C_tw_totalPrice78
    {w : P3.I → P3.K} {Γ : Finset P3.K} {s : P3.K → Polynomial P3.K}
    (hm : Koala6978.Jet4.Messages6978 w Γ s)
    (R : K1_13.Row 4) (hR : Irreducible R)
    (ht1 : 1 ≤ (K1_13.shape R).t) (ht3 : (K1_13.shape R).t ≤ 3)
    (htw : K1_13.TrueWeightLE R 544035498)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor R (K1_13.extend (s γ)))
    (E : Low6969Fat.FatEquations)
    (hE : ∀ γ ∈ Γ, K1_13.atJet E.common (K1_13.extend (s γ)) = 0 ∨
      K1_13.OrderAt E.residual (K1_13.extend (s γ)) 18873) :
    ∃ kf : Fin 4, Γ.card ≤ totalPrice78 kf (K1_13.shape R).b (K1_13.shape R).j (K1_13.shape R).t := by
  classical
  have ht : 0 < (K1_13.shape R).t := by omega
  obtain ⟨k, D, P, Q, hDne, hDcap, hPpb, hQpb, hPres, hQres, hPQ, hsplit⟩ := buy_divisors_78 E
  obtain ⟨R₃, hR₃cap, hstrata⟩ := residual_strata_78 P Q hPQ hPres hQres
  have hdb_props : K1_13_7_1.Chamber (bucketBox78 k).1 ∧
      K1_13_7_1.Chamber ⟨(bucketBox78 k).1.b, (bucketBox78 k).1.j + 1, 1⟩ ∧
      1 ≤ (bucketBox78 k).1.b ∧ 2 ≤ (bucketBox78 k).1.j ∧ (bucketBox78 k).1.b < K1.p ∧
      K1_13_7_1.Chamber (bucketBox78 k).2 := by
    fin_cases k <;> refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide, ⟨by decide, by decide⟩⟩
  obtain ⟨hdbCh, hdbFl, hdbB, hdbJ, hdbP, hpbCh⟩ := hdb_props
  let Γ_sing := Γ.filter fun γ => ¬ K1_13_7.RegularAt R (K1_13.extend (s γ))
  let Γ_div := Γ.filter fun γ => K1_13_7.RegularAt R (K1_13.extend (s γ)) ∧ K1_13.atJet D (K1_13.extend (s γ)) = 0
  let Γ_high := Γ.filter fun γ => K1_13_7.RegularAt R (K1_13.extend (s γ)) ∧
    HighCurve78 P Q (K1_13_7.lowerPoint (K1_13.extend (s γ)))
  let Γ_iso := Γ.filter fun γ => K1_13_7.RegularAt R (K1_13.extend (s γ)) ∧
    IsolatedFat78 P Q R₃ (K1_13_7.lowerPoint (K1_13.extend (s γ)))
  have hcover : Γ ⊆ Γ_sing ∪ (Γ_div ∪ (Γ_high ∪ Γ_iso)) := by
    intro γ hγ
    by_cases hreg : K1_13_7.RegularAt R (K1_13.extend (s γ))
    · rcases hsplit (K1_13.extend (s γ)) (hE γ hγ) with hD0 | ⟨hPord, hQord⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hγ, hreg, hD0⟩))
      · rcases hstrata (K1_13.extend (s γ)) hPord hQord with hhc | hiso
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hγ, hreg, hhc⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hγ, hreg, hiso⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hreg⟩)
  have h1 := singular_bound_78 (hm.mono (Finset.filter_subset _ Γ : Γ_sing ⊆ Γ)) R hR ht ht3
    (fun γ hγ => let hf := Finset.mem_filter.mp hγ; ⟨hon γ hf.1, hf.2⟩)
  have h2 := divisors_bound_tw (hm.mono (Finset.filter_subset _ Γ : Γ_div ⊆ Γ)) R hR ht htw
    hdbCh hdbFl hdbB hdbJ hdbP D hDne hDcap
    (fun γ hγ => let hf := Finset.mem_filter.mp hγ; ⟨hon γ hf.1, hf.2.1, hf.2.2⟩)
  have h3 := highCurve_bound_78 (hm.mono (Finset.filter_subset _ Γ : Γ_high ⊆ Γ)) R ht
    (fun γ hγ => let hf := Finset.mem_filter.mp hγ; ⟨hon γ hf.1, hf.2.1⟩)
    hpbCh P Q hPpb hQpb (fun γ hγ => (Finset.mem_filter.mp hγ).2.2)
  have h4 : Γ_iso.card ≤ isolatedPrice78 := by
    let pts := Γ_iso.image fun γ => K1_13_7.lowerPoint (K1_13.extend (s γ))
    have hinj : Set.InjOn (fun γ => K1_13_7.lowerPoint (K1_13.extend (s γ))) (Γ_iso : Set P3.K) := by
      intro γ₁ hγ₁ γ₂ hγ₂ heq
      have h0 : K1_13_7.genericCoeff (K1_13.extend (s γ₁)) = K1_13_7.genericCoeff (K1_13.extend (s γ₂)) := by
        have := congrFun heq (0 : Fin 3)
        simpa only [K1_13_7.lowerPoint, K1_13.jet, Fin.val_zero, Polynomial.hasseDeriv_zero'] using this
      have hinjC : Function.Injective K1_13_7.genericCoeff :=
        (algebraMap K1_13_7.GenericX K1_13_7.GeometricX).injective.comp
          (IsFractionRing.injective (Polynomial K1_13.Geom) K1_13_7.GenericX)
      exact hm.distinct (Finset.filter_subset _ Γ hγ₁) (Finset.filter_subset _ Γ hγ₂)
        (Polynomial.map_injective K1_13.embed K1_13.embed.injective (hinjC h0))
    have hcard : pts.card = Γ_iso.card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    exact isolated_bound_78 P Q R₃ hPres hQres hR₃cap pts fun y hy => by
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hγ).2.2
  have hcard : Γ.card ≤ Γ_sing.card + Γ_div.card + Γ_high.card + Γ_iso.card := by
    have ha := Finset.card_le_card hcover
    have hb := Finset.card_union_le Γ_sing (Γ_div ∪ (Γ_high ∪ Γ_iso))
    have hc := Finset.card_union_le Γ_div (Γ_high ∪ Γ_iso)
    have hd := Finset.card_union_le Γ_high Γ_iso
    omega
  refine ⟨k, ?_⟩
  change Γ_sing.card ≤ _ at h1
  change Γ_div.card ≤ _ at h2
  change Γ_high.card ≤ _ at h3
  change Γ.card ≤ singularPrice78 (K1_13.shape R) + nonInvPrice78 (K1_13.shape R) (bucketBox78 k).1 +
    terminalPrice78 (K1_13.shape R) (bucketBox78 k).1 + continuedPrice78 (K1_13.shape R) (bucketBox78 k).1 +
    highCurvePrice78 (K1_13.shape R) (bucketBox78 k).2 + isolatedPrice78
  omega

end
end Koala6978.Jet4.Subcase2bCase2C24B
