import ProximityPrize.SubmissionLower.Merge03Geometry

/-! Selected geometry from Jet4_Subcase2bRow4, Jet4_Subcase2b5D. -/

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Subcase2bRow4
noncomputable section
open Polynomial Finset MvPolynomial
open K1_13 (Geom Row shape extend embed atJet)
open K1_13_2_2 (JetExp)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal divisorIdeal markIdeal cycleLength)
open Koala6978.Jet4.AlgGeo (hasseDeriv mem_support_hasseDeriv)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2b
open scoped BigOperators
section BankRouting
theorem genToGeo_toGen (R : Row 4) : genToGeo (toGen R) = toGeneric R := by
  change MvPolynomial.map (algebraMap GenericField GeoField)
    (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) R) =
    MvPolynomial.map K1_13_6.genericCoeffs R
  rw [MvPolynomial.map_map]; rfl
theorem cycleLength_comap_map_lt_p {f Q₁ : Row 4} {ZP : Ideal GeoJets}
    (hz : (intersectionIdeal f Q₁).IsMinimalPrime ZP)
    (hlen : cycleLength (intersectionIdeal f Q₁) ZP hz.isPrime < (K1.p : ℕ∞)) :
    cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hz.isPrime < (K1.p : ℕ∞) := by
  haveI : ZP.IsPrime := hz.isPrime
  have hle1 : intersectionIdeal f Q₁ ≤ (ZP.comap genToGeo).map genToGeo := by
    rw [intersectionIdeal, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx2
    · have hfZ : toGeneric f ∈ ZP := hz.le (Ideal.subset_span (Set.mem_insert _ _))
      have hfG : toGen f ∈ ZP.comap genToGeo := by rw [Ideal.mem_comap, genToGeo_toGen]; exact hfZ
      rw [← genToGeo_toGen]; exact Ideal.mem_map_of_mem genToGeo hfG
    · rw [Set.mem_singleton_iff] at hx2; subst hx2
      have hQZ : toGeneric Q₁ ∈ ZP := hz.le (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hQG : toGen Q₁ ∈ ZP.comap genToGeo := by rw [Ideal.mem_comap, genToGeo_toGen]; exact hQZ
      rw [← genToGeo_toGen]; exact Ideal.mem_map_of_mem genToGeo hQG
  have hlen_le : cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hz.isPrime ≤
      cycleLength (intersectionIdeal f Q₁) ZP hz.isPrime := by
    unfold cycleLength
    let L := Localization.AtPrime ZP
    let J1 := (intersectionIdeal f Q₁).map (algebraMap GeoJets L)
    let J2 := ((ZP.comap genToGeo).map genToGeo).map (algebraMap GeoJets L)
    have hJ : J1 ≤ J2 := Ideal.map_mono hle1
    exact Module.length_le_of_surjective (Submodule.factor hJ) (Submodule.factor_surjective hJ)
  exact lt_of_le_of_lt hlen_le hlen
end BankRouting
section ContinuedGen77
open K1_13 (Geom Row embed extend atJet shape TrueWeightLE)
open K1_13_6 (toGeneric genericCoeffs separant flowNumerator intersectionIdeal divisorIdeal cycleLength Invariant markIdeal)
open MvPolynomial (affineDegree affineDegree_nonneg)
open scoped BigOperators Polynomial
private theorem simple_saturation_gen_77 (g : Row 4) (surface P : K1_13_6_3.JetIdeal)
    (hdesc : (surface.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = surface)
    (hsimple : K1_13_6_3.SimpleCut g surface P) :
    ∀ x ∈ P.comap K1_13_6_3_1.sepToGeo,
      ∃ s ∉ P.comap K1_13_6_3_1.sepToGeo,
        s * x ∈ surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)} := by
  let _ : Algebra K1_13_6_3_1.SepJets GeoJets := K1_13_6_3_1.sepToGeo.toAlgebra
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
    surface.comap K1_13_6_3_1.sepToGeo ⊔ Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}
  have hJ : J.map (algebraMap K1_13_6_3_1.SepJets GeoJets) =
      divisorIdeal surface (K1_13_6.membershipTest g) := by
    change (surface.comap K1_13_6_3_1.sepToGeo ⊔
      Ideal.span {K1_13_6_3_1.rowToSep (K1_13_6.membershipTest g)}).map K1_13_6_3_1.sepToGeo = _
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
private theorem simpleCut_invariant_gen_77 {f Q : Row 4} {surface P : K1_13_6_3.JetIdeal}
    (hz : (intersectionIdeal f Q).IsMinimalPrime surface)
    (hlen : cycleLength (intersectionIdeal f Q) surface hz.isPrime < (K1.p : ℕ∞))
    (hsep : toGeneric (separant f) ∉ surface)
    (hI : Invariant f surface)
    (hcut : K1_13_6_3.SimpleCut f surface P) : Invariant f P := by
  let T := surface.comap K1_13_6_3_1.sepToGeo
  let q := P.comap K1_13_6_3_1.sepToGeo
  let s := K1_13_6_3_1.rowToSep (separant f)
  let e := K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)
  have : T.IsPrime := hz.isPrime.comap K1_13_6_3_1.sepToGeo
  have : q.IsPrime := hcut.minimal.isPrime.comap K1_13_6_3_1.sepToGeo
  obtain ⟨D, hD, hstable⟩ := K1_13_6_3_1_2.proof f surface hz.isPrime hI
  have hle : T ≤ q := Ideal.comap_mono (le_sup_left.trans hcut.minimal.le)
  have he : e ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.membershipTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.minimal.le (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hsat := simple_saturation_gen_77 f surface P (K1_13_6_3_1_1.proof f Q surface hz hlen) hcut
  have hs : s ∉ T := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (separant f)) ∉ surface
    rwa [K1_13_6_3_1.sepToGeo_rowToSep]
  have hsq : s ^ 2 ∣ e := P0_9_6_3.sep_sq_dvd_jet f D hD K1_13.taylorLength (by decide)
  have hs' : s ∉ q := P0_9_6_3.nonvanishing_of_simple_cut T q hle hs hsq hsat
  have hnext : K1_13_6_3_1.rowToSep (K1_13_6.nextTest f) ∈ q := by
    change K1_13_6_3_1.sepToGeo (K1_13_6_3_1.rowToSep (K1_13_6.nextTest f)) ∈ P
    rw [K1_13_6_3_1.sepToGeo_rowToSep]
    exact hcut.next
  change K1_13_6_3_1.rowToSep (K1_13_6.jetNumerator f (K1_13.taylorLength + 1)) ∈ q at hnext
  rw [P0_9_6_3.step_in_sep f D hD K1_13.taylorLength] at hnext
  change s * D e - (↑(2 * K1_13.taylorLength) : K1_13_6_3_1.SepJets) * D s * e ∈ q at hnext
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
private theorem surface_boundary_degree_gen_77 : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := K1_13_6_3.geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp embed).injective K1.p
  have hdeg : D.polynomial.natDegree < K1_13.taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : K1_13_6_3.genericArgument ≠ 0 := by
    have hinj : Function.Injective genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp
        (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [K1_13_6_3.genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      K1_13.taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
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
  have hcone : K1_13_6_3.extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin K1_13.taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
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
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (K1_13_6_3.extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp
    omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = K1_13_6_3.freshImage R := by
    rw [K1_13_6_3.freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap K1_13_6_3.freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 K1_13_6_3.freshJetMap (by simp [hi])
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
private theorem surface_degree_bound_gen_77 (A : K1_13_6_3.CoeffIdeal) (hA : A.IsPrime)
    (hAe : (K1_13_6_3.extendIdeal A).IsPrime) (hdim : K1_13_6_3.dimension A = 2)
    (hbir : K1_13_6_3.FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (K1_13_6_3.freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof
  have h3 := surface_boundary_degree_gen_77
  have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := K1_13_6_3.extendIdeal A
  let C := K1_13_6_3.freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal K1_13_6_3.FreshCoeffRing) : K1_13_6_3.JetIdeal := P.comap K1_13_6_3.freshJetMap
  let weight (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ :=
    K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree K1_13_6_3.freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : K1_13_6_3.dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (K1_13_6_3.extendIdeal A)
    simp only [affineDegree, hpoly]
  have hbirB : K1_13_6_3_5.IsBirationalOn K1_13_6_3_5.freshProjection B := hbir
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection
    K1_13_6_3_5.freshProjection_linear B hAe hdimB hbirB
  have hC : C.IsPrime := by
    let _ : B.IsPrime := hAe
    exact Ideal.IsPrime.comap K1_13_6_3.freshJetMap
  have hheight (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) :
      K1_13_6_3.dimension (image P) = 2 ∧
      2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr
      (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : K1_13_6_3.JetIdeal) (hQ : Q ∈ T) :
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
theorem continued_marks_of_integration_79 {w Γ s} (hm : Koala6979.Part19.Messages6979 w Γ s)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t)
    {bF bQ1 l1 : ℕ} (hFb : (shape F).b ≤ bF)
    (hQ1 : ¬ F ∣ Q1) (hQ1b : (shape Q1).b ≤ bQ1)
    (hprod : bF * bQ1 < K1.p) (hl1 : 1 ≤ l1)
    (integrate : ∀ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
      (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime →
      ∀ (P : K1_13_6_3.JetIdeal) (hp : P.IsPrime), ZP ≤ P →
      toGeneric F ∈ P → toGeneric Q1 ∈ P → toGeneric (separant F) ∉ P →
      toGeneric (K1_13_6.membershipTest F) ∈ P → Invariant F P →
      (P = ZP ∨ K1_13_6_3.SimpleCut F ZP P) →
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A ∧
      intersectionIdeal F Q1 ≤ K1_13_6_3.freshImage A ∧ K1_13_6_3.freshImage A ≤ P ∧
      toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < K1_13.taylorLength → P ≤ markIdeal S →
        atJet (separant F) S ≠ 0 → K1_13_6_3.coeffPoint S ∈ MvPolynomial.zeroLocus Geom A)
    (Γc : Finset K1.K) (hΓc_sub : Γc ⊆ Γ)
    (hΓc : ∀ γ ∈ Γc, Koala6978.Jet4.Descent.ContinuedMark77 F Q1 l1 (extend (s γ))) :
    l1 * Γc.card ≤
      2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) +
      2 * l1 * (133671 * (bF * bQ1)) := by
  classical
  have hmc := hm.mono hΓc_sub
  obtain ⟨hloc, hwt_sum⟩ := Koala6978.Jet4.Descent.cutCycle_bounds_77 hF hFt hQ1
  have hdegΓ : ∀ γ ∈ Γc, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hmc.degree γ hγ).trans_lt (by decide : Koala6979.Part19.messageDegreeCap < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γc : Set K1.K) :=
    P0_9_6_3.markPoint_inj hmc.distinct hdegΓ
  have hmemDeg : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤
      1 + 2 * K1_13.taylorLength * (bF - 1) := by
    have h1 : (toGeneric (K1_13_6.membershipTest F)).totalDegree ≤
        (K1_13_6.membershipTest F).totalDegree :=
      (K1_13_6_3_6.totalDegree_toGeneric _).le
    have h2 : (K1_13_6.membershipTest F).totalDegree ≤ 1 + 2 * K1_13.taylorLength * (bF - 1) :=
      P0_9_6_3.jetNumerator_degree hFb K1_13.taylorLength
    exact h1.trans h2
  have hclassify (γ : Γc) :
      ∃ A : K1_13_6_3.CoeffIdeal, A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧
        K1_13_6_3.FreshBirational A ∧
        toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γc s A ∧
        ((K1_13_6_3.dimension A = 1 ∧ ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
            (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
            K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A)) ∨
         (K1_13_6_3.dimension A = 2 ∧ (intersectionIdeal F Q1).IsMinimalPrime (K1_13_6_3.freshImage A))) := by
    obtain ⟨ZP, hz, hl_ge, hinvZ, hZS, hsepS, hcase⟩ := hΓc γ.val γ.property
    have hlen_lt : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime < (K1.p : ℕ∞) := by
      have hle := (hloc ZP hz).2.2
      have hprod' : (shape F).b * (shape Q1).b < K1.p :=
        (Nat.mul_le_mul hFb hQ1b).trans_lt hprod
      exact lt_of_le_of_lt hle (by exact_mod_cast hprod')
    have hsepZ : toGeneric (separant F) ∉ ZP := fun h =>
      hsepS (K1_13_6_1.mem_markIdeal.mp (hZS h))
    have hP_ex : ∃ (P : K1_13_6_3.JetIdeal) (hp : P.IsPrime),
        ZP ≤ P ∧ P ≤ markIdeal (extend (s γ.val)) ∧
        toGeneric (K1_13_6.membershipTest F) ∈ P ∧ Invariant F P ∧
        (P = ZP ∨ K1_13_6_3.SimpleCut F ZP P) := by
      rcases hcase with hmemZ | ⟨C, hcut, hCS⟩
      · exact ⟨ZP, hz.isPrime, le_rfl, hZS, hmemZ, hinvZ, Or.inl rfl⟩
      · have hinvC := simpleCut_invariant_gen_77 hz hlen_lt hsepZ hinvZ hcut
        have hZC : ZP ≤ C := le_sup_left.trans hcut.minimal.le
        have hmemC : toGeneric (K1_13_6.membershipTest F) ∈ C :=
          hcut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        exact ⟨C, hcut.minimal.isPrime, hZC, hCS, hmemC, hinvC, Or.inr hcut⟩
    obtain ⟨P, hp, hZP, hPS, hmemP, hinvP, hPcase⟩ := hP_ex
    have hFP : toGeneric F ∈ P := hZP (hz.le (Ideal.subset_span (Or.inl rfl)))
    have hQ1P : toGeneric Q1 ∈ P := hZP (hz.le (Ideal.subset_span (Or.inr rfl)))
    have hsepP : toGeneric (separant F) ∉ P := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hPS h))
    obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hFQ_le, hfresh_le, hFA, hsepA, hAspec⟩ :=
      integrate ZP hz hl_ge P hp hZP hFP hQ1P hsepP hmemP hinvP hPcase
    have hγA : γ.val ∈ K1_13_6_3.marksOn Γc s A := by
      refine K1_13_6_3.mem_marksOn.mpr ⟨γ.property, ?_⟩
      exact hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val γ.property)
        hPS hsepS
    have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
    letI : (K1_13_6_3.freshImage A).IsPrime := hfp
    obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hFQ_le
    have hTdim : K1_13_6_3.dimension T = 2 := (hloc T hT).1
    have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
      rw [← hAdim_eq, ← hTdim]
      exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
    have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
    have hPdim : K1_13_6_3.dimension P = if P = ZP then 2 else 1 := by
      rcases hPcase with rfl | hcut
      · simp [hZdim]
      · have hne : P ≠ ZP := fun heq => hcut.proper (heq ▸ hmemP)
        rw [if_neg hne]
        let _ : ZP.IsPrime := hz.isPrime
        have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hcut.proper hcut.minimal
        change K1_13_6_3.dimension P + 1 = K1_13_6_3.dimension ZP at hd
        omega
    have hAdim_ge : K1_13_6_3.dimension P ≤ K1_13_6_3.dimension A := by
      rw [← hAdim_eq]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
    by_cases hdim2 : K1_13_6_3.dimension A = 2
    · have hTeq : T = K1_13_6_3.freshImage A := by
        by_contra hne
        have hlt := P0_9_6_3.dim_lt_of_prime_lt hT.isPrime hfp (lt_of_le_of_ne hTA hne)
        omega
      exact ⟨A, hAp, hAe, hAbir, hFA, hsepA, hγA, Or.inr ⟨hdim2, hTeq ▸ hT⟩⟩
    · rcases hPcase with rfl | hcut
      · simp at hPdim; omega
      · have hne : P ≠ ZP := fun heq => hcut.proper (heq ▸ hmemP)
        rw [if_neg hne] at hPdim
        have hdim1 : K1_13_6_3.dimension A = 1 := by omega
        have hPeq : K1_13_6_3.freshImage A = P := by
          by_contra hne'
          have hlt := P0_9_6_3.dim_lt_of_prime_lt hfp hp (lt_of_le_of_ne hfresh_le hne')
          omega
        exact ⟨A, hAp, hAe, hAbir, hFA, hsepA, hγA, Or.inl ⟨hdim1, ZP, hz, hl_ge, hPeq.symm ▸ hcut⟩⟩
  choose fA hAp hAe hAbir hFA hsepA hγA hcaseA using hclassify
  let U := Γc.attach.image fA
  let U₁ := U.filter fun A => K1_13_6_3.dimension A = 1
  let U₂ := U.filter fun A => K1_13_6_3.dimension A = 2
  have hUinfo (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U) :
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        toGeneric F ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant F) ∉ K1_13_6_3.freshImage A ∧
        (K1_13_6_3.marksOn Γc s A).Nonempty ∧
        ((K1_13_6_3.dimension A = 1 ∧ ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
            (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
            K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A)) ∨
         (K1_13_6_3.dimension A = 2 ∧ (intersectionIdeal F Q1).IsMinimalPrime (K1_13_6_3.freshImage A))) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hAp γ, hAe γ, hAbir γ, hFA γ, hsepA γ, ⟨γ.val, hγA γ⟩, hcaseA γ⟩
  have hinjU : Set.InjOn K1_13_6_3.freshImage (U : Set K1_13_6_3.CoeffIdeal) := by
    intro A hA B hB heq
    have hAi := hUinfo A hA
    have hBi := hUinfo B hB
    exact P0_9_6_3.freshImage_injective F
      ⟨hAi.1, 0, hAi.2.2.2.1, hAi.2.2.2.2.1⟩
      ⟨hBi.1, 0, hBi.2.2.2.1, hBi.2.2.2.2.1⟩ heq
  have hcw_ge (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP)
      (hl_ge : (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime) :
      l1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) ZP := by
    have hne : cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc ZP hz).2.2
    have hle := ENat.toNat_le_toNat hl_ge hne
    change l1 ≤ (cycleLength (intersectionIdeal F Q1) ZP hz.isPrime).toNat at hle
    simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime] using hle

  let C₁ := K1_13_6_3.piecesOf U₁ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hC₁_cap : l1 * C₁.union.card ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) := by
    have hcurves : C₁.curves s := by
      intro i
      let A := U₁.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd1 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact K1_13_6_3.curveSections_of_prime hAi.1 hd1
        (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₁.degree i := fun i =>
      let A := U₁.equivFin.symm i
      K1_13_6_3.degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.1
    have htotQ : (l1 : ℚ) * (C₁.total : ℚ) ≤
        ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      have h1_le : (C₁.total : ℚ) ≤ ∑ A ∈ U₁, affineDegree A := K1_13_6_3.piecesOf_le_degree
      have hdeg_eq : ∑ A ∈ U₁, affineDegree A = ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
      have hsurf_of (A : U₁) : ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
          (l1 : ℕ∞) ≤ cycleLength (intersectionIdeal F Q1) ZP hz.isPrime ∧
          K1_13_6_3.SimpleCut F ZP (K1_13_6_3.freshImage A.val) := by
        have hAi := hUinfo A.val (Finset.mem_filter.mp A.property).1
        have hd1 := (Finset.mem_filter.mp A.property).2
        rcases hAi.2.2.2.2.2.2 with ⟨_, ZP, hz, hl_ge, hcut⟩ | ⟨hd2, _⟩
        · exact ⟨ZP, hz, hl_ge, hcut⟩
        · omega
      choose surfOf hSurfMin hSurfL hCutOf using hsurf_of
      let surfs := U₁.attach.image surfOf
      let allCurves := surfs.biUnion fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset
      have himg_sub : U₁.image K1_13_6_3.freshImage ⊆ allCurves := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        let A' : U₁ := ⟨A, hA⟩
        exact Finset.mem_biUnion.mpr ⟨surfOf A', Finset.mem_image.mpr ⟨A', Finset.mem_attach _ _, rfl⟩,
          Ideal.mem_minimalPrimesFinset.mpr (hCutOf A').minimal⟩
      have hsurfs_sub : surfs ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := by
        intro S hS
        obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
        exact Ideal.mem_minimalPrimesFinset.mpr (hSurfMin A')
      have hbiUnion_le : ∀ T : Finset K1_13_6_3.JetIdeal,
          ∑ P ∈ T.biUnion (fun S => (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
          ∑ S ∈ T, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P := by
        classical
        intro T
        refine Finset.induction_on T (by simp) ?_
        intro S s hS ih
        rw [Finset.biUnion_insert, Finset.sum_insert hS]
        have hsu : ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∪
              s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P ≤
            (∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P) +
            (∑ P ∈ s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P) := by
          have h := Finset.sum_union_inter (s₁ := (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset)
            (s₂ := s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset))
            (f := affineDegree)
          have hnn : 0 ≤ ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset ∩
              s.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest F)).minimalPrimesFinset), affineDegree P :=
            Finset.sum_nonneg fun _ _ => affineDegree_nonneg _
          linarith
        exact hsu.trans (add_le_add le_rfl ih)
      calc
        (l1 : ℚ) * (C₁.total : ℚ) ≤ (l1 : ℚ) * ∑ A ∈ U₁, affineDegree (K1_13_6_3.freshImage A) :=
          mul_le_mul_of_nonneg_left (hdeg_eq ▸ h1_le) (by positivity)
        _ = (l1 : ℚ) * ∑ P ∈ U₁.image K1_13_6_3.freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ (l1 : ℚ) * ∑ P ∈ allCurves, affineDegree P :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ (l1 : ℚ) * ∑ S ∈ surfs, ∑ P ∈ (divisorIdeal S (K1_13_6.membershipTest F)).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (hbiUnion_le surfs) (by positivity)
        _ ≤ (l1 : ℚ) * ∑ S ∈ surfs, ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          let _ := (hSurfMin A').isPrime
          exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le (hCutOf A').proper hmemDeg
        _ = ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ∑ S ∈ surfs, (l1 : ℚ) * affineDegree S := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) *
            ∑ S ∈ surfs, (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS => ?_) (by positivity)
          obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcw_ge _ (hSurfMin A') (hSurfL A'))
            (affineDegree_nonneg _)
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) *
            ∑ S ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
              (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) S : ℚ) * affineDegree S :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsurfs_sub fun _ _ _ =>
            mul_nonneg (by positivity) (affineDegree_nonneg _)) (by positivity)
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
        _ ≤ ((1 + 2 * K1_13.taylorLength * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
    have htotN : l1 * C₁.total ≤ (1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1) := by exact_mod_cast htotQ
    have hcap := Koala6979.Part19.pieces_curve_capacity_integral_79 C₁ hmc hcurves hpos
    calc l1 * C₁.union.card ≤ l1 * (2 * C₁.total) := Nat.mul_le_mul_left l1 hcap
      _ = 2 * (l1 * C₁.total) := by ring
      _ ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) := Nat.mul_le_mul_left 2 htotN

  let C₂ := K1_13_6_3.piecesOf U₂ (K1_13_6_3.marksOn Γc s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
  have hC₂_cap : C₂.union.card ≤ 2 * (133671 * (bF * bQ1)) := by
    have hsurfs : C₂.surfaces s := by
      intro i
      let A := U₂.equivFin.symm i
      have hAU := (Finset.mem_filter.mp A.property).1
      have hd2 := (Finset.mem_filter.mp A.property).2
      have hAi := hUinfo A.val hAU
      exact K1_13_6_3.surfaceSections_of_prime hAi.1 hd2
        (fun γ hγ => hdegΓ γ (K1_13_6_3.mem_marksOn.mp hγ).1)
        (hinjPt.mono fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos : ∀ i, 0 < C₂.degree i := fun i =>
      let A := U₂.equivFin.symm i
      K1_13_6_3.degreeAllowance_pos (hUinfo A.val (Finset.mem_filter.mp A.property).1).1
        (hUinfo A.val (Finset.mem_filter.mp A.property).1).2.2.2.2.2.1
    have htotQ : 2 * (C₂.total : ℚ) ≤ (133671 : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      have h1_le : (C₂.total : ℚ) ≤ ∑ A ∈ U₂, affineDegree A := K1_13_6_3.piecesOf_le_degree
      have himg_sub : U₂.image K1_13_6_3.freshImage ⊆ (intersectionIdeal F Q1).minimalPrimesFinset := by
        intro P hP
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        have hAi := hUinfo A (Finset.mem_filter.mp hA).1
        have hd2 := (Finset.mem_filter.mp hA).2
        rcases hAi.2.2.2.2.2.2 with ⟨hd1, _⟩ | ⟨_, hmin⟩
        · omega
        · exact Ideal.mem_minimalPrimesFinset.mpr hmin
      calc
        2 * (C₂.total : ℚ) ≤ 2 * ∑ A ∈ U₂, affineDegree A :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ∑ A ∈ U₂, 2 * affineDegree A := Finset.mul_sum ..
        _ ≤ ∑ A ∈ U₂, 133671 * affineDegree (K1_13_6_3.freshImage A) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAi := hUinfo A (Finset.mem_filter.mp hA).1
          exact surface_degree_bound_gen_77 A hAi.1 hAi.2.1 (Finset.mem_filter.mp hA).2 hAi.2.2.1
        _ = 133671 * ∑ A ∈ U₂, affineDegree (K1_13_6_3.freshImage A) := (Finset.mul_sum ..).symm
        _ = 133671 * ∑ P ∈ U₂.image K1_13_6_3.freshImage, affineDegree P := by
          rw [Finset.sum_image (hinjU.mono (Finset.filter_subset _ _))]
        _ ≤ 133671 * ∑ P ∈ (intersectionIdeal F Q1).minimalPrimesFinset, affineDegree P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => affineDegree_nonneg _) (by positivity)
        _ ≤ 133671 * ∑ P ∈ (intersectionIdeal F Q1).minimalPrimesFinset,
            (K1_13_6_3.cycleWeight (intersectionIdeal F Q1) P : ℚ) * affineDegree P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => ?_) (by positivity)
          have hz := Ideal.mem_minimalPrimesFinset.mp hP
          have hne : cycleLength (intersectionIdeal F Q1) P hz.isPrime ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc P hz).2.2
          have h1 : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F Q1) P := by
            have hle := ENat.toNat_le_toNat (hloc P hz).2.1 hne
            change 1 ≤ (cycleLength (intersectionIdeal F Q1) P hz.isPrime).toNat at hle
            simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime] using hle
          exact le_mul_of_one_le_left (affineDegree_nonneg _) (by exact_mod_cast h1)
        _ ≤ 133671 * (((shape F).b * (shape Q1).b : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hwt_sum (by positivity)
        _ ≤ (133671 : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul hFb hQ1b) (by positivity)
    have htotN : 2 * C₂.total ≤ 133671 * (bF * bQ1) := by exact_mod_cast htotQ
    have hcap := Koala6979.Part19.pieces_surface_capacity_79 C₂ hmc hsurfs hpos
    calc C₂.union.card ≤ 4 * C₂.total := hcap
      _ = 2 * (2 * C₂.total) := by ring
      _ ≤ 2 * (133671 * (bF * bQ1)) := Nat.mul_le_mul_left 2 htotN
  have hcov : Γc ⊆ C₁.union ∪ C₂.union := by
    intro γ hγ
    let γ' : Γc := ⟨γ, hγ⟩
    have hA_mem : fA γ' ∈ U := Finset.mem_image.mpr ⟨γ', Finset.mem_attach _ _, rfl⟩
    rcases hcaseA γ' with ⟨hd1, _⟩ | ⟨hd2, _⟩
    · apply Finset.mem_union_left
      have hA1 : fA γ' ∈ U₁ := Finset.mem_filter.mpr ⟨hA_mem, hd1⟩
      exact Finset.mem_biUnion.mpr ⟨U₁.equivFin ⟨fA γ', hA1⟩, Finset.mem_univ _, by
        simpa [C₁, K1_13_6_3.piecesOf] using hγA γ'⟩
    · apply Finset.mem_union_right
      have hA2 : fA γ' ∈ U₂ := Finset.mem_filter.mpr ⟨hA_mem, hd2⟩
      exact Finset.mem_biUnion.mpr ⟨U₂.equivFin ⟨fA γ', hA2⟩, Finset.mem_univ _, by
        simpa [C₂, K1_13_6_3.piecesOf] using hγA γ'⟩
  have htot := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  calc
    l1 * Γc.card ≤ l1 * (C₁.union.card + C₂.union.card) := Nat.mul_le_mul_left l1 htot
    _ = l1 * C₁.union.card + l1 * C₂.union.card := Nat.mul_add ..
    _ ≤ 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) +
        l1 * (2 * (133671 * (bF * bQ1))) :=
      Nat.add_le_add hC₁_cap (Nat.mul_le_mul_left l1 hC₂_cap)
    _ = 2 * ((1 + 2 * K1_13.taylorLength * (bF - 1)) * (bF * bQ1)) +
        2 * l1 * (133671 * (bF * bQ1)) := by ring
end ContinuedGen77
section BasisLayers77
open K1_13 (Geom Row embed extend atJet shape)
open P3 (K)
open scoped BigOperators Polynomial
theorem trueWeight_hasseDeriv {P : Row 4} {B : ℕ} (hP : K1_13.TrueWeightLE P B) (α : JetExp) :
    K1_13.TrueWeightLE (Koala6978.Jet4.AlgGeo.hasseDeriv α P) B := by
  intro e he
  have hadd := Koala6978.Jet4.AlgGeo.mem_support_hasseDeriv he
  have hcoeff : ((Koala6978.Jet4.AlgGeo.hasseDeriv α P).coeff e).natDegree ≤ (P.coeff (e + α)).natDegree := by
    rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, ← Polynomial.C_eq_natCast]
    exact Polynomial.natDegree_C_mul_le _ _
  have hwt_le : e.sum (fun i a => (133671 - i.val) * a) ≤
      (e + α).sum (fun i a => (133671 - i.val) * a) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by simp)
  have h0 := hP (e + α) hadd
  omega
end BasisLayers77
end
end Koala6978.Jet4.Subcase2bRow4
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
namespace Koala6978.Jet4.Subcase2b5D
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row)
open K1_13_6 (GeoField GenericField separant)
open Koala6978.Jet4.AlgGeo (hasseDeriv)
open MvPolynomial (affineDegree affineDegree_nonneg)
open scoped BigOperators
theorem trueWeight_separant {P : Row 4} {D : ℕ} (hP : K1_13.TrueWeightLE P D) :
    K1_13.TrueWeightLE (separant P) D := by
  have h := Koala6978.Jet4.Subcase2bRow4.trueWeight_hasseDeriv hP (Finsupp.single (3 : Fin 4) 1)
  have heq : separant P = hasseDeriv (Finsupp.single (3 : Fin 4) 1) P := by
    ext m
    rw [separant, MvPolynomial.coeff_pderiv, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
    rw [Fin.prod_univ_four]
    simp [Finsupp.single_apply, mul_comm]
  rwa [heq]
theorem trueWeight_iter_separant {P : Row 4} {D : ℕ} (hP : K1_13.TrueWeightLE P D) (k : ℕ) :
    K1_13.TrueWeightLE ((separant^[k]) P) D := by
  induction k with
  | zero => exact hP
  | succ k ih => rw [Function.iterate_succ_apply']; exact trueWeight_separant ih
private theorem surface_boundary_degree_5d : K1_13_6_3_5.c3 := by
  intro R hR hprime hhom hdim
  let _ : Algebra Geom GeoField := K1_13_6_3.geomConstants.toAlgebra
  have hdiv : K1_13_6_3_5_3.c2 :=
    K1_13_6_3_5_3_2.of_children K1_13_6_3_5_3_2_1.proof K1_13_6_3_5_3_2_2.proof
  have hproj : K1_13_6_3_5_3.c3 :=
    K1_13_6_3_5_3_3.of_children K1_13_6_3_5_3_3_1.proof K1_13_6_3_5_3_3_2.proof
      K1_13_6_3_5_3_3_3.proof K1_13_6_3_5_3_3_4.proof
  obtain ⟨D⟩ := K1_13_6_3_5_3_1.proof R hR hprime hhom hdim
  have hdivD := hdiv GeoField D.Fresh D.freshCurve
  let : CharP D.Old K1.p := charP_of_injective_ringHom
    ((algebraMap Geom D.Old).comp K1_13.embed).injective K1.p
  have hdeg : D.polynomial.natDegree < K1_13.taylorLength := Nat.lt_succ_iff.mpr D.degree_le
  have hchar : D.polynomial.natDegree < K1.p := D.degree_le.trans_lt (by decide)
  let B := K1_13_6_3_5_3.factorsOfMonic D.monic hchar (by decide : 2 < K1.p)
  let z := fun i => (B.factor i).eval₂ D.includeOld D.center
  let r₃ := K1_13_6_3_5_3.ratios (D.jets (n := 3)) 0
  let r₄ := K1_13_6_3_5_3.ratios (D.jets (n := 4)) 0
  have hc₀ : K1_13_6_3.genericArgument ≠ 0 := by
    have hinj : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    simpa only [K1_13_6_3.genericArgument, map_zero] using
      hinj.ne (show (Polynomial.X : Polynomial Geom) ≠ 0 from Polynomial.X_ne_zero)
  have hv (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :=
    K1_13_6_3_5_3_6.proof D.Old D.Fresh D.includeOld D.center D.polynomial B v.value
      K1_13.taylorLength hdeg (v.on_constants _ hc₀) D.independent (K1_13_6_3_5_3_5.proof R D v)
  have hcoeff : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients =
      ∑ i, B.multiplicity i *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.poleOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value D.coefficients =
          ∑ i, B.multiplicity i * K1_13_6_3_5_3.poleOrder v.value (z i) := (hv v).1
    unfold K1_13_6_3_5_3.tupleHeight; simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).1)
  have hjet : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ =
      ∑ i, min (B.multiplicity i) 2 *
        ∑ᶠ v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh, K1_13_6_3_5_3.zeroOrder v.value (z i) := by
    have hp (v : K1_13_6_3_5_3.CurvePlace GeoField D.Fresh) :
        K1_13_6_3_5_3.tuplePole v.value r₃ =
          ∑ i, min (B.multiplicity i) 2 * K1_13_6_3_5_3.zeroOrder v.value (z i) := (hv v).2
    unfold K1_13_6_3_5_3.tupleHeight; simp_rw [hp]
    exact K1_13_6_3_5_3.finsum_weighted _ _ (fun i => (hdivD (z i)).2.1)
  have hmore : K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₃ ≤
      K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ :=
    K1_13_6_3_5_3.tupleHeight_le_of_inclusion hdivD r₃ r₄ (Fin.castLE (by decide : 3 ≤ 4)) (fun _ => rfl)
  have hcmp : 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh D.coefficients ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh r₄ := by
    refine le_trans ?_ (Nat.mul_le_mul_left 133671 hmore)
    rw [hcoeff, hjet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [(hdivD (z i)).2.2.1, ← mul_assoc, ← mul_assoc]; apply Nat.mul_le_mul_right
    have hm : B.multiplicity i ≤ 133671 := (B.le_degree i).trans D.degree_le; omega
  let u := D.coefficients; let v := D.jets (n := 4)
  have hcone : K1_13_6_3.extendIdeal R = K1_13_6_3_5_3.coneIdeal GeoField u := D.equation
  let i : Fin K1_13.taylorLength := ⟨D.polynomial.natDegree, hdeg⟩
  have hi : u i = 1 := by
    simp [u, i, K1_13_6_3_5_3.FreshCurve.coefficients, K1_13_6_3_5_3.coefficientTuple,
      Polynomial.coeff_natDegree, D.monic.leadingCoeff]
  have hu : K1_13_6_3_5_3.ratios u i = u := by funext j; simp [K1_13_6_3_5_3.ratios, hi]
  have hv₀ : v 0 ≠ 0 := K1_13_6_3_5_3.jet_zero_nonzero D 0 rfl
  have hgen : K1_13_6_3_5_3.ratioField GeoField u i = ⊤ := by rw [K1_13_6_3_5_3.ratioField, hu]; exact D.generates
  obtain ⟨hpositive, hsource⟩ := hproj GeoField D.Fresh _ D.freshCurve hdivD u i (by simp [hi])
  have hpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u := by
    rw [← hu]; exact hpositive.mp (by rw [hu]; exact D.nonconstant)
  have hs : (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) = affineDegree (K1_13_6_3.extendIdeal R) := by
    have h := (hsource (by simpa only [hu] using hpos)).2
    rwa [hu, hgen, IntermediateField.finrank_top, Nat.cast_one, one_mul, ← hcone] at h
  have hjpos : 0 < K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) := by
    change 2 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u ≤
      133671 * K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) at hcmp; omega
  have himage : K1_13_6_3_5_3.coneIdeal GeoField v = K1_13_6_3.freshImage R := by
    rw [K1_13_6_3.freshImage, D.equation]
    change RingHom.ker (K1_13_6_3_5_3.coneEval GeoField v) =
      (RingHom.ker (K1_13_6_3_5_3.coneEval GeoField u)).comap K1_13_6_3.freshJetMap
    rw [RingHom.comap_ker, K1_13_6_3_5_3.cone_eval_jets D]
  have hrank := K1_13_6_3_5_3_4.proof GeoField D.Fresh _ _ u i v 0 K1_13_6_3.freshJetMap (by simp [hi])
    hv₀ hgen (K1_13_6_3_5_3.cone_eval_jets D)
  rw [← hcone] at hrank
  obtain ⟨hdim', ht⟩ := (hproj GeoField D.Fresh _ D.freshCurve hdivD v 0 hv₀).2 hjpos
  rw [himage, ← hrank] at ht
  refine ⟨himage ▸ hdim', ?_⟩
  have hcmp' : 2 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh u : ℚ) ≤
      133671 * (K1_13_6_3_5_3.tupleHeight GeoField D.Fresh (K1_13_6_3_5_3.ratios v 0) : ℚ) := by exact_mod_cast hcmp
  rw [hs, ht] at hcmp'; simpa only [mul_assoc] using hcmp'
theorem surface_degree_bound_5d (A : K1_13_6_3.CoeffIdeal) (hA : A.IsPrime)
    (hAe : (K1_13_6_3.extendIdeal A).IsPrime) (hdim : K1_13_6_3.dimension A = 2)
    (hbir : K1_13_6_3.FreshBirational A) :
    2 * affineDegree A ≤ 133671 * affineDegree (K1_13_6_3.freshImage A) := by
  classical
  have h1 := K1_13_6_3_5_1.of_children K1_13_6_3_5_1_1.proof K1_13_6_3_5_1_2.proof
  have h2 := K1_13_6_3_5_2.proof; have h3 := surface_boundary_degree_5d; have h4 := K1_13_6_3_5_4.proof
  have h5 := K1_13_6_3_5_5.of_children K1_13_6_3_5_5_1.proof K1_13_6_3_5_5_2.proof
    K1_13_6_3_5_5_3.proof K1_13_6_3_5_5_4.proof
  let B := K1_13_6_3.extendIdeal A; let C := K1_13_6_3.freshImage A
  let S := (K1_13_6_3_5.boundaryIdeal B).minimalPrimesFinset
  let T := (K1_13_6_3_5.boundaryIdeal C).minimalPrimesFinset
  let image (P : Ideal K1_13_6_3.FreshCoeffRing) : K1_13_6_3.JetIdeal := P.comap K1_13_6_3.freshJetMap
  let weight (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal B) P
  let rank (P : Ideal K1_13_6_3.FreshCoeffRing) : ℕ := K1_13_6_3_5.residueDegree K1_13_6_3.freshJetMap P
  obtain ⟨hpoly, hdescend⟩ := h2 A hA
  have hdimB : K1_13_6_3.dimension B = 2 := (congrArg Polynomial.natDegree hpoly).trans hdim
  have hdegree : affineDegree A = affineDegree B := by
    change affineDegree A = affineDegree (K1_13_6_3.extendIdeal A); simp only [affineDegree, hpoly]
  obtain ⟨hdimC, hproject⟩ := h4 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hdimB hbir
  have hC : C.IsPrime := by let _ : B.IsPrime := hAe; exact Ideal.IsPrime.comap K1_13_6_3.freshJetMap
  have hheight (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) :
      K1_13_6_3.dimension (image P) = 2 ∧ 2 * affineDegree P ≤ 133671 * (rank P : ℚ) * affineDegree (image P) := by
    have hp := Ideal.mem_minimalPrimesFinset.mp hP
    obtain ⟨R, hR, rfl⟩ := hdescend P hp
    obtain ⟨hd, hhom⟩ := (h1 _ _ A hA hdim).1 R hR
    exact h3 R hR.isPrime hp.isPrime hhom hd
  have hmaps (P : Ideal K1_13_6_3.FreshCoeffRing) (hP : P ∈ S) : image P ∈ T :=
    Ideal.mem_minimalPrimesFinset.mpr (hproject P (Ideal.mem_minimalPrimesFinset.mp hP) (hheight P hP).1)
  have hfibre (Q : K1_13_6_3.JetIdeal) (hQ : Q ∈ T) :
      (∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P) ≤
        K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q :=
    h5 _ _ _ K1_13_6_3_5.freshProjection K1_13_6_3_5.freshProjection_linear B hAe hbir Q
      (Ideal.mem_minimalPrimesFinset.mp hQ)
  calc 2 * affineDegree A = 2 * ∑ P ∈ S, (weight P : ℚ) * affineDegree P := by rw [hdegree, (h1 _ _ B hAe hdimB).2]
    _ ≤ ∑ P ∈ S, 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P hP => ?_; push_cast
      calc 2 * ((weight P : ℚ) * affineDegree P) = (weight P : ℚ) * (2 * affineDegree P) := by ring
        _ ≤ (weight P : ℚ) * (133671 * (rank P : ℚ) * affineDegree (image P)) :=
          mul_le_mul_of_nonneg_left (hheight P hP).2 (by positivity)
        _ = _ := by ring
    _ = ∑ Q ∈ T, ∑ P ∈ S.filter (fun P => image P = Q),
          133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree (image P) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ Q ∈ T, 133671 * (K1_13_6_3_5.boundaryWeight (K1_13_6_3_5.boundaryIdeal C) Q : ℚ) * affineDegree Q := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      calc _ = ∑ P ∈ S.filter (fun P => image P = Q), 133671 * ((weight P * rank P : ℕ) : ℚ) * affineDegree Q :=
            Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]
        _ = 133671 * ((∑ P ∈ S.filter (fun P => image P = Q), weight P * rank P : ℕ) : ℚ) * affineDegree Q := by
            rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hfibre Q hQ) (by positivity)) (affineDegree_nonneg Q)
    _ = 133671 * affineDegree C := by
      rw [(h1 _ _ C hC hdimC).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
end
end Koala6978.Jet4.Subcase2b5D
end

#print axioms Koala6978.Jet4.Subcase2bRow4.continued_marks_of_integration_79
#print axioms Koala6978.Jet4.Subcase2bRow4.cycleLength_comap_map_lt_p
