import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted
import ProximityPrize.SubmissionLower.Stage82
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Axis82
noncomputable section
open Koala6978.ShaveS2Weighted
open Finset Polynomial
open Koala6978.ShaveS2Core
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet SeedField FibreRing)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2_2_4 (Plane PlaneProper ColengthAtMost)
open K1_14_2_2_4 (HighOn pairCap residualShape highCap highScale cancel_fixed)
open K1_14_3 (Surface Parent ProjectedProduct NoMovingCommon)
open P1_7_4 (pairedCap sharedBound cornerBound pairMinSeed pairMinOrdinate)
open scoped Classical BigOperators
private theorem minimal_of_axis_gen {F : Type} [Field F] (φ : Ambient →+* Plane F)
    (hprime : ∀ I : Ideal Ambient, I.IsPrime → I.map φ ≠ ⊤ →
      (I.map φ).IsPrime ∧ (I.map φ).comap φ = I)
    {J I : Ideal Ambient} [Module.Finite F (Plane F ⧸ J.map φ)]
    (hI : I.IsPrime) (hIJ : J ≤ I) (hsurv : I.map φ ≠ ⊤) :
    I ∈ J.minimalPrimes := by
  refine ⟨⟨hI, hIJ⟩, ?_⟩
  intro H hH hHI
  have hmap : H.map φ ≤ I.map φ := Ideal.map_mono hHI
  have hHsurv : H.map φ ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
  obtain ⟨hHprime, hHcomap⟩ := hprime H hH.1 hHsurv
  have hIcomap := (hprime I hI hsurv).2
  have hle : J.map φ ≤ H.map φ := Ideal.map_mono hH.2
  let : Module.Finite F (Plane F ⧸ H.map φ) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  let : (H.map φ).IsPrime := hHprime
  let : IsArtinianRing (Plane F ⧸ H.map φ) := IsArtinianRing.of_finite F _
  have hmax : (H.map φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have heq : H.map φ = I.map φ := hmax.eq_of_le hsurv hmap
  exact ((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le

private theorem weighted_plane_bound {F : Type} [Field F] (φ : Ambient →+* Plane F)
    (hflat : @Module.Flat Ambient (Plane F) _ _ (@Algebra.toModule _ _ _ _ φ.toAlgebra))
    (hprime : ∀ I : Ideal Ambient, I.IsPrime → I.map φ ≠ ⊤ →
      (I.map φ).IsPrime ∧ (I.map φ).comap φ = I)
    (P Q : Jet) (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ)
    (hfinJ : Module.Finite F (Plane F ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map φ))
    (hd : ∀ I ∈ S, 0 < d I)
    (hlocal : ∀ I ∈ S, ∃ hA : Active I,
      Module.finrank F (Plane F ⧸ I.map φ) ≠ 0 →
        (d I : ℕ∞) ≤ K1_14_2_2_4.localLength P Q I hA.prime) :
    (∑ I ∈ S, d I * Module.finrank F (Plane F ⧸ I.map φ)) ≤
      Module.finrank F (Plane F ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map φ) := by
  classical
  let : Algebra Ambient (Plane F) := φ.toAlgebra
  let : Module.Flat Ambient (Plane F) := hflat
  let J : Ideal Ambient := K1_14_2_2_4_5.RowIdeal P Q
  let : Module.Finite F (Plane F ⧸ J.map φ) := hfinJ
  let T := S.filter fun I => Module.finrank F (Plane F ⧸ I.map φ) ≠ 0
  have active (I : T) : Active (I : Ideal Ambient) :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose
  let point : T ↪ PrimeSpectrum Ambient :=
    ⟨fun I => ⟨I, (active I).prime⟩, fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
  have length_ge (I : T) : (d I : ℕ∞) ≤ K1_14_3_4_4.localColength (point I) J :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
      (Finset.mem_filter.mp I.property).2
  have survives (I : T) : (I : Ideal Ambient).map φ ≠ ⊤ := by
    intro htop
    let : Subsingleton (Plane F ⧸ (I : Ideal Ambient).map φ) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (Finset.mem_filter.mp I.property).2 (Module.finrank_eq_zero_of_subsingleton F _)
  have hle_J (I : T) : J ≤ (point I).asIdeal := by
    by_contra hn
    have h := length_ge I
    rw [K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
    exact (hd I (Finset.mem_filter.mp I.property).1).not_ge (ENat.natCast_le_natCast.mp (show (d I : ℕ∞) ≤ (0 : ℕ) from h))
  have minimal (I : T) : (point I).asIdeal ∈ J.minimalPrimes :=
    minimal_of_axis_gen φ hprime (active I).prime (hle_J I) (survives I)
  let qs := T.attach.map point
  have hmin (q : PrimeSpectrum Ambient) (hq : q ∈ qs) : q.asIdeal ∈ J.minimalPrimes := by
    obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hq
    exact minimal I
  have hweighted := K1_14_3_4_4.weighted_lengths
    (S := Plane F) (k := F) J qs hmin J le_rfl
  change (∑ q ∈ qs, K1_14_3_4_4.localColength q J *
    Module.length F (Plane F ⧸ q.asIdeal.map φ)) ≤
      Module.length F (Plane F ⧸ J.map φ) at hweighted
  rw [Module.length_eq_finrank F (Plane F ⧸ J.map φ),
    show qs = T.attach.map point from rfl, Finset.sum_map] at hweighted
  have hsum : (∑ I ∈ T.attach, (d I : ℕ∞) * (Module.finrank F (Plane F ⧸ (I : Ideal Ambient).map φ) : ℕ∞)) ≤
      (Module.finrank F (Plane F ⧸ J.map φ) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans hweighted
    change _ ≤ K1_14_3_4_4.localColength (point I) J * Module.length F (Plane F ⧸ (I : Ideal Ambient).map φ)
    let : Module.Finite F (Plane F ⧸ (I : Ideal Ambient).map φ) :=
      Module.Finite.of_surjective
        (Ideal.Quotient.factorₐ F (Ideal.map_mono (hle_J I))).toLinearMap
        (Ideal.Quotient.factor_surjective (Ideal.map_mono (hle_J I)))
    rw [Module.length_eq_finrank]
    exact mul_le_mul_left (length_ge I) _
  rw [Finset.sum_attach T (fun I => (d I : ℕ∞) * (Module.finrank F (Plane F ⧸ I.map φ) : ℕ∞))] at hsum
  have he : (∑ I ∈ S, d I * Module.finrank F (Plane F ⧸ I.map φ)) =
      ∑ I ∈ T, d I * Module.finrank F (Plane F ⧸ I.map φ) := by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    by_cases h : Module.finrank F (Plane F ⧸ I.map φ) = 0 <;> simp [h]
  rw [he]
  apply ENat.natCast_le_natCast.mp
  simpa only [Nat.cast_sum, Nat.cast_mul] using hsum
theorem varying (ax : Fin 2) (P Q : Jet)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hrel : IsRelPrime (toJet P) (toJet Q))
    {u1 J1 u2 J2 : ℕ}
    (hPu : (axisRowMap ax P).degreeOf 0 ≤ u1) (hPJ : (axisRowMap ax P).degreeOf 1 ≤ J1)
    (hQu : (axisRowMap ax Q).degreeOf 0 ≤ u2) (hQJ : (axisRowMap ax Q).degreeOf 1 ≤ J2)
    (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ) (hd : ∀ I ∈ S, 0 < d I)
    (hlocal : ∀ I ∈ S, ∃ hA : Active I,
      axisLength ax I ≠ 0 →
        (d I : ℕ∞) ≤ K1_14_2_2_4.localLength P Q I hA.prime) :
    (∑ I ∈ S, d I * axisLength ax I) ≤ u1 * J2 + u2 * J1 := by
  have hmapJ : (K1_14_2_2_4_5.RowIdeal P Q).map (axisPlaneMap ax) =
      Ideal.span ({axisRowMap ax P, axisRowMap ax Q} : Set (Plane SeedField)) := by
    simp [K1_14_2_2_4_5.RowIdeal, Ideal.map_span, axisRowMap]
  have hB : ColengthAtMost (axisRowMap ax P) (axisRowMap ax Q) (u1 * J2 + u2 * J1) :=
    K1_14_2_2_2_4_3.proof SeedField (axisRowMap ax P) (axisRowMap ax Q) u1 J1 u2 J2
      (axis_rowMap_proper_of_relPrime ax hP hQ hrel) hPu hPJ hQu hQJ
  have hfinJ : Module.Finite SeedField (Plane SeedField ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map (axisPlaneMap ax)) := by
    rw [hmapJ]; exact hB.1
  have hbd := weighted_plane_bound (axisPlaneMap ax) (axis_flat ax)
    (fun I hI hne => (axis_prime_transport ax I hI).resolve_left hne)
    P Q S d hfinJ hd hlocal
  have hfin_le : Module.finrank SeedField (Plane SeedField ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map (axisPlaneMap ax)) ≤
      u1 * J2 + u2 * J1 := by
    rw [hmapJ]; exact hB.2
  exact hbd.trans hfin_le

private theorem residual_power_aux {e f T : Equation} {r b : ℕ} (h : IsRelPrime e f)
    (hd : e ^ r ∣ f ^ b * T) : e ^ r ∣ T := by
  let : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid
  exact h.pow.dvd_of_dvd_mul_left hd

theorem weighted_high (ax : Fin 2)
    (H : Equation) (P Q : Jet) (S : Finset (Ideal Ambient)) (d : Ideal Ambient → ℕ)
    (hH : H ≠ 0) (hp : H.natDegree < p) (hr : ∀ I ∈ S, 0 < d I)
    (hP : Polynomial.C H ∣ P) (hQ : Polynomial.C H ∣ Q)
    (hS : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧ HighOn H (d I) I) :
    (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
    (∑ I ∈ S, d I * axisLength ax I) ≤ KoalaRect.axisDegree H ax := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image S d hs
    let r := d I
    have hr0 : 0 < r := hr I hI
    obtain ⟨f, hf, hpos, hpow, _⟩ := (hS I hI).2.2
    obtain ⟨T, hfac⟩ := hpow
    change H = f ^ r * T at hfac
    have hT : T ≠ 0 := fun hz => hH (by simp [hfac, hz])
    have hdeg : H.natDegree = r * f.natDegree + T.natDegree := by
      rw [hfac, natDegree_mul (pow_ne_zero _ hf.ne_zero) hT, natDegree_pow]
    have hax : KoalaRect.axisDegree H ax = r * KoalaRect.axisDegree f ax + KoalaRect.axisDegree T ax := by
      rw [hfac, KoalaRect.axisDegree_mul (pow_ne_zero _ hf.ne_zero) hT ax,
        KoalaRect.axisDegree_pow hf.ne_zero r ax]
    have hfd : f ∣ H := (dvd_pow_self f hr0.ne').trans ⟨T, hfac⟩
    have hTd : T ∣ H := ⟨f ^ r, hfac.trans (mul_comm _ _)⟩
    let on (J : Ideal Ambient) := toJet (Polynomial.C f) ∈ J
    have hg := axis_high_graph_mass ax f P Q (S.filter on) 1 hf.ne_zero ((natDegree_le_of_dvd hfd hH).trans_lt hp) (by decide)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hfd).trans hP)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hfd).trans hQ)
      (fun J hJ => by
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        exact ⟨(hS J hm).1, (hS J hm).2.1, f, hf, hpos, by simp, ho⟩)
    have ht := weighted_high ax T P Q (S.filter fun J => ¬ on J) d hT
      ((natDegree_le_of_dvd hTd hH).trans_lt hp) (fun J hJ => hr J (Finset.mem_filter.mp hJ).1)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hTd).trans hP)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hTd).trans hQ) (by
        intro J hJ
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        obtain ⟨active, comp, e, he, hy, hd, hmem⟩ := hS J hm
        have hcop : IsRelPrime e f := he.isRelPrime_iff_not_dvd.mpr (by
          rintro ⟨b, hb⟩
          apply ho
          change toJet (Polynomial.C f) ∈ J
          rw [hb, map_mul, map_mul]
          exact J.mul_mem_right _ hmem)
        refine ⟨active, comp, e, he, hy, residual_power_aux (b:=r) hcop ?_, hmem⟩
        simpa only [← hfac] using hd)
    refine ⟨fun J hJ => ?_, ?_⟩
    · by_cases hon : on J
      · exact hg.1 J (Finset.mem_filter.mpr ⟨hJ, hon⟩)
      · exact ht.1 J (Finset.mem_filter.mpr ⟨hJ, hon⟩)

    · rw [← Finset.sum_filter_add_sum_filter_not _ on, hax]
      apply Nat.add_le_add _ ht.2
      have he := hg.2
      rw [one_mul] at he
      refine le_trans ?_ (Nat.mul_le_mul_left r he)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun J hJ => Nat.mul_le_mul_right _ (hmax J (Finset.mem_filter.mp hJ).1)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
termination_by H.natDegree
decreasing_by
  have hpos' := Nat.mul_pos hr0 hpos
  omega
theorem axisBound (ax : Fin 2) (s t : Shape) (reserve : ℕ) (P Q : Jet)
    (hsB : s.B < p) (hsU : s.U < p) (hsJ : s.J ≤ s.B) (htJ : t.J ≤ t.B)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPs : RowCaps P s) (hQt : RowCaps Q t)
    (hP_ax : (axisRowMap ax P).degreeOf 0 ≤ s.U / 2)
    (hQ_ax : (axisRowMap ax Q).degreeOf 0 ≤ t.U / 2)
    (hno : NoMovingCommon P Q) (A : FixedPart P s) (B : FixedPart Q t)
    (S : Finset (Ideal Ambient)) (hdual : ∀ I ∈ S, dual I)
    (hpass : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧
      ¬ fixedOn A.equation I ∧ ¬ fixedOn B.equation I ∧
      orderOn I P (reserve + 1) ∧ orderOn I Q (reserve + 1))

    (a b D : ℕ) (ok : Weighted82.validRate (reserve+1) 1 a b D) :
    2 * ((∑ I ∈ S, axisLength ax I : ℕ) : ℚ) ≤ Weighted82.bound s t 1 ((a:ℚ)/D) ((b:ℚ)/D) := by
  let m := reserve + 1
  have hm_pos : 0 < m := Nat.succ_pos reserve
  obtain ⟨G⟩ := P0_10R_2.sharedGcd A B hP hQ hPs hQt hno
  obtain ⟨_, hB_t, _⟩ := K1_14_2_2_4_1.factor_caps hQ G.ordinary_ne hQt G.right_factor
  -- Residual axis degrees for `G.left` and `G.right`
  set x_ax : ℕ := KoalaRect.axisDegree G.ordinary ax
  set z : ℕ := G.ordinary.natDegree
  have hFixA_ne : K1_14_2_2.fixedIncl A.equation ≠ 0 :=
    left_ne_zero_of_mul (G.left_factor ▸ hP)
  have hFixB_ne : K1_14_2_2.fixedIncl B.equation ≠ 0 :=
    left_ne_zero_of_mul (G.right_factor ▸ hQ)
  have hCG_ne : Polynomial.C G.ordinary ≠ 0 := Polynomial.C_ne_zero.mpr G.ordinary_ne
  have hP_sum : x_ax + (axisRowMap ax G.left).degreeOf 0 ≤ s.U / 2 := by
    have hmul : (axisRowMap ax P).degreeOf 0 =
        (axisRowMap ax (K1_14_2_2.fixedIncl A.equation)).degreeOf 0 +
        (x_ax + (axisRowMap ax G.left).degreeOf 0) := by
      conv_lhs => rw [G.left_factor]
      rw [map_mul, map_mul,
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hFixA_ne)
          (mul_ne_zero (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.left_ne)),
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.left_ne),
        axisRowMap_C_deg0_eq]
    omega
  have hQ_sum : x_ax + (axisRowMap ax G.right).degreeOf 0 ≤ t.U / 2 := by
    have hmul : (axisRowMap ax Q).degreeOf 0 =
        (axisRowMap ax (K1_14_2_2.fixedIncl B.equation)).degreeOf 0 +
        (x_ax + (axisRowMap ax G.right).degreeOf 0) := by
      conv_lhs => rw [G.right_factor]
      rw [map_mul, map_mul,
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hFixB_ne)
          (mul_ne_zero (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.right_ne)),
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.right_ne),
        axisRowMap_C_deg0_eq]
    omega
  have hx_le_s : 2 * x_ax ≤ s.U := by omega
  have hx_le_t : 2 * x_ax ≤ t.U := by omega
  have hx'_le : 2 * x_ax ≤ pairMinSeed s t := le_min hx_le_s hx_le_t
  have hz_le : z ≤ pairMinOrdinate s t := le_min G.ordinate_le hB_t
  have hz_lt_p : z < p := G.ordinate_le.trans_lt hsB
  have hcancel : K1_14_2_2_4.c3 :=
    K1_14_2_2_4_3.of_children K1_14_2_2_4_3_1.proof K1_14_2_2_4_3_2.proof

  let d := Weighted82.mult G.ordinary m
  let u := fun I => (m - d I)^2
  have hm' (I) : d I ≤ m := Nat.findGreatest_le _
  have hh : (∑ I ∈ S, d I * axisLength ax I) ≤ x_ax := by
    rw [← Finset.sum_filter_of_ne (p := fun I => 0 < d I) (by
      intro I hi h
      exact Nat.pos_of_ne_zero fun he => h (by rw [he,zero_mul]))]
    apply (weighted_high ax G.ordinary P Q _ d G.ordinary_ne hz_lt_p (fun I hi => (Finset.mem_filter.mp hi).2)
      ⟨K1_14_2_2.fixedIncl A.equation * G.left, G.left_factor.trans (by ring)⟩
      ⟨K1_14_2_2.fixedIncl B.equation * G.right, G.right_factor.trans (by ring)⟩
      (fun I hI => by
        obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
        exact ⟨(hpass I hm).1, (hpass I hm).2.1, Nat.findGreatest_of_ne_zero (P:=fun j => HighOn G.ordinary j I) (n:=m) rfl hf.ne'⟩)).2

  have hl : 2 * (∑ I ∈ S, u I * axisLength ax I) ≤
      pairCap (residualShape s (2*x_ax) z) (residualShape t (2*x_ax) z) 1 := by
    rw [← Finset.sum_filter_of_ne (p := fun I => 0 < u I) (by
      intro I hi h
      exact Nat.pos_of_ne_zero fun he => h (by rw [he,zero_mul]))]
    have hLeft_J : (axisRowMap ax G.left).degreeOf 1 ≤ (residualShape s (2 * x_ax) z).J := by
      have hc := axisRowMap_deg1_of_rowCaps ax G.left_caps
      simpa [residualShape] using hc
    have hRight_J : (axisRowMap ax G.right).degreeOf 1 ≤ (residualShape t (2 * x_ax) z).J := by
      have hc := axisRowMap_deg1_of_rowCaps ax G.right_caps
      simpa [residualShape] using hc
    have hLow := varying ax G.left G.right
      G.left_ne G.right_ne G.relativelyPrime
      (by omega : (axisRowMap ax G.left).degreeOf 0 ≤ s.U / 2 - x_ax) hLeft_J
      (by omega : (axisRowMap ax G.right).degreeOf 0 ≤ t.U / 2 - x_ax) hRight_J

      (S.filter fun I => 0 < u I) u (fun I hi => (Finset.mem_filter.mp hi).2) (by
        intro I hI
        obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hI
        let r := d I + 1
        have hr : 0 < r := Nat.succ_pos _
        have hrm : r ≤ m := by
          by_contra! h
          exact hu.ne' (by simp [u,Nat.sub_eq_zero_of_le (by unfold r at h; omega : m ≤ d I)])
        have hf : ¬ HighOn G.ordinary r I := by
          intro h
          have h' : r ≤ d I := Nat.le_findGreatest hrm h
          unfold r at h'
          omega
        let n := m + 1 - r
        have hn : 0 < n := by unfold n; omega
        obtain ⟨ha, _, hA, hB, hPI, hQI⟩ := hpass I hm
        rw [G.left_factor] at hPI
        rw [G.right_factor] at hQI
        have hlP := hcancel G.ordinary G.left I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
          (cancel_fixed ha.prime _ _ m hA hPI)
        have hlQ := hcancel G.ordinary G.right I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
          (cancel_fixed ha.prime _ _ m hB hQI)
        have hlen := K1_14_2_2_4_4.proof G.left G.right I ha n hn hlP hlQ
        refine ⟨ha, fun _ => ?_⟩
        simpa [hdual I hm,u,n,r] using hlen)
    have h2s : 2 * (s.U / 2 - x_ax) ≤ s.U - 2 * x_ax := by omega
    have h2t : 2 * (t.U / 2 - x_ax) ≤ t.U - 2 * x_ax := by omega
    have hmul := Nat.mul_le_mul_left 2 hLow
    have hcap_eq : pairCap (residualShape s (2 * x_ax) z) (residualShape t (2 * x_ax) z) 1 =
        (residualShape s (2 * x_ax) z).U * (residualShape t (2 * x_ax) z).J +
        (residualShape t (2 * x_ax) z).U * (residualShape s (2 * x_ax) z).J := by
      simp [pairCap]
    rw [hcap_eq]
    change _ ≤ (s.U - 2 * x_ax) * (residualShape t (2 * x_ax) z).J +
      (t.U - 2 * x_ax) * (residualShape s (2 * x_ax) z).J

    exact hmul.trans (by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h2s) (Nat.mul_le_mul_right _ h2t))
  have hf : D * (∑ I ∈ S, axisLength ax I) ≤ a*x_ax + b*(∑ I ∈ S, u I * axisLength ax I) := by
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left a hh) le_rfl)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro I _
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (ok.2 ⟨d I,Nat.lt_succ_of_le (hm' I)⟩)
  apply le_trans _ (Weighted82.corners s t 1 hx'_le hz_le hsJ htJ _ _ (by positivity) (by positivity))
  unfold Weighted82.sectionBound
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ (by exact_mod_cast ok.1 : (0:ℚ) < D)).mpr
  have he : 2 * (∑ I ∈ S, axisLength ax I) * D ≤
      a * highCap (2*x_ax) z 1 + b * pairCap (residualShape s (2*x_ax) z) (residualShape t (2*x_ax) z) 1 := by
    change _ ≤ a * (2*x_ax) + b * _
    nlinarith only [Nat.mul_le_mul_left 2 hf,Nat.mul_le_mul_left b hl]
  exact_mod_cast he
end
end Axis82
