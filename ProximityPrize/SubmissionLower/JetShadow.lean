import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAux
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k
import ProximityPrize.SubmissionLower.Assemble
import ProximityPrize.SubmissionLower.Chain

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
namespace Koala6977.JetShadow
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row shape)
open K1_13_2_2 (gradeWeight)
open K1_13_6 (GenericField GeoJets toGeneric intersectionIdeal cycleLength)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective
  shape4_toGen height_comap_genToGeo_eq clearDenom_irred_genToRow4)
open Koala6978.Jet4.Subcase2bRoute (exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two)
open Koala6978.Jet4.Subcase2bRow4 (cycleLength_comap_map_lt_p genToGeo_toGen)
open Koala6978.Jet4.Subcase2bAncAux (cutCycle_length_le_of_irred_toGen)
open Koala6978.Jet4.Subcase2bSound (symPowSubmodule)
open Koala6978.Jet4.Subcase2bSound24k (jetSubmodule24000 jetSubmodule24000_finite)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000 jetExponents24000 jetExponents24000_downward)
open Koala6977.HigherDetect (PrimeCases Sym curved_of_cases_on)
open scoped Classical BigOperators

/- The factor extraction and local intersection estimate specialize the arguments
in Jet4_Subcase2bAncAux to a single polynomial in the degree window. -/
private theorem lowRow {ZP : Ideal GeoJets} (hZp : ZP.IsPrime)
    {P₀ : GenJets} (hP₀_ne : P₀ ≠ 0) (hP₀Z : genToGeo P₀ ∈ ZP)
    (hP₀_b : (shape4 P₀).b ≤ 32160) :
    ∃ F : Row 4, Irreducible F ∧ Irreducible (toGen F) ∧ toGeneric F ∈ ZP ∧
      (shape F).b ≤ 32160 ∧ toGen F ∣ P₀ := by
  classical
  obtain ⟨u₀, hu₀⟩ := UniqueFactorizationMonoid.factors_prod hP₀_ne
  have hex_fac : ∃ F_gen ∈ UniqueFactorizationMonoid.factors P₀, genToGeo F_gen ∈ ZP := by
    by_contra hno; push Not at hno
    have hprod_not : genToGeo (UniqueFactorizationMonoid.factors P₀).prod ∉ ZP := by
      have haux : ∀ ms : Multiset GenJets, (∀ q ∈ ms, genToGeo q ∉ ZP) → genToGeo ms.prod ∉ ZP := by
        intro ms; induction ms using Multiset.induction_on with
        | empty => intro _; simpa using hZp.one_notMem
        | cons a s ih =>
          intro h hmem; rw [Multiset.prod_cons, map_mul] at hmem
          rcases hZp.mem_or_mem hmem with ha | hs
          · exact h a (Multiset.mem_cons_self a s) ha
          · exact ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)) hs
      exact haux _ hno
    rw [← hu₀, map_mul] at hP₀Z
    rcases hZp.mem_or_mem hP₀Z with h1 | h2
    · exact hprod_not h1
    · exact hZp.ne_top (ZP.eq_top_of_isUnit_mem h2 (u₀.isUnit.map genToGeo))
  obtain ⟨F_gen, hF_mem, hF_inZ⟩ := hex_fac
  have hF_irr : Irreducible F_gen := UniqueFactorizationMonoid.irreducible_of_factor F_gen hF_mem
  obtain ⟨F, uF, hF_row_irr, huF0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hF_irr
  have hF_gen_irr : Irreducible (toGen F) := by
    have hu : IsUnit (MvPolynomial.C uF : GenJets) := (isUnit_iff_ne_zero.mpr huF0).map MvPolynomial.C
    rw [hF_eq, mul_comm]; exact (associated_mul_unit_right F_gen _ hu).irreducible hF_irr
  have hF_inZ' : toGeneric F ∈ ZP := by
    rw [← genToGeo_toGen, hF_eq, map_mul]; exact ZP.mul_mem_left _ hF_inZ
  have hF_b : (shape F).b ≤ 32160 := by
    have hdvd : F_gen ∣ P₀ := (Multiset.dvd_prod hF_mem).trans ⟨u₀, hu₀.symm⟩
    obtain ⟨D, hD⟩ := hdvd
    have hD0 : D ≠ 0 := fun h0 => hP₀_ne (by rw [hD, h0, mul_zero])
    have hmul := shape4_mul_eq hF_irr.ne_zero hD0
    rw [← hD] at hmul; rw [hF_sh]; omega
  refine ⟨F,hF_row_irr,hF_gen_irr,hF_inZ',hF_b,?_⟩
  have hu : IsUnit (MvPolynomial.C uF : GenJets) := (isUnit_iff_ne_zero.mpr huF0).map MvPolynomial.C
  rw [hF_eq, mul_comm]
  exact (associated_mul_unit_right F_gen _ hu).symm.dvd.trans ((Multiset.dvd_prod hF_mem).trans ⟨u₀,hu₀.symm⟩)

private theorem dichotomy {ZP : Ideal GeoJets} (hZp : ZP.IsPrime) (hZht2 : ZP.height = 2)
    [hP : (ZP.comap genToGeo).IsPrime] : PrimeCases (ZP.comap genToGeo) := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  have _ : ZP.IsPrime := hZp
  by_cases hs : cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZp < (K1.p : ℕ∞)
  · left
    obtain ⟨i,f,j,g,hf,hdf,hg,hdg,_⟩ :=
      exists_sep_pair_of_height_two (q := K1.p) hZp hZht2 hs
    exact ⟨formallySmooth_residueField_of_height_two (q := K1.p) hZp hZht2 hs,
      Koala6977.Shadow.minor_of_sep_pair _ i f j g hf hdf hg hdg⟩
  right
  by_cases he : ∀ y : GenJets, y ∈ ZP.comap genToGeo → y.totalDegree ≤ 32160 → y = 0
  · exact Or.inr he
  push Not at he
  obtain ⟨P₀,hP₀Z,hP₀_b,hP₀_ne⟩ := he
  obtain ⟨F,hF_row_irr,hF_gen_irr,hF_inZ',hF_b,_⟩ :=
    lowRow hZp hP₀_ne hP₀Z hP₀_b
  -- Two distinct factors would bound the local length below the characteristic.
  have common : ∀ y : GenJets, y ∈ ZP.comap genToGeo → y.totalDegree ≤ 32160 → toGen F ∣ y := by
    intro y hy hyb
    by_contra hnd
    have hyne : y ≠ 0 := by intro h; rw [h] at hnd; exact hnd (dvd_zero _)
    obtain ⟨Q_r,_,_,hQr_inZ,hQr_b,hd⟩ := lowRow hZp hyne hy hyb
    have hndvd_Qr : ¬ F ∣ Q_r := fun hdv => hnd ((map_dvd toGen hdv).trans hd)
    have hIJ_le : intersectionIdeal F Q_r ≤ ZP := by
      rw [intersectionIdeal, Ideal.span_le]; intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact hF_inZ'
      · rw [Set.mem_singleton_iff.mp hx']; exact hQr_inZ
    obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ_le
    have hW_props := cutCycle_length_le_of_irred_toGen hF_row_irr hF_gen_irr hndvd_Qr hWm
    have hWeq : W = ZP := by
      have : W.IsPrime := hWm.isPrime
      by_contra hne
      have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hWle hne)
      rw [hW_props.1, hZht2] at hlt; exact lt_irrefl _ hlt
    subst hWeq
    have hprod_lt : (shape F).b * (shape Q_r).b < K1.p :=
      (Nat.mul_le_mul hF_b hQr_b).trans_lt (by decide)
    have hlen_lt : cycleLength (intersectionIdeal F Q_r) W hWm.isPrime < (K1.p : ℕ∞) :=
      lt_of_le_of_lt hW_props.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
    have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt
    exact hs hlen_cm
  have hex_pd : ∃ i : Fin 4, MvPolynomial.pderiv i F ≠ 0 := by
    have hFb_pos : 1 ≤ F.totalDegree := by
      by_contra h0; push Not at h0
      have hb0 : (toGen F).totalDegree = 0 := by
        change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; change F.totalDegree = 0; omega
      have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0
      have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hF_gen_irr.ne_zero (by rw [hconst, h, map_zero])
      exact hF_gen_irr.not_isUnit (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support (MvPolynomial.support_nonempty.mpr hF_row_irr.ne_zero)
      (fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c)
    rw [← MvPolynomial.totalDegree] at hm_eq
    have hex_i : ∃ i : Fin 4, 1 ≤ m i := by
      by_contra hall; push Not at hall
      have h0 : m.sum (fun _ c => c) = 0 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_eq_zero fun i _ => by have := hall i; omega
      omega
    obtain ⟨i, hi1⟩ := hex_i
    have hi_lt : m i < K1.p := by
      have hle : m i ≤ F.totalDegree := by
        rw [hm_eq, Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hBp : 32160 < K1.p := by decide
      change F.totalDegree ≤ 32160 at hF_b
      omega
    refine ⟨i, fun h0 => ?_⟩
    let m' := m - Finsupp.single i 1
    have hm'_add : m' + Finsupp.single i 1 = m := by
      ext j; by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', Finsupp.single_eq_of_ne hji]
    have hc := congrArg (fun U : Row 4 => U.coeff m') h0
    rw [MvPolynomial.coeff_pderiv, hm'_add, MvPolynomial.coeff_zero] at hc
    have hmi : m' i + 1 = m i := by
      have := congrArg (fun u : Fin 4 →₀ ℕ => u i) hm'_add
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
    rw [← Nat.cast_add_one, hmi] at hc
    have hcast_ne : ((m i : ℕ) : Polynomial Geom) ≠ 0 := by
      intro hz
      have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m i)).mp hz
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast_ne hc
  obtain ⟨i, hi_ne⟩ := hex_pd
  refine Or.inl ⟨toGen F, by change genToGeo (toGen F) ∈ ZP; rwa [genToGeo_toGen], common, i, ?_⟩
  intro hi
  have hpd_eq : MvPolynomial.pderiv i (toGen F) = toGen (MvPolynomial.pderiv i F) := by
    unfold toGen; ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
  rw [hpd_eq] at hi
  have hlt_b : (shape (MvPolynomial.pderiv i F)).b < (shape F).b := by
    change (MvPolynomial.pderiv i F).totalDegree < F.totalDegree
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hi_ne
      have hm' : m + Finsupp.single i 1 ∈ F.support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_pderiv] at hm; intro h0; apply hm; rw [h0, zero_mul]
      have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ F.totalDegree :=
        Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c) hm'
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
      change 0 < F.totalDegree; omega)]
    intro m hm
    have hm' : m + Finsupp.single i 1 ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_pderiv] at hm; intro h0; apply hm; rw [h0, zero_mul]
    have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ F.totalDegree :=
      Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ c => c) hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
    omega
  have hd := common _ hi (by
    change (shape4 (toGen (MvPolynomial.pderiv i F))).b ≤ 32160
    rw [shape4_toGen]; exact hlt_b.le.trans hF_b)
  obtain ⟨D,hD⟩ := hd
  have hDne : D ≠ 0 := fun h => hi_ne (toGen_injective (by rw [hD,h,mul_zero,map_zero]))
  have hh := shape4_mul_eq hF_gen_irr.ne_zero hDne
  rw [← hD,shape4_toGen,shape4_toGen] at hh
  omega

theorem regularOnJets {T : Finset (Ideal GeoJets)}
    (hZ : ∀ zJet ∈ T, zJet.IsPrime) (hht : ∀ zJet ∈ T, zJet.height = 2)
    (hP : ∀ zJet ∈ T, (zJet.comap genToGeo).IsPrime)
    (J : Finset (Fin 4 →₀ ℕ)) (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J)
    (hdeg : ∀ x : GenJets, x.support ⊆ J → x.totalDegree ≤ 32160)
    (U : Submodule GenericField GenJets) [Module.Finite GenericField U]
    (hU : ∀ x, x ∈ U ↔ x.support ⊆ J) :
    Koala6977.Shadow.Regular (fun r => Module.finrank GenericField
      ↥(U ⊓ symPowSubmodule T (fun zJet => zJet.comap genToGeo) hP r)) := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  letI : Infinite GenericField := Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)
  let V := fun r => U ⊓ symPowSubmodule T (fun zJet => zJet.comap genToGeo) hP r
  letI vf (r : ℕ) : Module.Finite GenericField (V r) :=
    Submodule.finiteDimensional_of_le (show V r ≤ U from inf_le_left)
  apply curved_of_cases_on (p := K1.p) T (fun zJet => zJet.comap genToGeo) hP J hJ hdeg V
  · intro f r
    dsimp only [V]
    rw [Submodule.mem_inf, hU]
    rfl
  · intro zJet hz; exact (height_comap_genToGeo_eq (hZ zJet hz)).trans (hht zJet hz)
  · intro zJet hz
    letI : (zJet.comap genToGeo).IsPrime := hP zJet hz
    exact dichotomy (hZ zJet hz) (hht zJet hz)
  · decide

theorem regularJets {T : Finset (Ideal GeoJets)}
    (hZ : ∀ zJet ∈ T, zJet.IsPrime) (hht : ∀ zJet ∈ T, zJet.height = 2)
    (hP : ∀ zJet ∈ T, (zJet.comap genToGeo).IsPrime) :
    Koala6977.Shadow.Regular (fun r => Module.finrank GenericField
      ↥(jetSubmodule24000 GenericField ⊓ symPowSubmodule T (fun zJet => zJet.comap genToGeo) hP r)) := by
  classical
  haveI : Module.Finite GenericField (jetSubmodule24000 GenericField) := jetSubmodule24000_finite
  have hm (e : Fin 4 →₀ ℕ) : e ∈ jetColumns24000 ↔ e ∈ jetExponents24000 := by
    simp only [jetColumns24000,Set.Finite.mem_toFinset]
  refine regularOnJets hZ hht hP jetColumns24000 ?_ ?_ (jetSubmodule24000 GenericField) ?_
  · intro x hx y hy
    apply (hm y).mpr
    apply jetExponents24000_downward (x := x-y)
    rw [tsub_add_cancel_of_le hy]
    exact (hm x).mp hx
  · intro x hx
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m h => ?_
    have hw : m.weight gradeWeight = m.sum (fun _ a => a) := by
      rw [Finsupp.weight_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change m i * 1 = m i
      exact mul_one _
    rw [← hw]
    exact ((hm m).mp (hx h)).1
  · intro x
    rw [jetSubmodule24000, MvPolynomial.mem_restrictSupport_iff]
    exact ⟨fun h m he => (hm m).mpr (h he), fun h m he => (hm m).mp (h he)⟩

#print axioms regularJets
end
end Koala6977.JetShadow
