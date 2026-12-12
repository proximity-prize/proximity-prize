import ProximityPrize.SubmissionLower.Jet4_BinaryWide
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace Koala6977.BinaryLayers
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row Shape shape)
open K1_13_6 (GenericField GeoJets toGeneric intersectionIdeal cycleLength)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bRow4 (cycleLength_comap_map_lt_p genToGeo_toGen)
open Koala6978.Jet4.Subcase2bAncAux (cutCycle_length_le_of_irred_toGen)

theorem wide_of_small {ZP : Ideal GeoJets} (hZp : ZP.IsPrime) (hZht2 : ZP.height = 2)
    {P₀ : GenJets} (hP₀_ne : P₀ ≠ 0) (hP₀_b : (shape4 P₀).b ≤ 32160)
    (hP₀Z : genToGeo P₀ ∈ ZP) : Wide (ZP.comap genToGeo) := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : ZP.IsPrime := hZp
  have hB2 : 32160 ^ 2 < K1.p := by decide
  by_cases hm : Minor (ZP.comap genToGeo)
  · obtain ⟨f,g,i,j,hf,hg,hd⟩ := hm
    exact ⟨f,g,i,j,hf,Or.inl hg,hd⟩
  -- Factor `P₀` in UFD `GenJets` and pick an irreducible factor `F_gen` in `ZP`!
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

  have hdiv : ∀ Q ∈ ZP.comap genToGeo, (shape4 Q).b ≤ 32160 → toGen F ∣ Q := by
    intro Q hQZ hQ_b
    change genToGeo Q ∈ ZP at hQZ
    by_contra hF_ndvd_Q
    have hex_Qr : ∃ Q_r : Row 4, ¬ F ∣ Q_r ∧ toGeneric Q_r ∈ ZP ∧ (shape Q_r).b ≤ 32160 := by
      let denOf (u : Fin 4 →₀ ℕ) : Polynomial Geom :=
        (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))).2.1
      have hden0 (u : Fin 4 →₀ ℕ) : denOf u ≠ 0 :=
        mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
          (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))).2.2
      let c : Polynomial Geom := ∏ u ∈ Q.support, denOf u
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
      have hnum (u : Fin 4 →₀ ℕ) (hu : u ∈ Q.support) :
          ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
            algebraMap (Polynomial Geom) GenericField c * Q.coeff u := by
        let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))
        have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (Q.coeff u))
        have hd_spec : algebraMap (Polynomial Geom) GenericField (denOf u) * Q.coeff u =
            algebraMap (Polynomial Geom) GenericField pr.1 := by
          rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem denOf hu
        refine ⟨q * pr.1, ?_⟩
        dsimp only [c]
        rw [map_mul, hq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)), mul_assoc, hd_spec]
      choose a ha using hnum
      let Q_r : Row 4 := ∑ u ∈ Q.support, MvPolynomial.monomial u (if h : u ∈ Q.support then a u h else 0)
      have hQr_eq : toGen Q_r = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Q := by
        apply MvPolynomial.ext; intro u
        rw [MvPolynomial.coeff_C_mul]
        change algebraMap (Polynomial Geom) GenericField (Q_r.coeff u) =
          algebraMap (Polynomial Geom) GenericField c * Q.coeff u
        by_cases hu : u ∈ Q.support
        · have hQu : Q_r.coeff u = a u hu := by
            dsimp only [Q_r]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
            · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dif_pos hu]
            · intro b _ hbu; rw [MvPolynomial.coeff_monomial, ite_eq_right hbu]
            · intro h; exact (h hu).elim
          rw [hQu, ha u hu]
        · have hQu : Q_r.coeff u = 0 := by
            dsimp only [Q_r]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]
          rw [hQu, map_zero, MvPolynomial.notMem_support_iff.mp hu, mul_zero]
      have hc_gen_ne : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
        fun h => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (h.trans (map_zero _).symm))
      refine ⟨Q_r, fun ⟨D, hD⟩ => hF_ndvd_Q ?_, ?_, ?_⟩
      · refine ⟨MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toGen D, ?_⟩
        have h1 : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Q = toGen F * toGen D := by
          rw [← hQr_eq, hD, map_mul]
        calc Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ *
              (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * Q) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_gen_ne, map_one, one_mul]
          _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * (toGen F * toGen D) := by rw [h1]
          _ = toGen F * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c)⁻¹ * toGen D) := by ring
      · rw [← genToGeo_toGen, hQr_eq, map_mul]; exact ZP.mul_mem_left _ hQZ
      · have hsupp_eq : Q_r.support = Q.support := by
          ext u; simp only [MvPolynomial.mem_support_iff]
          have h1 := congrArg (fun U : GenJets => U.coeff u) hQr_eq
          rw [MvPolynomial.coeff_C_mul] at h1
          change algebraMap (Polynomial Geom) GenericField (Q_r.coeff u) =
            algebraMap (Polynomial Geom) GenericField c * Q.coeff u at h1
          constructor
          · intro hq0 h0; apply hq0
            rw [h0, mul_zero] at h1
            exact IsFractionRing.injective (Polynomial Geom) GenericField (h1.trans (map_zero _).symm)
          · intro hq0 h0; apply hq0
            rw [h0, map_zero] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_left hc_gen_ne
        change Q_r.totalDegree ≤ 32160
        rw [MvPolynomial.totalDegree, hsupp_eq]; exact hQ_b
    obtain ⟨Q_r, hndvd_Qr, hQr_inZ, hQr_b⟩ := hex_Qr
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
      (Nat.mul_le_mul hF_b hQr_b).trans_lt (by simpa only [sq] using hB2)
    have hlen_lt : cycleLength (intersectionIdeal F Q_r) W hWm.isPrime < (K1.p : ℕ∞) :=
      lt_of_le_of_lt hW_props.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
    have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt

    exact hm (minor_of_length hWm.isPrime hZht2 hlen_cm)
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
      have hBp : 32160 < K1.p := by
        by_cases hB0 : 32160 = 0
        · rw [hB0]; decide
        · exact lt_of_le_of_lt (Nat.le_mul_self 32160) (by simpa only [sq] using hB2)
      change F.totalDegree ≤ 32160 at hF_b; omega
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

  obtain ⟨i,hi_ne⟩ := hex_pd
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

  have hni : MvPolynomial.pderiv i (toGen F) ∉ ZP.comap genToGeo := by
    have hv : MvPolynomial.pderiv i (toGen F) = toGen (MvPolynomial.pderiv i F) := by
      unfold toGen; ext m
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
    rw [hv]
    intro hmem
    have h0 : toGen (MvPolynomial.pderiv i F) ≠ 0 := fun h => hi_ne (toGen_injective (h.trans (map_zero _).symm))
    obtain ⟨q,hq⟩ := hdiv _ hmem (by rw [shape4_toGen]; exact hlt_b.le.trans hF_b)
    have hmul := shape4_mul_eq hF_gen_irr.ne_zero (right_ne_zero_of_mul (hq ▸ h0 : toGen F * q ≠ 0))
    rw [← hq, shape4_toGen, shape4_toGen] at hmul
    omega
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨toGen F, MvPolynomial.X j, i, j, ?_, Or.inr hdiv, ?_⟩
  · change genToGeo (toGen F) ∈ ZP
    rwa [genToGeo_toGen]
  · simpa [det,MvPolynomial.pderiv_X_of_ne hj.symm,MvPolynomial.pderiv_X_of_ne hj] using hni

end
end Koala6977.BinaryLayers
