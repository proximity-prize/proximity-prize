import ProximityPrize.SubmissionLower.Jet4_Subcase2bSingA

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 50000

/-!
# Bank Cut Extraction, Singular Mark Bounds, & Single-Factor Rung/NonInv Handlers (`Jet4_Subcase2bSing`)

Proves with zero `sorry`:
1. `orderAt_div_pow_ge`: exact domain minimum-degree additivity (`OrderAt (F^k * Q') S r → ¬ OrderAt F S (M + 1) → OrderAt Q' S (r - M * k)`).
2. `not_orderAt_two_of_separant_ne_zero`: regular marks have `¬ OrderAt F S 2`.
3. `exists_bank_cut_M`, `exists_bank_cut_of_not_kept`, `exists_surface_cut_of_not_kept`:
   extracts coprime `Q' : Row 4` (`¬ toGen F ∣ toGen Q'`, `OrderAt Q' (s γ) l1`) from `checkFactorFailBox4M` / `¬ IsKeptFactor`,
   and `Q_Z : Row 4` (`toGeneric Q_Z ∉ ZP`, `OrderAt Q_Z ≥ lZ`) from `¬ IsKeptSurface`!
4. `pure_sing_bound_77`, `half_split_sing_bound_77`, `high_ord_sing_bound_77`:
   unified singular mark handlers via `bkk_4cut_bvp_5D_gen` + `cycleLength_ge_mul_orderAtPrime` + `orderAtPrime_pderiv_ge` + `subcase2c_row1_bound`.
5. `rung_factor_bound_77` & `noninv_factor_bound_77`:
   complete single-factor `Row 4` handlers matching `rungLeafCost` and `nonInvLeafCost` in `Jet4_Subcase2bBudgets`!
-/

namespace Koala6978.Jet4.Subcase2bSing

noncomputable section

open Finset MvPolynomial Ideal
open K1 (I K)
open K1_13 (Geom Row Shape InBox shape extend atJet OrderAt indexDegree)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal separant intersectionIdeal divisorIdeal Invariant cycleLength)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (cylinder sectionIdeal pointIdeal oldEmbedding)
open Koala6978.Jet4 (Messages6978 GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (principalCut_cycleLength_ge hasseDeriv multiOrder VanishesTo coeff_hasseDeriv shiftPoly_hasseDeriv hasseDeriv_leibniz)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 pr714LayerNeed77
  toAlg5 evalAlg5 jetPoint5Alg liftRow4To5 flowRow4To5 allowed3_mono allowed3_hasseDeriv
  allowed3Row5_mono allowed3Row5_liftRow4To5 allowed3Row5_flowRow4To5
  cycleLength_intersection_ge_of_vanishesTo orderAtPrime orderAtPrime_pderiv_ge
  cycleLength_ge_mul_orderAtPrime subcase2c_row1_bound noncyl_comap3_height_le_one
  le_orderAtPrime_of_mem_maxPow)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhMix bjhLiftedCap)
open Koala6978.Jet4.Row4Bank8000 (maxOrder8000 symCount8000 layerNeed8000)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface genToGeo_toGen)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq
  Box4Submodule mem_box4Submodule_iff MemSymbolicPower grassmann_inf_finrank)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen clearDenom_irred_genToRow4
  height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo mem_maxPow_span_irred_iff
  enextPoly enextPoly_mem_iff_membershipTest_mem enextPoly_allowed3 bvpPoly bvpPoly_allowed3)
open Koala6978.Jet4.Subcase2bBoxUb (box4Ub box4TailLoop box4TailLoop_sound checkFactorFailBox4
  finrank_box4Submodule_le_box4Ub box4Finset mem_box4Finset_of_mem_support
  rReq rReq_ge rReq_strictMono rReq_mono rReq_zero rReq_ge_add
  checkFactorFailBox4Weff exists_layer_avoid_rReq)
open Koala6978.Jet4.Subcase2bCase2a (bankPR_77 bank8000_77 bank24000_77 orderAt_mul_row orderAt_of_mul_not_vanish)
open Koala6978.Jet4.Subcase2bBank230 (bank230_77)
open Koala6978.Jet4.Subcase2b5D (HasTwPair trueWeight_of_dvd trueWeight_separant trueWeight_iter_separant
  invariant_iff_of_mul_not_mem membershipTest_mem_iff_of_mul_not_mem continued_marks_bound_no_g_tw_77
  integrate_no_g_tw_77
  bkk_4cut_gen_5D_bvp bkk_4cut_gen_5D_bvp_swap bkk_4cut_gen_5D_enext bkk_4cut_bvp_5D_gen
  evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d div_le_cdivNat_q
  GlobalDim2Cont simpleCut_invariant_5d surface_degree_bound_5d)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast bjhMixFast_eq cdivNat bvpTerm enxTerm
  mainSharedCostBvp mainSharedCostEnx pureSingCost singNiKTerm singNiKCost singNiKCost_eq_sum
  box4CardParity box4CardExact)
open scoped BigOperators

/-! ### Section 4: `y_3`-Cylinder Bound & Pure Singular Bound -/

theorem separant_ne_zero_of_t_pos {f : Row 4} (ht1 : 1 ≤ (shape f).t) (htp : (shape f).t < K1.p) :
    separant f ≠ 0 := by
  set d := (shape f).t
  have hf0 : f ≠ 0 := fun h0 => by dsimp only [d] at ht1; rw [h0] at ht1; simp [shape] at ht1
  have hsup : f.degreeOf 3 = d := rfl
  rw [MvPolynomial.degreeOf_eq_sup] at hsup
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf0) (fun s => s 3)
  have hu3 : u 3 = d := hmax.symm.trans hsup
  let u' : Fin 4 →₀ ℕ := u - Finsupp.single (3 : Fin 4) 1
  have hu_add : u' + Finsupp.single (3 : Fin 4) 1 = u := by
    ext i; fin_cases i <;> simp [u', Finsupp.tsub_apply] <;> omega
  intro hsep0
  have hc0 : (MvPolynomial.pderiv (3 : Fin 4) f).coeff u' = 0 := by
    change (separant f).coeff u' = 0; rw [hsep0, MvPolynomial.coeff_zero]; rfl
  rw [MvPolynomial.coeff_pderiv, hu_add] at hc0
  have hu'3 : u' 3 + 1 = d := by simp [u']; omega
  have hcast_d : ((u' 3 : Polynomial Geom) + 1) = ((d : ℕ) : Polynomial Geom) := by
    rw [← hu'3]; push_cast; rfl
  rw [hcast_d] at hc0
  have hd_ne : ((d : ℕ) : Polynomial Geom) ≠ 0 := by
    have hdK : (d : K) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt (by omega) htp ((CharP.cast_eq_zero_iff K K1.p d).mp h0)
    have h1 : (d : Geom) ≠ 0 := fun h0 => hdK (K1_13.embed.injective (by rw [map_natCast, map_zero]; exact h0))
    intro h0; apply h1
    have hc := congrArg (fun p : Polynomial Geom => p.coeff 0) h0
    simpa [Polynomial.C_eq_natCast] using hc
  exact MvPolynomial.mem_support_iff.mp hu ((mul_eq_zero.mp hc0).resolve_right hd_ne)

/-- If `W` is a prime of `GeoJets` containing all `X 3`-coefficients of an irreducible `f : Row 4`
    with `1 ≤ (shape f).t`, then `(W.comap incl3).height ≥ 2`! -/
theorem height_comap3_ge_two_of_coeff3 {W : Ideal GeoJets} (hWp : W.IsPrime)
    {f : Row 4} (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t)
    (hcoeffW : ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ W) :
    (2 : ℕ∞) ≤ (W.comap (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom).height := by
  classical
  let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
  let Q3 := W.comap incl3
  haveI : Q3.IsPrime := hWp.comap incl3
  by_contra hlt2
  have hQ3_ne : Q3 ≠ ⊥ := by
    intro hbot
    have hct0 : coeff3 f (shape f).t ≠ 0 := by
      intro h0
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr (show mvFinSuccLast (Polynomial Geom) 3 f ≠ 0 by
        intro hz; exact hf.ne_zero ((mvFinSuccLast (Polynomial Geom) 3).injective (by simpa using hz)))
      rw [Polynomial.leadingCoeff, natDegree_mvFinSuccLast] at hlc; exact hlc h0
    have hmem : MvPolynomial.map K1_13_6.genericCoeffs (coeff3 f (shape f).t) ∈ Q3 := by
      change incl3 _ ∈ W
      have h1 := hcoeffW (shape f).t; convert h1 using 1
      unfold toGeneric liftLower; simp [incl3, MvPolynomial.map_rename]
    have hzero : MvPolynomial.map K1_13_6.genericCoeffs (coeff3 f (shape f).t) = 0 := Ideal.mem_bot.mp (hbot ▸ hmem)
    have hinj_gc : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    exact hct0 (MvPolynomial.map_injective K1_13_6.genericCoeffs hinj_gc (by rw [hzero, map_zero]))
  obtain ⟨g', hgQ, hg0⟩ : ∃ g' ∈ Q3, g' ≠ 0 := by
    by_contra hno; push_neg at hno; exact hQ3_ne (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (hno x hx))
  obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hmp : (UniqueFactorizationMonoid.factors g').prod ∈ Q3 := by
    have heq : (UniqueFactorizationMonoid.factors g').prod = (↑(c⁻¹) : MvPolynomial (Fin 3) GeoField) * g' := by
      have hhc : (UniqueFactorizationMonoid.factors g').prod * (↑c : MvPolynomial (Fin 3) GeoField) = g' := hc
      have hinv : (↑(c⁻¹) : MvPolynomial (Fin 3) GeoField) * (↑c : MvPolynomial (Fin 3) GeoField) = 1 :=
        Units.inv_mul c
      conv_rhs => rw [← hhc]
      rw [mul_comm _ (↑c : MvPolynomial (Fin 3) GeoField), ← mul_assoc, hinv, one_mul]
    rw [heq]; exact Ideal.mul_mem_left Q3 _ hgQ
  have hlist : ∀ s : Multiset (MvPolynomial (Fin 3) GeoField), s.prod ∈ Q3 → ∃ p ∈ s, p ∈ Q3 := by
    intro s; induction s using Multiset.induction_on with
    | empty => intro h1; exact absurd (Ideal.eq_top_of_isUnit_mem Q3 h1 isUnit_one) ‹Q3.IsPrime›.ne_top
    | cons a t ih =>
      intro hp; rw [Multiset.prod_cons] at hp
      rcases ‹Q3.IsPrime›.mem_or_mem hp with ha | ht
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨p, hp', hpm⟩ := ih ht; exact ⟨p, Multiset.mem_cons_of_mem hp', hpm⟩
  obtain ⟨p3, hpm, hp3Q⟩ := hlist _ hmp
  have hp3_irr := UniqueFactorizationMonoid.irreducible_of_factor p3 hpm
  haveI : (Ideal.span {p3}).IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp3_irr)
  have hQ3_eq : Q3 = Ideal.span {p3} := by
    by_contra hne
    have hlt : Ideal.span {p3} < Q3 := lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem Q3).mpr hp3Q) (Ne.symm hne)
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {p3} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp3_irr.ne_zero)
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {p3}).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hbot_lt))
    have hge2 : (2 : ℕ∞) ≤ Q3.height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt h1 (Ideal.height_strict_mono_of_isPrime hlt))
    exact hlt2 hge2
  have hdvd_f : incl3 p3 ∣ toGeneric f := by
    have hf_dec : f = ∑ m ∈ Finset.range ((shape f).t + 1), liftLower (coeff3 f m) * MvPolynomial.X (3 : Fin 4) ^ m :=
      row4_eq_sum_coeff3 f
    rw [hf_dec]; unfold toGeneric; rw [map_sum]; refine Finset.dvd_sum fun m _ => ?_
    rw [map_mul]; refine dvd_mul_of_dvd_left ?_ _
    have hmem : MvPolynomial.map K1_13_6.genericCoeffs (coeff3 f m) ∈ Ideal.span {p3} := by
      rw [← hQ3_eq]; change incl3 _ ∈ W; have h1 := hcoeffW m; convert h1 using 1
      unfold toGeneric liftLower; simp [incl3, MvPolynomial.map_rename]
    have hd := map_dvd incl3 (Ideal.mem_span_singleton.mp hmem)
    convert hd using 1; unfold liftLower; simp [incl3, MvPolynomial.map_rename]
  let baseCh3 : MvPolynomial (Fin 3) GenericField →+* MvPolynomial (Fin 3) GeoField :=
    MvPolynomial.map (algebraMap GenericField GeoField)
  letI : Algebra (MvPolynomial (Fin 3) GenericField) (MvPolynomial (Fin 3) GeoField) := baseCh3.toAlgebra
  have hint3_all : ∀ q : MvPolynomial (Fin 3) GeoField, IsIntegral (MvPolynomial (Fin 3) GenericField) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨g', hgm, hge⟩ := ((AlgebraicClosure.isAlgebraic GenericField).isAlgebraic a).isIntegral
      refine ⟨g'.map (MvPolynomial.C : GenericField →+* MvPolynomial (Fin 3) GenericField), hgm.map _, ?_⟩
      have : Polynomial.aeval (MvPolynomial.C a : MvPolynomial (Fin 3) GeoField)
          (g'.map (MvPolynomial.C : GenericField →+* MvPolynomial (Fin 3) GenericField)) =
          MvPolynomial.C (Polynomial.aeval a g') := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        change Polynomial.eval₂ (baseCh3.comp MvPolynomial.C) (MvPolynomial.C a) g' = _
        rw [show baseCh3.comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap GenericField GeoField) by ext x; simp [baseCh3]]
        exact (Polynomial.hom_eval₂ g' (algebraMap GenericField GeoField) MvPolynomial.C a).symm
      rw [← Polynomial.aeval_def, this, Polynomial.aeval_def, hge, map_zero]
    | add a b iha ihb => exact iha.add ihb
    | mul_X a i iha =>
      refine iha.mul ⟨Polynomial.X - Polynomial.C (MvPolynomial.X i), Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; change MvPolynomial.X i - baseCh3 (MvPolynomial.X i) = 0; unfold baseCh3; rw [MvPolynomial.map_X, sub_self]
  obtain ⟨P3, hP3m, hP3ev⟩ := hint3_all p3
  have hstrip3 : ∃ Q3' : Polynomial (MvPolynomial (Fin 3) GenericField),
      Q3'.coeff 0 ≠ 0 ∧ Polynomial.aeval p3 Q3' = 0 := by
    have hrec : ∀ n (P' : Polynomial (MvPolynomial (Fin 3) GenericField)),
        P' ≠ 0 → P'.natDegree ≤ n → Polynomial.aeval p3 P' = 0 →
        ∃ Q3' : Polynomial (MvPolynomial (Fin 3) GenericField), Q3'.coeff 0 ≠ 0 ∧ Polynomial.aeval p3 Q3' = 0 := by
      intro n; induction n with
      | zero =>
        intro P' hP'0 hdeg hP'ev
        exact ⟨P', fun hc0 => hP'0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hc0, map_zero]), hP'ev⟩
      | succ s ihs =>
        intro P' hP'0 hdeg hP'ev
        by_cases hc0 : P'.coeff 0 = 0
        · obtain ⟨R', hR'⟩ := Polynomial.X_dvd_iff.mpr hc0
          have hR'0 : R' ≠ 0 := fun h0 => hP'0 (by rw [hR', h0, mul_zero])
          have hR'ev : Polynomial.aeval p3 R' = 0 := by
            rw [hR', map_mul, Polynomial.aeval_X] at hP'ev
            exact (mul_eq_zero.mp hP'ev).resolve_left hp3_irr.ne_zero
          exact ihs R' hR'0 (by have := Polynomial.natDegree_X_mul hR'0; rw [← hR'] at this; omega) hR'ev
        · exact ⟨P', hc0, hP'ev⟩
    exact hrec P3.natDegree P3 hP3m.ne_zero le_rfl hP3ev
  obtain ⟨Q3', hQ3'0, hQ3'ev⟩ := hstrip3
  have hp3_dvd_g3 : p3 ∣ baseCh3 (Q3'.coeff 0) := by
    obtain ⟨R', hR'⟩ := Polynomial.X_dvd_iff.mpr (show (Q3' - Polynomial.C (Q3'.coeff 0)).coeff 0 = 0 by simp)
    have h0 := congrArg (Polynomial.aeval p3) (eq_add_of_sub_eq hR')
    rw [hQ3'ev, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h0
    exact ⟨-Polynomial.aeval p3 R', by
      have h0' : (0 : MvPolynomial (Fin 3) GeoField) = p3 * Polynomial.aeval p3 R' + baseCh3 (Q3'.coeff 0) := h0
      linear_combination -h0'⟩
  have hincl3_irr : Irreducible (incl3 p3) := by
    have h1 : (mvFinSuccLast GeoField 3) (incl3 p3) = Polynomial.C p3 := by
      have hc := mvFinSuccLast_symm_C (R := GeoField) (n := 3) p3
      have h2 := congrArg (mvFinSuccLast GeoField 3) hc
      simpa [incl3] using h2.symm
    rw [← MulEquiv.irreducible_iff (mvFinSuccLast GeoField 3).toMulEquiv]
    change Irreducible ((mvFinSuccLast GeoField 3) (incl3 p3))
    rw [h1]
    refine ⟨fun hu => hp3_irr.not_isUnit (Polynomial.isUnit_C.mp hu), fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := fun h0 => hp3_irr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hab, h0, zero_mul]))
    have hb0 : b ≠ 0 := fun h0 => hp3_irr.ne_zero (Polynomial.C_eq_zero.mp (by rw [hab, h0, mul_zero]))
    have hd := Polynomial.natDegree_mul ha0 hb0
    rw [← hab, Polynomial.natDegree_C] at hd
    have ha_eq := Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0)
    have hb_eq := Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)
    rw [ha_eq, hb_eq, ← map_mul] at hab
    rcases hp3_irr.isUnit_or_isUnit (Polynomial.C_injective hab) with hua | hub
    · exact Or.inl (by rw [ha_eq]; exact Polynomial.isUnit_C.mpr hua)
    · exact Or.inr (by rw [hb_eq]; exact Polynomial.isUnit_C.mpr hub)
  haveI : (Ideal.span {incl3 p3}).IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hincl3_irr)
  have hcomap_ht1 : ((Ideal.span {incl3 p3}).comap genToGeo).height = 1 := by
    rw [height_comap_genToGeo_eq (ZP := Ideal.span {incl3 p3}) inferInstance]
    have hle1 : (Ideal.span {incl3 p3}).height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ (Ideal.span {incl3 p3}) (by
        exact ⟨⟨inferInstance, le_rfl⟩, fun Q hQ hle => hQ.2⟩)
    have hbot_lt : (⊥ : Ideal GeoJets) < Ideal.span {incl3 p3} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hincl3_irr.ne_zero)
    have hge1 : (1 : ℕ∞) ≤ (Ideal.span {incl3 p3}).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hbot_lt))
    exact le_antisymm hle1 hge1
  have hgen_irr : Irreducible (toGen f) := toGen_irreducible_of_irred hf ht1
  haveI : (Ideal.span {toGen f}).IsPrime := Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hgen_irr)
  have heq_sp : Ideal.span {toGen f} = (Ideal.span {incl3 p3}).comap genToGeo := by
    by_contra hne
    have hlt : Ideal.span {toGen f} < (Ideal.span {incl3 p3}).comap genToGeo :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr (by
        change genToGeo (toGen f) ∈ Ideal.span {incl3 p3}
        rw [genToGeo_toGen]; exact Ideal.mem_span_singleton.mpr hdvd_f)) hne
    have hbot_lt : (⊥ : Ideal GenJets) < Ideal.span {toGen f} :=
      bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hgen_irr.ne_zero)
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {toGen f}).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime hbot_lt))
    haveI : ((Ideal.span {incl3 p3}).comap genToGeo).IsPrime := Ideal.IsPrime.comap _
    have hge2 : (2 : ℕ∞) ≤ ((Ideal.span {incl3 p3}).comap genToGeo).height :=
      Order.add_one_le_of_lt (lt_of_le_of_lt h1 (Ideal.height_strict_mono_of_isPrime hlt))
    rw [hcomap_ht1] at hge2; exact absurd hge2 (by decide)
  have hmem_g3 : MvPolynomial.rename Fin.castSucc (Q3'.coeff 0) ∈ Ideal.span {toGen f} := by
    rw [heq_sp]; change genToGeo (MvPolynomial.rename Fin.castSucc (Q3'.coeff 0)) ∈ Ideal.span {incl3 p3}
    rw [show genToGeo (MvPolynomial.rename Fin.castSucc (Q3'.coeff 0)) = incl3 (baseCh3 (Q3'.coeff 0)) by
      unfold genToGeo baseCh3; simp [incl3, MvPolynomial.map_rename]]
    exact Ideal.mem_span_singleton.mpr (map_dvd incl3 hp3_dvd_g3)
  obtain ⟨R, hR⟩ := Ideal.mem_span_singleton.mp hmem_g3
  have hg3_ne : MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (Q3'.coeff 0) ≠ 0 :=
    (MvPolynomial.rename_injective _ (Fin.castSucc_injective 3)).ne hQ3'0
  have hR0 : R ≠ 0 := fun h0 => hg3_ne (by rw [hR, h0, mul_zero])
  have hdeg0 : (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (Q3'.coeff 0)).degreeOf 3 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun u hu => ?_
    have him : u ∈ Finset.image (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) (Q3'.coeff 0).support := by
      rwa [← MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
    rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
  have hdm := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hgen_irr.ne_zero hR0
  rw [← hR, hdeg0] at hdm
  have hft : (toGen f).degreeOf 3 = (shape f).t :=
    MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
  omega

/-- If `W` is a height-2 prime containing irreducible `f` (`1 ≤ (shape f).t`) AND some `g : Row 4`
    with `toGeneric g ∈ W ∧ toGeneric (separant g) ∉ W`, then `W` is NOT a `y_3`-cylinder over `f`! -/
theorem not_cyl_of_separant_not_mem {W : Ideal GeoJets} (hWp : W.IsPrime) (hWht : W.height = 2)
    {f g : Row 4} (hf : Irreducible f) (ht1 : 1 ≤ (shape f).t)
    (hgW : toGeneric g ∈ W) (hsep_not : toGeneric (separant g) ∉ W) :
    ∃ m, toGeneric (liftLower (coeff3 f m)) ∉ W := by
  by_contra hall; push_neg at hall
  have hge2 := height_comap3_ge_two_of_coeff3 hWp hf ht1 hall
  have hle1 := noncyl_comap3_height_le_one hWp hWht hgW hsep_not
  exact absurd (hge2.trans hle1) (by decide)

private theorem atJet_lowerFlow_eq_zero {q : Row 3} {S : Polynomial Geom}
    (hq : atJet (liftLower q) S = 0) : atJet (lowerFlow q) S = 0 := by
  let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 S)
  have haux0 : atJet f_aux S = 0 := by simp [f_aux, atJet, K1_13.jet]
  have haux_reg : K1_13_7.RegularAt f_aux S := by
    unfold K1_13_7.RegularAt
    have hpd : MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 := by simp [f_aux, MvPolynomial.pderiv_X]
    rw [hpd]; simp [atJet]
  exact eval_lowerFlow (f := f_aux) haux0 haux_reg ((eval_liftLower q S).symm.trans hq)

private theorem bvpPoly_allowed3_mono {p : Shape} {g : Row 4} {c : BJHCap}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    {M k : ℕ} (hk : M ≤ k + 5)
    (h1 : (bjhLiftedCap p k).1 ≤ c.1) (h2 : (bjhLiftedCap p k).2.1 ≤ c.2.1) (h3 : (bjhLiftedCap p k).2.2 ≤ c.2.2)
    (x a : K) : ∀ m ∈ (bvpPoly M g k x a).support, Allowed3 c m :=
  fun m hm => allowed3_mono h1 h2 h3 (bvpPoly_allowed3 hp ht hG hk x a m hm)

/-- **Cylinder Singular Bound (`cyl_not_bound_77`):**
    Bounds marks lying on `y_3`-cylinder surfaces `W ∈ MinPrimes(f, separant f)` (`w_p = 1`)
    matching `cyl_not` in `rungNoAncLeafCost` (`mode = 2`)! -/
theorem cyl_not_bound_77 {w_msg : I → K} {Γ Γ_cyl : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_cyl ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hj3t1 : ¬ (j1 = 3 ∧ t1 = 1))
    (hcyl_on : ∀ γ ∈ Γ_cyl, ∃ W ∈ (intersectionIdeal f (separant f)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ W) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    Γ_cyl.card ≤ bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824 := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
  let c4_s2_b : BJHCap := bjhLiftedCap p_s2 133437
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
  have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
  have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
  have hch4 : Chamber3 c4_s2_b := by
    unfold c4_s2_b bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
  have hf_all : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hf_box.1.trans (by dsimp only [c0, bf, pb]; omega), hf_box.2.1.trans (by dsimp only [c0, jf]; omega), hf_box.2.2⟩
  have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant f))).support, Allowed3 c0_sep m := by
    have hs := shape_separant_le hf_box
    exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0_sep, pb]; omega), hs.2.1.trans (by dsimp only [c0_sep]; omega), hs.2.2⟩
  have hproper_sep : ¬ f ∣ separant f := by
    intro hdvd; obtain ⟨R, hR⟩ := hdvd
    have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
    have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
    rw [← hR] at hdeg
    have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape f) (shape f))).2.2
    dsimp only [shape] at h1 hdeg ht1 ⊢; omega
  have hrel_sep : IsRelPrime (toGeneric f) (toGeneric (separant f)) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hf.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hf.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hf.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hproper_sep (hass.dvd.trans (had hrq))
  let S_cyl_all := (intersectionIdeal f (separant f)).minimalPrimesFinset.filter fun W =>
    ∀ m, toGeneric (liftLower (coeff3 f m)) ∈ W
  have hmΔ : Messages6977 w_msg Γ_cyl s := hm.mono hsub
  have hb := bkk_4cut_bvp_5D_gen hmΔ f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch2 hch4 hch0 hch0
    hc2_coords hf_all hsep_all S_cyl_all (Finset.filter_subset _ _)
    (fun γ hγ => by obtain ⟨W, hWm, hWM, hWc⟩ := hcyl_on γ hγ; exact ⟨W, Finset.mem_filter.mpr ⟨hWm, hWc⟩, hWM⟩)
    true true false (w_min := 1) (w_zero := 1) le_rfl le_rfl
    (fun W hWin hWhit => by
      have hWf := Finset.mem_filter.mp hWin
      have hWm := hWf.1
      have hcoeffW := hWf.2
      have hwlen : (1 : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime :=
        K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime (Ideal.mem_minimalPrimesFinset.mp hWm).le
      have hsepW : toGeneric (separant f) ∈ W := (Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl))
      have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
      have hfW : toGeneric f ∈ W := (Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl))
      have hWht : W.height = 2 :=
        K1_13_6_1_2.pair_height
          (fun hz0 => hf.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
          hrel_sep (Ideal.mem_minimalPrimesFinset.mp hWm)
      rcases sing_prime_dichotomy hmΔ hf hf_box ht1 (by omega) hj_lt hj3t1 W hWp hWhit hfW hsepW with
        ⟨γ₀, hγ₀, huniq⟩ | ⟨_, k, hk1, hk2, hskW, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqW, hsep_lf_not, _⟩
      · let L0 : GeoJets := MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0)
        by_cases hL0 : L0 ∈ W
        · have hex_i : ∃ i : Fin 4, MvPolynomial.X i - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i) ∉ W := by
            by_contra hall; push_neg at hall
            let p := K1_13_6_2.actualPoint (extend (s γ₀))
            have hMle : markIdeal (extend (s γ₀)) ≤ W := by
              have hsubW : ∀ g : GeoJets, g - MvPolynomial.C (MvPolynomial.eval p g) ∈ W := fun g => by
                induction g using MvPolynomial.induction_on with
                | C a => simp [W.zero_mem]
                | add a b iha ihb =>
                  have heq : a + b - MvPolynomial.C (MvPolynomial.eval p (a + b)) =
                      (a - MvPolynomial.C (MvPolynomial.eval p a)) + (b - MvPolynomial.C (MvPolynomial.eval p b)) := by
                    simp [map_add]; ring
                  rw [heq]; exact W.add_mem iha ihb
                | mul_X a i iha =>
                  have heq : a * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval p (a * MvPolynomial.X i)) =
                      (a - MvPolynomial.C (MvPolynomial.eval p a)) * MvPolynomial.X i +
                      MvPolynomial.C (MvPolynomial.eval p a) * (MvPolynomial.X i - MvPolynomial.C (p i)) := by
                    simp [map_mul]; ring
                  rw [heq]; exact W.add_mem (Ideal.mul_mem_right _ W iha) (Ideal.mul_mem_left W _ (hall i))
              intro g hg
              have h0 : MvPolynomial.eval p g = 0 := hg
              have h1 := hsubW g; rw [h0, map_zero, sub_zero] at h1; exact h1
            let I0 : Ideal GeoJets := ⊥
            let I1 : Ideal GeoJets := RingHom.ker (MvPolynomial.aeval (fun i : Fin 4 =>
              if i = 0 then MvPolynomial.C (p 0) else MvPolynomial.X i : Fin 4 → GeoJets))
            let I2 : Ideal GeoJets := RingHom.ker (MvPolynomial.aeval (fun i : Fin 4 =>
              if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i : Fin 4 → GeoJets))
            let I3 : Ideal GeoJets := RingHom.ker (MvPolynomial.aeval (fun i : Fin 4 =>
              if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i : Fin 4 → GeoJets))
            have hI1p : I1.IsPrime := RingHom.ker_isPrime _
            have hI2p : I2.IsPrime := RingHom.ker_isPrime _
            have hI3p : I3.IsPrime := RingHom.ker_isPrime _
            have h01 : I0 < I1 := lt_of_le_of_ne bot_le fun h => by
              have hm : MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (p 0) ∈ I1 := by simp [I1]
              rw [← h] at hm; have h0 := Ideal.mem_bot.mp hm
              have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => p 0 + 1)) h0
              simp at h1
            have h12 : I1 < I2 := by
              refine lt_of_le_of_ne (fun g hg => ?_) fun h => by
                have hm : MvPolynomial.X (1 : Fin 4) - MvPolynomial.C (p 1) ∈ I2 := by simp [I2]
                rw [← h] at hm; simp [I1] at hm
                have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => p 1 + 1)) hm
                simp at h1
              change MvPolynomial.aeval _ g = 0 at hg ⊢
              let ψ : GeoJets →ₐ[GeoField] GeoJets := MvPolynomial.aeval (fun i : Fin 4 =>
                if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i)
              have hcomp : ∀ q : GeoJets, ψ (MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else MvPolynomial.X i) q) =
                MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i) q := fun q => by
                induction q using MvPolynomial.induction_on with
                | C a => simp [ψ]
                | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
                | mul_X a i ih =>
                  rw [map_mul, map_mul, map_mul, ih]; congr 1
                  fin_cases i <;> simp [ψ]
              rw [← hcomp g, hg, map_zero]
            have h23 : I2 < I3 := by
              refine lt_of_le_of_ne (fun g hg => ?_) fun h => by
                have hm : MvPolynomial.X (2 : Fin 4) - MvPolynomial.C (p 2) ∈ I3 := by simp [I3]
                rw [← h] at hm; simp [I2] at hm
                have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => p 2 + 1)) hm
                simp at h1
              change MvPolynomial.aeval _ g = 0 at hg ⊢
              let ψ : GeoJets →ₐ[GeoField] GeoJets := MvPolynomial.aeval (fun i : Fin 4 =>
                if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i)
              have hcomp : ∀ q : GeoJets, ψ (MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else MvPolynomial.X i) q) =
                MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i) q := fun q => by
                induction q using MvPolynomial.induction_on with
                | C a => simp [ψ]
                | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
                | mul_X a i ih =>
                  rw [map_mul, map_mul, map_mul, ih]; congr 1
                  fin_cases i <;> simp [ψ]
              rw [← hcomp g, hg, map_zero]
            have h3M : I3 ≤ markIdeal (extend (s γ₀)) := fun g hg => by
              change MvPolynomial.aeval _ g = 0 at hg
              change MvPolynomial.eval p g = 0
              have hcomp : ∀ q : GeoJets, MvPolynomial.eval p (MvPolynomial.aeval (fun i : Fin 4 =>
                  if i = 0 then MvPolynomial.C (p 0) else if i = 1 then MvPolynomial.C (p 1) else if i = 2 then MvPolynomial.C (p 2) else MvPolynomial.X i) q) =
                MvPolynomial.eval p q := fun q => by
                induction q using MvPolynomial.induction_on with
                | C a => simp
                | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
                | mul_X a i ih => rw [map_mul, map_mul, map_mul, ih]; congr 1; fin_cases i <;> simp
              rw [← hcomp g, hg, map_zero]
            have h3W : (3 : ℕ∞) ≤ I3.height := by
              haveI : I1.IsPrime := hI1p; haveI : I2.IsPrime := hI2p; haveI : I3.IsPrime := hI3p
              have h1 : (1 : ℕ∞) ≤ I1.height :=
                Order.add_one_le_of_lt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ _) (Ideal.height_strict_mono_of_isPrime h01))
              have h2 : (2 : ℕ∞) ≤ I2.height :=
                Order.add_one_le_of_lt (lt_of_le_of_lt h1 (Ideal.height_strict_mono_of_isPrime h12))
              exact Order.add_one_le_of_lt (lt_of_le_of_lt h2 (Ideal.height_strict_mono_of_isPrime h23))
            have hle_W : I3.height ≤ W.height := Ideal.height_mono (h3M.trans hMle)
            rw [hWht] at hle_W
            exact absurd (h3W.trans hle_W) (by decide)
          obtain ⟨i, hi_not⟩ := hex_i
          let Li : GeoJets := MvPolynomial.X i - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i)
          refine ⟨1, Li, le_rfl, hwlen, hi_not, ?_, ?_, fun C4 hC4m hC4hit => ?_⟩
          · intro m hm
            have hLi : oldEmbedding Li = MvPolynomial.X i.castSucc - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i) := by
              simp [Li, oldEmbedding]
            rw [hLi] at hm
            have hsub_supp : m ∈ (MvPolynomial.X i.castSucc : GeoJets5Alg).support ∪
                (MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) i) : GeoJets5Alg).support := by
              by_contra h; rw [Finset.mem_union, not_or] at h
              exact (MvPolynomial.mem_support_iff.mp hm) (by
                rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h.1,
                  MvPolynomial.notMem_support_iff.mp h.2, sub_self])
            rcases Finset.mem_union.mp hsub_supp with h1 | h2
            · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1; subst h1
              fin_cases i <;> simp [Allowed3, c2_s, bf, jf] <;> omega
            · have h2' := MvPolynomial.support_C_subset h2; rw [Finset.mem_singleton] at h2'; subst h2'; simp [Allowed3]
          · intro γ hγ hWM; rw [huniq γ hγ hWM, evalAlg5_oldEmbedding_5d]
            change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀))) Li = 0; simp [Li]
          · refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inl ⟨by omega, Or.inl ⟨rfl, γ₀, hγ₀, fun γ hγ hC4M => huniq γ hγ (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le |>.trans hC4M)⟩⟩⟩
        · refine ⟨1, L0, le_rfl, hwlen, hL0, ?_, ?_, fun C4 hC4m hC4hit => ?_⟩
          · intro m hm
            have hL0' : oldEmbedding L0 = MvPolynomial.X (0 : Fin 5) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) := by
              simp [L0, oldEmbedding]
            rw [hL0'] at hm
            have hsub_supp : m ∈ (MvPolynomial.X (0 : Fin 5) : GeoJets5Alg).support ∪
                (MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) : GeoJets5Alg).support := by
              by_contra h; rw [Finset.mem_union, not_or] at h
              exact (MvPolynomial.mem_support_iff.mp hm) (by
                rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp h.1,
                  MvPolynomial.notMem_support_iff.mp h.2, sub_self])
            rcases Finset.mem_union.mp hsub_supp with h1 | h2
            · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1; subst h1; simp [Allowed3, c2_s, bf, jf]
            · have h2' := MvPolynomial.support_C_subset h2; rw [Finset.mem_singleton] at h2'; subst h2'; simp [Allowed3]
          · intro γ hγ hWM; rw [huniq γ hγ hWM, evalAlg5_oldEmbedding_5d]
            change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀))) L0 = 0; simp [L0]
          · refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inl ⟨by omega, Or.inl ⟨rfl, γ₀, hγ₀, fun γ hγ hC4M => huniq γ hγ (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le |>.trans hC4M)⟩⟩⟩
      · exfalso
        obtain ⟨m, hm⟩ := not_cyl_of_separant_not_mem hWp hWht hf ht1 hskW hsk1_not
        exact hm (hcoeffW m)
      · have hlf_notW : toGeneric (lowerFlow q_C) ∉ W := fun hlfW => by
          obtain ⟨m, hm⟩ := not_cyl_of_separant_not_mem hWp hWht hf ht1 hlfW hsep_lf_not
          exact hm (hcoeffW m)
        have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
          have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
          exact ⟨h1.1.trans (by simp [p_s2, pb]), h1.2.1, h1.2.2⟩
        have hlf_all : ∀ m ∈ (oldEmbedding (toGeneric (lowerFlow q_C))).support, Allowed3 c2_s m := fun m hm =>
          allowed3_mono (a := (max bf (jf + 2), jf + 2, 0)) (b := c2_s) le_rfl le_rfl (Nat.zero_le _)
            (row4_allowed3_of_box
              (⟨hlf_box.1.trans (by dsimp only [p_s2, bf, pb]; omega), hlf_box.2.1.trans (by dsimp only [p_s2, jf]; omega), hlf_box.2.2⟩ :
                InBox (shape (lowerFlow q_C)) ⟨max bf (jf + 2), jf + 2, 1⟩) m hm)
        refine ⟨1, toGeneric (lowerFlow q_C), le_rfl, hwlen, hlf_notW, hlf_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
        · rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero (K1_13_6_1.mem_markIdeal.mp (hWM hqW)))
        · refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le, Or.inl ⟨by omega, ?_⟩⟩
          by_cases hsepC : toGeneric (separant (lowerFlow q_C)) ∈ C4
          · left; refine ⟨rfl, ?_⟩
            obtain ⟨γ₀, hγ₀, hC4₀⟩ := hC4hit
            refine ⟨γ₀, hγ₀, fun γ hγ hC4γ => ?_⟩
            let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            haveI : (W.comap incl3).IsPrime := hWp.comap incl3
            haveI : (C4.comap incl3).IsPrime := hC4p.comap incl3
            have hW_le_C4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hlt3 : W.comap incl3 < C4.comap incl3 := by
              refine lt_of_le_of_ne (Ideal.comap_mono hW_le_C4) fun heq => hsep_lf_not ?_
              have hsepC' : toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q_C)) ∈ C4 :=
                (separant_lowerFlow_mem_iff hC4p q_C).mp hsepC
              have h1 : toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q_C)) =
                  incl3 (MvPolynomial.map K1_13_6.genericCoeffs (MvPolynomial.pderiv (2 : Fin 3) q_C)) := by
                unfold toGeneric liftLower incl3; simp [MvPolynomial.map_rename]
              have hm : MvPolynomial.map K1_13_6.genericCoeffs (MvPolynomial.pderiv (2 : Fin 3) q_C) ∈ C4.comap incl3 := by
                change incl3 _ ∈ C4; rw [← h1]; exact hsepC'
              rw [← heq] at hm
              change incl3 _ ∈ W at hm; rw [← h1] at hm
              exact (separant_lowerFlow_mem_iff hWp q_C).mpr hm
            have hW3_ht : (2 : ℕ∞) ≤ (W.comap incl3).height :=
              height_comap3_ge_two_of_coeff3 hWp hf ht1 hcoeffW
            have hC4_max : (C4.comap incl3).IsMaximal := by
              rw [Ideal.isMaximal_iff]
              refine ⟨fun h1 => (hC4p.comap incl3).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), fun J x hle hx hxJ => ?_⟩
              by_contra h1J
              have hJtop : J ≠ ⊤ := fun ht => h1J (ht ▸ Submodule.mem_top)
              obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJtop
              haveI : M.IsPrime := hMmax.isPrime
              have hltM : C4.comap incl3 < M := lt_of_le_of_ne (hle.trans hJM) fun heq => hx (heq ▸ hJM hxJ)
              have hge3 : (3 : ℕ∞) ≤ (C4.comap incl3).height :=
                Order.add_one_le_of_lt (lt_of_le_of_lt hW3_ht (Ideal.height_strict_mono_of_isPrime hlt3))
              have hge4 : (4 : ℕ∞) ≤ M.height := Order.add_one_le_of_lt (lt_of_le_of_lt hge3 (Ideal.height_strict_mono_of_isPrime hltM))
              have hMle := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
              rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] at hMle
              simp only [Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at hMle
              have hle3 : M.height ≤ 3 := WithBot.coe_le_coe.mp hMle
              exact absurd (hge4.trans hle3) (by decide)
            have heq3 (γ' : K) (hC4' : C4 ≤ markIdeal (extend (s γ'))) : C4.comap incl3 = (markIdeal (extend (s γ'))).comap incl3 :=
              hC4_max.eq_of_le ((RingHom.ker_isPrime _).comap incl3).ne_top (Ideal.comap_mono hC4')
            have heq := (heq3 γ hC4γ).symm.trans (heq3 γ₀ hC4₀)
            have h0 : MvPolynomial.X (0 : Fin 3) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) ∈
                (markIdeal (extend (s γ))).comap incl3 := by
              rw [heq]; change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀)))
                (incl3 (MvPolynomial.X 0 - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0))) = 0
              simp [incl3]
            have hval : K1_13_6_2.actualPoint (extend (s γ)) 0 = K1_13_6_2.actualPoint (extend (s γ₀)) 0 := by
              have : MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ)))
                  (incl3 (MvPolynomial.X 0 - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0))) = 0 := h0
              simp [incl3] at this; exact sub_eq_zero.mp this
            have hsg : extend (s γ) = extend (s γ₀) := by
              unfold K1_13_6_2.actualPoint K1_13.jet at hval
              simp only [Fin.val_zero, Polynomial.hasseDeriv_zero, LinearMap.id_apply] at hval
              exact ((algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)) hval
            have hs_eq : s γ = s γ₀ := Polynomial.map_injective K1_13.embed K1_13.embed.injective hsg
            exact hmΔ.distinct hγ hγ₀ hs_eq
          · right; left; refine ⟨rfl, lowerFlow q_C,
              (Ideal.mem_minimalPrimesFinset.mp hC4m).le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
              hsepC,
              flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
              fun x y => bvpPoly_allowed3_mono hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5) le_rfl le_rfl le_rfl x y,
              row4_allowed3_of_box (by
                have hs := shape_separant_le hlf_box
                exact ⟨hs.1.trans (by simp [c0, bf, p_s2, pb]; omega), hs.2.1.trans (by simp [c0, jf, p_s2]; omega), hs.2.2⟩),
              fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M ((Ideal.mem_minimalPrimesFinset.mp hC4m).le
                (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))),
              fun hfalse => absurd hfalse (by decide)⟩)
  unfold bvpTerm
  simp only [↓reduceIte, Bool.false_eq_true, add_zero, mul_one, errors6977, incidenceGap6977] at hb
  exact hb

/-- Helper: `cycleLength (W ⊔ span {Q}) C4 ≥ l` whenever `VanishesTo C4 Q l` (`Q ∉ W`, `C4` minimal prime). -/
theorem cycleLength_cut_ge_of_vanishesTo {W C4 : Ideal GeoJets} (hWp : W.IsPrime)
    {Q : GeoJets} (hQnot : Q ∉ W) (hC4m : (W ⊔ Ideal.span {Q}).IsMinimalPrime C4)
    {l : ℕ} (hvan : VanishesTo C4 Q l) :
    (l : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {Q}) C4 hC4m.isPrime := by
  haveI : W.IsPrime := hWp
  haveI : C4.IsPrime := hC4m.isPrime
  exact principalCut_cycleLength_ge hQnot hC4m (Koala6978.Jet4.AlgGeo.mem_maximalIdeal_pow_of_vanishesTo hvan)

/-- **Pure Singular Mark Bound (`pure_sing_bound_77`):**
    Bounds ALL singular marks `Γ_sing` covered by `Surfaces_in ⊆ MinPrimes(f, separant f)` where each
    `W ∈ Surfaces_in` has `cycleLength ≥ multW` and a cut `Q_W ∉ W` in `c_cut` with `OrderAt Q_W l_cut`! -/
theorem pure_sing_bound_77 {w_msg : I → K} {Γ Γ_sing : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_sing ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape f).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_sing, atJet f (extend (s γ)) = 0)
    (hsep : ∀ γ ∈ Γ_sing, atJet (separant f) (extend (s γ)) = 0)
    {c_cut : BJHCap} (hch_cut : Chamber3 c_cut) (hc_cut_t0 : c_cut.2.2 = 0)
    {l_cut multW : ℕ} (hl_cut : 1 ≤ l_cut) (hmultW : 1 ≤ multW)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f (separant f)).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_sing, ∃ W ∈ Surfaces_in, W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_sing, W ≤ markIdeal (extend (s γ))) →
      (multW : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_cut.1 ∧ (shape Q_W).j ≤ c_cut.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_sing, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) l_cut) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_sing.card ≤ pureSingCost b1 j1 t1 c0 c_cut l_cut multW := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  by_cases hj3t1 : j1 = 3 ∧ t1 = 1
  · have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hsep_sh := shape_separant_le hf_box
    have hsep_j0 : (shape (separant f)).j = 0 := by have := hsep_sh.2.1; dsimp only at this; omega
    have hle := subcase2c_row1_bound hm (separant f) hsep_ne hsep_j0 Γ_sing hsub hsep
    unfold pureSingCost; simp only [hj3t1.1, hj3t1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact hle.trans (by have := hsep_sh.1; dsimp only at this; omega)
  · have hflag : (j1 == 3 && t1 == 1) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]; tauto
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let p_s1 : Shape := ⟨max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, max 1 (t1 - 1)⟩
    let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
    let c4_s1 : BJHCap := if 2 ≤ t1 then bjhLiftedCap p_s1 133437 else (4, 4, 1)
    let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
    let c4_j : BJHCap := (max c4_s1.1 c4_s2.1, max c4_s1.2.1 c4_s2.2.1, max c4_s1.2.2 c4_s2.2.2)
    have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
    have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
    have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
    have hp_s1 : K1_13_7_1.Chamber p_s1 := ⟨by dsimp only [p_s1]; omega, by dsimp only [p_s1]; omega⟩
    have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
    have hch_s1 : Chamber3 c4_s1 := by
      unfold c4_s1; split_ifs
      · unfold bjhLiftedCap Chamber3; dsimp only
        have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s1.t) / 2)) ((4 + 133437 * (p_s1.j - 2)) / 4)
        exact ⟨by omega, le_max_right _ _⟩
      · exact ⟨by decide, by decide⟩
    have hch_s2 : Chamber3 c4_s2 := by
      unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
      have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
      exact ⟨by omega, le_max_right _ _⟩
    have hch4 : Chamber3 c4_j := ⟨by
      have h1 := hch_s1.1; have h2 := hch_s2.1; dsimp only [c4_j]; omega, by
      have h1 := hch_s1.2; have h2 := hch_s2.2; dsimp only [c4_j]; omega⟩
    have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
    have hf_all : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
      row4_allowed3_of_box ⟨hf_box.1.trans (by dsimp only [c0, bf, pb]; omega), hf_box.2.1.trans (by dsimp only [c0, jf]; omega), hf_box.2.2⟩
    have hsep_all : ∀ m ∈ (oldEmbedding (toGeneric (separant f))).support, Allowed3 c0_sep m := by
      have hs := shape_separant_le hf_box
      exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0_sep, pb]; omega), hs.2.1.trans (by dsimp only [c0_sep]; omega), hs.2.2⟩
    have hproper_sep : ¬ f ∣ separant f := by
      intro hdvd; obtain ⟨R, hR⟩ := hdvd
      have hsep_ne : separant f ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
      have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
      have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
      rw [← hR] at hdeg
      have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape f) (shape f))).2.2
      dsimp only [shape] at h1 hdeg ht1 ⊢; omega
    have hmS : Messages6977 w_msg Γ_sing s := hm.mono hsub
    have hb := bkk_4cut_bvp_5D_gen hmS f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch_cut hch4 hch0 hch_cut
      hc2_coords hf_all hsep_all Surfaces_in hSurf_sub hSurf_cov true true true (Nat.mul_pos hmultW hl_cut) hmultW
      (fun W hWin hWhit => by
        obtain ⟨hwlen, Q_W, hQb, hQj, hQnot, hQord⟩ := hW_cut W hWin hWhit
        have hWm := hSurf_sub hWin
        have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
        have hc_eq : (c_cut.1, c_cut.2.1, 0) = c_cut := by
          rcases c_cut with ⟨a, b, c⟩; dsimp only at hc_cut_t0 ⊢; rw [hc_cut_t0]
        have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_W)).support, Allowed3 c_cut m := by
          have h0 := row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_W) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩)
          intro m hm; rw [← hc_eq]; exact h0 m hm
        refine ⟨multW, toGeneric Q_W, hmultW, hwlen, hQnot, hQ_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
        · rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWM) hl_cut)
        · by_cases hvan : VanishesTo C4 (toGeneric Q_W) l_cut
          · -- `VanishesTo C4 Q_W l_cut` ⇒ `wC := l_cut`! Apply `sing_prime_dichotomy` to `C4`!
            have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hfC4 : toGeneric f ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
            have hsepC4 : toGeneric (separant f) ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl)))
            refine ⟨l_cut, hl_cut, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
            rcases sing_prime_dichotomy hmS hf hf_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit hfC4 hsepC4 with
              ⟨γ₀, hγ₀, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
            · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
            · -- Non-cylindrical `gC := separant^[k] f ∈ C4`!
              have ht1_2 : 2 ≤ t1 := ht2.trans hf_box.2.2
              have hg_box : InBox (shape (separant^[k] f)) p_s1 := by
                have h1 := shape_iter_separant_le hf_box k
                exact ⟨h1.1.trans (by dsimp only [p_s1, pb]; omega), h1.2.1.trans (by dsimp only [p_s1]; omega),
                  h1.2.2.trans (by dsimp only [p_s1]; omega)⟩
              have hbvp_s1 : ∀ x y m, m ∈ (bvpPoly 133442 (separant^[k] f) 133437 x y).support → Allowed3 c4_j m := by
                have hc4_eq : c4_s1 = bjhLiftedCap p_s1 133437 := if_pos ht1_2
                exact fun x y => bvpPoly_allowed3_mono hp_s1 (by dsimp only [p_s1]; omega) hg_box (by omega : 133442 ≤ 133437 + 5)
                  (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) (hc4_eq ▸ le_max_left _ _) x y
              have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] f)))).support, Allowed3 c0 m := by
                have hs := shape_separant_le hg_box
                exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s1, pb]; omega),
                  hs.2.1.trans (by dsimp only [c0, jf, p_s1]; omega), hs.2.2⟩
              right; left; refine ⟨rfl, separant^[k] f, hskC, hsk1_not,
                flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_s1, pb]; omega) (by dsimp only [c2_s, jf, p_s1]; omega),
                hbvp_s1, hsep_s1,
                fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
                fun hfalse => absurd hfalse (by decide)⟩
            · -- `q_C : Row 3` with `liftLower q_C ∈ C4`, `separant (lowerFlow q_C) ∉ C4`!
              have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
              by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
              · have hbvp_s2 : ∀ x y m, m ∈ (bvpPoly 133442 (lowerFlow q_C) 133437 x y).support → Allowed3 c4_j m :=
                  fun x y => bvpPoly_allowed3_mono hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y
                have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                  have hs := shape_separant_le hlf_box
                  exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                    hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
                right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                  flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                  hbvp_s2, hsep_s2,
                  fun γ hγ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                  fun hfalse => absurd hfalse (by decide)⟩
              · -- `lowerFlow q_C ∉ C4`! Branch 3: 4D cut in `c4_j` (since `p_s2 ≤ c4_s2 ≤ c4_j`!)!
                right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ hγ hC4M =>
                  K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                have h0 := row4_allowed3_of_box hlf_box m hm
                have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                  unfold c4_s2 bjhLiftedCap; dsimp only
                  have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                  have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                    (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                  exact ⟨hB, hJ⟩
                exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · -- `¬ VanishesTo C4 Q_W l_cut` ⇒ `∃ β, multiOrder β < l_cut ∧ hasseDeriv β (toGeneric Q_W) ∉ C4`! Branch 5 (`hasZero`)!
            unfold VanishesTo at hvan; push_neg at hvan
            obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
            refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
            · -- `hasseDeriv β (toGeneric Q_W)` is in `c_cut`!
              have hQ_all_b : ∀ m ∈ (oldEmbedding (hasseDeriv β (toGeneric Q_W))).support, Allowed3 c_cut m := by
                have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                  ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                    coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
                rw [← hhd]
                have hsupp : ∀ m ∈ (hasseDeriv β Q_W).support, m + β ∈ Q_W.support := fun m hm => by
                  rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                  rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
                have hbox : InBox (shape (hasseDeriv β Q_W)) ⟨c_cut.1, c_cut.2.1, (shape Q_W).t⟩ := by
                  refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
                  · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
                    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
                    exact (Nat.le_add_right _ _).trans (h1.trans hQb)
                  · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
                    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
                    exact (Nat.le_add_right _ _).trans (h1.trans hQj)
                  · change (hasseDeriv β Q_W).degreeOf 3 ≤ Q_W.degreeOf 3
                    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
                    refine Finset.sup_le fun m hm => ?_
                    exact (by simp : m 3 ≤ (m + β) 3).trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm))
                intro m hm; rw [← hc_eq]; exact row4_allowed3_of_box hbox m hm
              exact hQ_all_b
            · -- `OrderAt (hasseDeriv β Q_W) (extend (s γ)) (l_cut - multiOrder β) ≥ 1` ⇒ `atJet = 0`!
              have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
              have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
              rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
              apply atJet_eq_zero_of_orderAt_5d (r := l_cut - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
              intro m hm
              have hcomm : K1_13.shiftJet (hasseDeriv β Q_W) (extend (s γ)) = hasseDeriv β (K1_13.shiftJet Q_W (extend (s γ))) :=
                shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) β Q_W
              rw [hcomm] at hm
              have hma : m + β ∈ (K1_13.shiftJet Q_W (extend (s γ))).support := by
                rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
                rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
              have hge := hQord γ hγ hWM (m + β) hma
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
              unfold multiOrder; omega)
    unfold pureSingCost bvpTerm; rw [hflag, if_neg (by decide)]
    simp only [↓reduceIte, errors6977, incidenceGap6977] at hb ⊢
    rw [show 13824 * multW * l_cut = 13824 * (multW * l_cut) by ring]
    exact hb

/-- Canonical finite set of irreducible `Row 4` factors (`t ≥ 1`) of a nonzero `g : Row 4`,
    satisfying `∑ h ∈ canonFactors g, (shape h).b ≤ (shape g).b` and covering any prime `W`
    with `toGeneric g ∈ W ∧ toGeneric (separant g) ∉ W`! -/
noncomputable def canonFactors (g : Row 4) : Finset (Row 4) := by
  classical
  by_cases hg0 : g = 0
  · exact ∅
  · have hgk0 : toGen g ≠ 0 := fun h0 => hg0 (MvPolynomial.map_injective _ (IsFractionRing.injective _ _) (by simpa [toGen] using h0))
    let facs := (UniqueFactorizationMonoid.factors (toGen g)).toFinset.filter fun q => 1 ≤ (shape4 q).t
    exact facs.attach.image fun q =>
      Classical.choose (clearDenom_irred_genToRow4 (UniqueFactorizationMonoid.irreducible_of_factor q.1
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp q.2).1)))

theorem canonFactors_spec {g : Row 4} (hg0 : g ≠ 0) :
    (∀ h ∈ canonFactors g, Irreducible h ∧ 1 ≤ (shape h).t ∧ toGen h ∣ toGen g) ∧
    (∑ h ∈ canonFactors g, (shape h).b ≤ (shape g).b) ∧
    (∀ W : Ideal GeoJets, W.IsPrime → toGeneric g ∈ W → toGeneric (separant g) ∉ W →
      ∃ h ∈ canonFactors g, toGeneric h ∈ W ∧ toGeneric (separant h) ∉ W) := by
  classical
  have hgk0 : toGen g ≠ 0 := fun h0 => hg0 (MvPolynomial.map_injective _ (IsFractionRing.injective _ _) (by simpa [toGen] using h0))
  let facs := (UniqueFactorizationMonoid.factors (toGen g)).toFinset.filter fun q => 1 ≤ (shape4 q).t
  let hOf (q : {x // x ∈ facs}) : Row 4 :=
    Classical.choose (clearDenom_irred_genToRow4 (UniqueFactorizationMonoid.irreducible_of_factor q.1
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp q.2).1)))
  have hh_spec (q : {x // x ∈ facs}) : ∃ u : GenericField, Irreducible (hOf q) ∧ u ≠ 0 ∧
      toGen (hOf q) = MvPolynomial.C u * q.1 ∧ (hOf q).support = q.1.support ∧ shape (hOf q) = shape4 q.1 :=
    Classical.choose_spec (clearDenom_irred_genToRow4 (UniqueFactorizationMonoid.irreducible_of_factor q.1
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp q.2).1)))
  have hh_assoc (q : {x // x ∈ facs}) : Associated (toGen (hOf q)) q.1 := by
    obtain ⟨u, _, hu0, hqeq, _, _⟩ := hh_spec q
    have hu_u : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
    obtain ⟨uv, huv⟩ := hu_u
    exact ⟨uv⁻¹, by rw [hqeq, ← huv, mul_comm (↑uv : GenJets), mul_assoc, Units.mul_inv, mul_one]⟩
  have hcf_eq : canonFactors g = facs.attach.image hOf := by unfold canonFactors; simp [hg0, facs, hOf]
  have hh_sh (q : {x // x ∈ facs}) : (shape (hOf q)).b = (shape4 q.1).b ∧ (shape (hOf q)).t = (shape4 q.1).t := by
    obtain ⟨_, _, _, _, _, hsh⟩ := hh_spec q
    rw [hsh]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    rw [hcf_eq] at hh; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh
    have hq_mem := Finset.mem_filter.mp q.2
    obtain ⟨_, hirr, _, _, _, _⟩ := hh_spec q
    refine ⟨hirr, by rw [(hh_sh q).2]; exact hq_mem.2, ?_⟩
    exact (hh_assoc q).dvd.trans (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hq_mem.1))
  · rw [hcf_eq]
    have hprod_b : ∀ (S : Finset GenJets), (∀ q ∈ S, q ≠ 0) → ∑ q ∈ S, (shape4 q).b = (shape4 (∏ q ∈ S, q)).b := by
      intro S; induction S using Finset.induction with
      | empty => intro _; simp [shape4]
      | @insert a s has ih =>
        intro hne
        rw [Finset.sum_insert has, Finset.prod_insert has, ih (fun q hq => hne q (Finset.mem_insert_of_mem hq))]
        have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a s)
        have hp0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => hne q (Finset.mem_insert_of_mem hq)
        have hmul := shape4_mul_eq ha0 hp0
        rw [hmul.1]
    have hle_sum : ∑ h ∈ facs.attach.image hOf, (shape h).b ≤ ∑ q ∈ facs.attach, (shape (hOf q)).b :=
      Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    have hsum_eq : ∑ q ∈ facs.attach, (shape (hOf q)).b = ∑ q ∈ facs, (shape4 q).b := by
      rw [Finset.sum_congr rfl (fun q _ => (hh_sh q).1), Finset.sum_attach facs (fun q => (shape4 q).b)]
    have hfacs_ne : ∀ q ∈ facs, q ≠ 0 := fun q hq =>
      (UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1)).ne_zero
    have hprod_dvd : (∏ q ∈ facs, q) ∣ toGen g := by
      have hle_m : facs.val ≤ UniqueFactorizationMonoid.factors (toGen g) := by
        rw [Multiset.le_iff_count]; intro a
        by_cases ha : a ∈ facs
        · rw [Multiset.nodup_iff_count_eq_one.mp facs.nodup a ha]
          exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      exact (Multiset.prod_dvd_prod_of_le hle_m).trans (UniqueFactorizationMonoid.factors_prod hgk0).dvd
    obtain ⟨R, hR⟩ := hprod_dvd
    have hp0 : ∏ q ∈ facs, q ≠ 0 := Finset.prod_ne_zero_iff.mpr hfacs_ne
    have hR0 : R ≠ 0 := fun h0 => hgk0 (by rw [hR, h0, mul_zero])
    have hsh_g : (shape4 (toGen g)).b = (shape g).b := by
      have hsupp : (toGen g).support = g.support :=
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
      simp only [shape4, shape, MvPolynomial.totalDegree, hsupp]
    have hsh_mul := shape4_mul_eq hp0 hR0
    rw [← hR] at hsh_mul
    calc ∑ h ∈ facs.attach.image hOf, (shape h).b
        ≤ ∑ q ∈ facs, (shape4 q).b := hsum_eq ▸ hle_sum
      _ = (shape4 (∏ q ∈ facs, q)).b := hprod_b facs hfacs_ne
      _ ≤ (shape4 (toGen g)).b := by rw [hsh_mul.1]; omega
      _ = (shape g).b := hsh_g
  · intro W hWp hgW hsepW
    have hpd_zero_of_deg0 : ∀ p : GeoJets, p.degreeOf 3 = 0 → MvPolynomial.pderiv (3 : Fin 4) p = 0 := fun p hd0 => by
      rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]; intro hv
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset] at hv
      have hpos : 0 < p.degrees.count 3 := Multiset.count_pos.mpr hv
      rw [← MvPolynomial.degreeOf_def] at hpos; omega
    have hunit_pd : ∀ u : GenJetsˣ, MvPolynomial.pderiv (3 : Fin 4) (genToGeo (↑u : GenJets)) = 0 := fun u => by
      have hmul := shape4_mul_eq u.ne_zero u⁻¹.ne_zero
      have h1 : (↑u : GenJets) * (↑u⁻¹ : GenJets) = 1 := Units.mul_inv u
      have ht0 : (↑u : GenJets).degreeOf 3 = 0 := by
        have h1t : (shape4 (1 : GenJets)).t = 0 := by simp [shape4]
        have hmt := hmul.2.2; rw [h1, h1t] at hmt
        change (shape4 (↑u : GenJets)).t = 0; omega
      apply hpd_zero_of_deg0
      unfold genToGeo; rw [MvPolynomial.degreeOf_map_of_injective (algebraMap GenericField GeoField).injective]; exact ht0
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hgk0
    have hprod_W : genToGeo (UniqueFactorizationMonoid.factors (toGen g)).prod ∈ W := by
      have heq : (UniqueFactorizationMonoid.factors (toGen g)).prod = (↑u⁻¹ : GenJets) * toGen g := by
        have hhu : (UniqueFactorizationMonoid.factors (toGen g)).prod * (↑u : GenJets) = toGen g := hu
        have hinv : (↑u⁻¹ : GenJets) * (↑u : GenJets) = 1 := Units.inv_mul u
        conv_rhs => rw [← hhu]
        rw [mul_comm _ (↑u : GenJets), ← mul_assoc, hinv, one_mul]
      rw [heq, map_mul, genToGeo_toGen]; exact Ideal.mul_mem_left W _ hgW
    have hsep_not_prod : MvPolynomial.pderiv (3 : Fin 4) (genToGeo (UniqueFactorizationMonoid.factors (toGen g)).prod) ∉ W := by
      intro hm
      have heq : toGeneric g = genToGeo (UniqueFactorizationMonoid.factors (toGen g)).prod * genToGeo (↑u : GenJets) := by
        have hhu : (UniqueFactorizationMonoid.factors (toGen g)).prod * (↑u : GenJets) = toGen g := hu
        conv_lhs => rw [← genToGeo_toGen g, ← hhu]
        rw [map_mul]
      have hu_pd := hunit_pd u
      apply hsepW
      have hsep_eq : toGeneric (separant g) = MvPolynomial.pderiv (3 : Fin 4) (toGeneric g) := by
        ext m; unfold toGeneric separant; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
      rw [hsep_eq, heq, Derivation.leibniz, hu_pd, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
      exact Ideal.mul_mem_left W _ hm
    have hpick : ∀ l : List GenJets, genToGeo l.prod ∈ W →
        MvPolynomial.pderiv (3 : Fin 4) (genToGeo l.prod) ∉ W →
        ∃ q ∈ l, genToGeo q ∈ W ∧ MvPolynomial.pderiv (3 : Fin 4) (genToGeo q) ∉ W := by
      intro l; induction l with
      | nil => intro _ hnot; exact absurd (by simp [W.zero_mem]) hnot
      | cons a t ih =>
        intro hmem hnot
        rw [List.prod_cons, map_mul] at hmem hnot
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hnot
        by_cases haW : genToGeo a ∈ W
        · by_cases htW : genToGeo t.prod ∈ W
          · exfalso; exact hnot (W.add_mem (Ideal.mul_mem_right _ W haW) (Ideal.mul_mem_right _ W htW))
          · by_cases hapd : MvPolynomial.pderiv (3 : Fin 4) (genToGeo a) ∈ W
            · exfalso; exact hnot (W.add_mem (Ideal.mul_mem_right _ W haW) (Ideal.mul_mem_left W _ hapd))
            · exact ⟨a, List.mem_cons_self, haW, hapd⟩
        · have htW : genToGeo t.prod ∈ W := (hWp.mem_or_mem hmem).resolve_left haW
          have htpd : MvPolynomial.pderiv (3 : Fin 4) (genToGeo t.prod) ∉ W := fun h =>
            hnot (W.add_mem (Ideal.mul_mem_left W _ h) (Ideal.mul_mem_right _ W htW))
          obtain ⟨q, hqm, hqW, hqpd⟩ := ih htW htpd
          exact ⟨q, List.mem_cons_of_mem _ hqm, hqW, hqpd⟩
    obtain ⟨l, hl⟩ := Quotient.exists_rep (UniqueFactorizationMonoid.factors (toGen g))
    have hprod_l : l.prod = (UniqueFactorizationMonoid.factors (toGen g)).prod := by rw [← hl]; rfl
    obtain ⟨q, hql, hqW, hqpd⟩ := hpick l (hprod_l ▸ hprod_W) (hprod_l ▸ hsep_not_prod)
    have hq_in_m : q ∈ UniqueFactorizationMonoid.factors (toGen g) := by rw [← hl]; exact Multiset.mem_coe.mpr hql
    have hq_t1 : 1 ≤ (shape4 q).t := by
      by_contra h0; push_neg at h0
      have hdeg0 : (genToGeo q).degreeOf 3 = 0 := by
        unfold genToGeo; rw [MvPolynomial.degreeOf_map_of_injective (algebraMap GenericField GeoField).injective]
        change (shape4 q).t = 0; omega
      exact hqpd (hpd_zero_of_deg0 _ hdeg0 ▸ W.zero_mem)
    have hq_facs : q ∈ facs := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hq_in_m, hq_t1⟩
    let q0 : {x // x ∈ facs} := ⟨q, hq_facs⟩
    refine ⟨hOf q0, by rw [hcf_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hh_assoc q0
      have heq : toGeneric (hOf q0) = genToGeo q * genToGeo (↑v⁻¹ : GenJets) := by
        rw [← genToGeo_toGen (hOf q0)]
        have hhv : toGen (hOf q0) * (↑v : GenJets) = q := hv
        have hinv : (↑v : GenJets) * (↑v⁻¹ : GenJets) = 1 := Units.mul_inv v
        have : toGen (hOf q0) = q * ↑v⁻¹ := by rw [← hhv, mul_assoc, hinv, mul_one]
        rw [this, map_mul]
      rw [heq]; exact Ideal.mul_mem_right _ W hqW
    · obtain ⟨v, hv⟩ := hh_assoc q0
      have heq : genToGeo q = toGeneric (hOf q0) * genToGeo (↑v : GenJets) := by
        have hhv : toGen (hOf q0) * (↑v : GenJets) = q := hv
        rw [← genToGeo_toGen (hOf q0), ← map_mul, hhv]
      have hv_pd := hunit_pd v
      intro hmem; apply hqpd
      have hsep_eq : toGeneric (separant (hOf q0)) = MvPolynomial.pderiv (3 : Fin 4) (toGeneric (hOf q0)) := by
        ext m; unfold toGeneric separant; simp [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
      rw [hsep_eq] at hmem
      rw [heq, Derivation.leibniz, hv_pd, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
      exact Ideal.mul_mem_left W _ hmem

/-! ### Section 5: Exact `box4CardExact` & 100%-Sound Single-Rectangle `W17` Grassmann Bound -/

private theorem sum_range_id_two (N : ℕ) :
    2 * (∑ q ∈ Finset.range N, q) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [this, h2]; ring

private theorem sum_range_sq_six (N : ℕ) :
    6 * (∑ q ∈ Finset.range N, q ^ 2) = N * (N - 1) * (2 * N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : m + 2 - 1 = m + 1 := by omega
      have h4 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      rw [h1, h2, h3, h4]; ring

private theorem sum_range_cube_four (N : ℕ) :
    4 * (∑ q ∈ Finset.range N, q ^ 3) = (N * (N - 1)) ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2]; ring

private theorem sum_range_id_div (N : ℕ) :
    ∑ q ∈ Finset.range N, q = N * (N - 1) / 2 := by
  have h := sum_range_id_two N; omega

private theorem sum_range_sq_div (N : ℕ) :
    ∑ q ∈ Finset.range N, q ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
  have h := sum_range_sq_six N; omega

private theorem sum_range_cube_div (N : ℕ) :
    ∑ q ∈ Finset.range N, q ^ 3 = (N * (N - 1) / 2) ^ 2 := by
  have h1 := sum_range_id_two N
  have h3 := sum_range_cube_four N
  have hev : 2 ∣ N * (N - 1) := ⟨∑ q ∈ Finset.range N, q, h1.symm⟩
  obtain ⟨k, hk⟩ := hev
  rw [hk] at h3 ⊢
  have hd : 2 * k / 2 = k := by omega
  rw [hd]
  have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  omega

/-- Exact fiber formula for `J ≤ B`: `2 * ∑_{m2=0}^{r/2} ∑_{m1=0}^{r-2m2} (B - m3 - m2 - m1 + 1) = (r/2+1)*(r+1-r/2)*(2*B-J+2+m3)`. -/
private theorem fiber_exact_two {B J m3 : ℕ} (hJB : J ≤ B) (hm3 : 3 * m3 ≤ J) :
    2 * (∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
      ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1)) =
    ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3) := by
  set r := J - 3 * m3
  have hinner (m2 : ℕ) (hm2 : m2 ≤ r / 2) :
      2 * (∑ m1 ∈ Finset.range (r - 2 * m2 + 1), (B - m3 - m2 - m1 + 1)) =
        (r - 2 * m2 + 1) * (2 * B - J + 2 + m3) := by
    set n := r - 2 * m2
    have hn_le : n ≤ B - m3 - m2 := by omega
    have hsum : ∑ m1 ∈ Finset.range (n + 1), (B - m3 - m2 - m1 + 1) =
        (n + 1) * (B - m3 - m2 + 1) - ∑ m1 ∈ Finset.range (n + 1), m1 := by
      have hadd : (∑ m1 ∈ Finset.range (n + 1), (B - m3 - m2 - m1 + 1)) +
          ∑ m1 ∈ Finset.range (n + 1), m1 = (n + 1) * (B - m3 - m2 + 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ m1 ∈ Finset.range (n + 1), (B - m3 - m2 - m1 + 1 + m1)
            = ∑ _ ∈ Finset.range (n + 1), (B - m3 - m2 + 1) :=
              Finset.sum_congr rfl fun m1 hm1 => by have := Finset.mem_range.mp hm1; omega
          _ = (n + 1) * (B - m3 - m2 + 1) := by simp
      omega
    have hs1 := sum_range_id_two (n + 1)
    have hsub1 : n + 1 - 1 = n := by omega
    rw [hsub1] at hs1
    have hle_sum : ∑ m1 ∈ Finset.range (n + 1), m1 ≤ (n + 1) * (B - m3 - m2 + 1) := by
      have : 2 * ∑ m1 ∈ Finset.range (n + 1), m1 = (n + 1) * n := hs1
      have : (n + 1) * n ≤ 2 * ((n + 1) * (B - m3 - m2 + 1)) := by nlinarith
      omega
    have h2sub : 2 * ((n + 1) * (B - m3 - m2 + 1) - ∑ m1 ∈ Finset.range (n + 1), m1) =
        2 * ((n + 1) * (B - m3 - m2 + 1)) - 2 * ∑ m1 ∈ Finset.range (n + 1), m1 := by omega
    rw [hsum, h2sub, hs1]
    have heq : 2 * (B - m3 - m2 + 1) - n = 2 * B - J + 2 + m3 := by omega
    have hmul : 2 * ((n + 1) * (B - m3 - m2 + 1)) - (n + 1) * n = (n + 1) * (2 * (B - m3 - m2 + 1) - n) := by
      have h1 : n ≤ 2 * (B - m3 - m2 + 1) := by omega
      zify [h1, show (n + 1) * n ≤ 2 * ((n + 1) * (B - m3 - m2 + 1)) by nlinarith]; ring
    rw [hmul, heq]
  rw [Finset.mul_sum]
  calc ∑ m2 ∈ Finset.range (r / 2 + 1), 2 * ∑ m1 ∈ Finset.range (r - 2 * m2 + 1), (B - m3 - m2 - m1 + 1)
      = ∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1) * (2 * B - J + 2 + m3) :=
        Finset.sum_congr rfl fun m2 hm2 => hinner m2 (by have := Finset.mem_range.mp hm2; omega)
    _ = (∑ m2 ∈ Finset.range (r / 2 + 1), (r - 2 * m2 + 1)) * (2 * B - J + 2 + m3) := (Finset.sum_mul ..).symm
    _ = (r / 2 + 1) * (r + 1 - r / 2) * (2 * B - J + 2 + m3) := by
        congr 1
        set m := r / 2
        have hsum2 : (∑ m2 ∈ Finset.range (m + 1), (r - 2 * m2 + 1)) +
            2 * ∑ m2 ∈ Finset.range (m + 1), m2 = (m + 1) * (r + 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc ∑ m2 ∈ Finset.range (m + 1), (r - 2 * m2 + 1 + 2 * m2)
              = ∑ _ ∈ Finset.range (m + 1), (r + 1) :=
                Finset.sum_congr rfl fun m2 hm2 => by have := Finset.mem_range.mp hm2; omega
            _ = (m + 1) * (r + 1) := by simp
        have hs1 := sum_range_id_two (m + 1)
        have hsub1 : m + 1 - 1 = m := by omega
        rw [hsub1] at hs1
        have h2 : (m + 1) * (r + 1 - m) + (m + 1) * m = (m + 1) * (r + 1) := by
          rw [← mul_add, Nat.sub_add_cancel (by omega : m ≤ r + 1)]
        omega

/-- Exact parity sum identity (`2 * ∑_{q < N} fiber(2q+p) = box4CardParity B J E p`). -/
private theorem sum_parity_eq_box4CardParity {B J E p : ℕ} (hJB : J ≤ B) (hE : 3 * E ≤ J) (hp : p ≤ 1) :
    (∑ m3 ∈ (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = p),
      ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3)) =
    box4CardParity B J E p := by
  unfold box4CardParity
  split_ifs with hlt
  · refine Finset.sum_eq_zero fun m3 hm3 => ?_
    have hf := Finset.mem_filter.mp hm3; have hr := Finset.mem_range.mp hf.1; omega
  · push_neg at hlt
    set N := (E - p) / 2 + 1
    set r0 := J - 3 * p
    set m0 := r0 / 2
    set A1 := m0 + 1
    set A2 := r0 + 1 - m0
    set C0 := 2 * B - J + 2 + p
    have hbij : ∑ m3 ∈ (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = p),
          ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3) =
        ∑ q ∈ Finset.range N, (A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q) := by
      refine Finset.sum_nbij (fun m3 => (m3 - p) / 2)
        (fun m3 hm3 => by
          have hf := Finset.mem_filter.mp hm3; have hr := Finset.mem_range.mp hf.1
          rw [Finset.mem_range]; omega)
        (fun a ha b hb h => by
          have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
          dsimp only at h; omega)
        (fun q hq => by
          have hq' := Finset.mem_range.mp hq
          refine ⟨2 * q + p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩)
        (fun m3 hm3 => by
          have hf := Finset.mem_filter.mp hm3; have hr := Finset.mem_range.mp hf.1
          set q := (m3 - p) / 2
          have hm3_eq : m3 = 2 * q + p := by omega
          have h1 : (J - 3 * m3) / 2 + 1 = A1 - 3 * q := by omega
          have h2 : (J - 3 * m3) + 1 - (J - 3 * m3) / 2 = A2 - 3 * q := by omega
          have h3 : 2 * B - J + 2 + m3 = C0 + 2 * q := by omega
          rw [h1, h2, h3])
    rw [hbij]
    have htermZ (q : ℕ) (hq : q ∈ Finset.range N) :
        (((A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q) : ℕ) : ℤ) =
          ((A1 * A2 * C0 : ℕ) : ℤ) + ((2 * A1 * A2 : ℕ) : ℤ) * (q : ℤ) +
          ((9 * C0 : ℕ) : ℤ) * ((q ^ 2 : ℕ) : ℤ) + ((18 : ℕ) : ℤ) * ((q ^ 3 : ℕ) : ℤ) -
          (((3 * (A1 + A2) * C0 : ℕ) : ℤ) * (q : ℤ) + ((6 * (A1 + A2) : ℕ) : ℤ) * ((q ^ 2 : ℕ) : ℤ)) := by
      have hq' := Finset.mem_range.mp hq
      have h3q1 : 3 * q ≤ A1 := by omega
      have h3q2 : 3 * q ≤ A2 := by omega
      push_cast [Nat.cast_sub h3q1, Nat.cast_sub h3q2]; ring
    have hsumZ : ((∑ q ∈ Finset.range N, (A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q) : ℕ) : ℤ) =
        ((A1 * A2 * C0 * N + 2 * A1 * A2 * (N * (N - 1) / 2) +
          9 * C0 * (N * (N - 1) * (2 * N - 1) / 6) + 18 * ((N * (N - 1) / 2) * (N * (N - 1) / 2)) : ℕ) : ℤ) -
        ((3 * (A1 + A2) * C0 * (N * (N - 1) / 2) + 6 * (A1 + A2) * (N * (N - 1) * (2 * N - 1) / 6) : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl htermZ, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_range_id_div, sum_range_sq_div, sum_range_cube_div]
      push_cast; ring
    have hsumN : (∑ q ∈ Finset.range N, (A1 - 3 * q) * (A2 - 3 * q) * (C0 + 2 * q)) +
        (3 * (A1 + A2) * C0 * (N * (N - 1) / 2) + 6 * (A1 + A2) * (N * (N - 1) * (2 * N - 1) / 6)) =
        A1 * A2 * C0 * N + 2 * A1 * A2 * (N * (N - 1) / 2) +
          9 * C0 * (N * (N - 1) * (2 * N - 1) / 6) + 18 * ((N * (N - 1) / 2) * (N * (N - 1) / 2)) :=
      Int.ofNat.inj (by
        have h1 := eq_add_of_sub_eq hsumZ.symm
        simpa [Nat.cast_add] using h1.symm)
    exact Nat.eq_sub_of_add_eq hsumN

theorem mem_box4Finset_iff {B J T : ℕ} {m : K1_13_2_2.JetExp} :
    m ∈ box4Finset B J T ↔ m 0 + m 1 + m 2 + m 3 ≤ B ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ J ∧ m 3 ≤ T := by
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    rcases x with ⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp [Finsupp.add_apply, Finsupp.single_apply]
    omega
  · rintro ⟨hb, hj, ht⟩
    refine mem_box4Finset_of_mem_support ⟨?_, ?_, ht⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; exact hb
    · rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega

/-- **Exact `O(1)` Box Cardinality (`card_box4Finset_eq_box4CardExact`):**
    For any `J ≤ B`, `(box4Finset B J T).card = box4CardExact B J T`! -/
theorem card_box4Finset_eq_box4CardExact {B J T : ℕ} (hJB : J ≤ B) :
    (box4Finset B J T).card = box4CardExact B J T := by
  classical
  set E := min T (J / 3)
  have hE3 : 3 * E ≤ J := by omega
  let S3 := (Finset.range (E + 1)).sigma fun m3 =>
    (Finset.range ((J - 3 * m3) / 2 + 1)).sigma fun m2 =>
      (Finset.range (J - 3 * m3 - 2 * m2 + 1)).sigma fun m1 =>
        Finset.range (B - m3 - m2 - m1 + 1)
  have hcard_eq : (box4Finset B J T).card = S3.card := by
    refine Finset.card_nbij (fun m => ⟨m 3, ⟨m 2, ⟨m 1, m 0⟩⟩⟩)
      (fun m hm => by
        have h := mem_box4Finset_iff.mp hm
        simp only [Finset.mem_coe, S3, Finset.mem_sigma, Finset.mem_range]
        exact ⟨by omega, by omega, by omega, by omega⟩)
      (fun a _ b _ h => by
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        ext i; fin_cases i
        · exact h.2.2.2
        · exact h.2.2.1
        · exact h.2.1
        · exact h.1)
      (fun x hx => by
        rcases x with ⟨m3, ⟨m2, ⟨m1, m0⟩⟩⟩
        simp only [Finset.mem_coe, S3, Finset.mem_sigma, Finset.mem_range] at hx
        let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m0, m1, m2, m3]
        have hu0 : u 0 = m0 := rfl
        have hu1 : u 1 = m1 := rfl
        have hu2 : u 2 = m2 := rfl
        have hu3 : u 3 = m3 := rfl
        refine ⟨u, mem_box4Finset_iff.mpr ⟨by omega, by omega, by omega⟩, by simp [hu0, hu1, hu2, hu3]⟩)
  have hS3 : S3.card = ∑ m3 ∈ Finset.range (E + 1),
      ∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
        ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1) := by
    simp only [S3, Finset.card_sigma, Finset.card_range]
  have h2 : 2 * (box4Finset B J T).card = box4CardParity B J E 0 + box4CardParity B J E 1 := by
    rw [hcard_eq, hS3, Finset.mul_sum]
    have hrew : ∑ m3 ∈ Finset.range (E + 1),
          2 * ∑ m2 ∈ Finset.range ((J - 3 * m3) / 2 + 1),
            ∑ m1 ∈ Finset.range (J - 3 * m3 - 2 * m2 + 1), (B - m3 - m2 - m1 + 1) =
        ∑ m3 ∈ Finset.range (E + 1),
          ((J - 3 * m3) / 2 + 1) * ((J - 3 * m3) + 1 - (J - 3 * m3) / 2) * (2 * B - J + 2 + m3) :=
      Finset.sum_congr rfl fun m3 hm3 => fiber_exact_two hJB (by have := Finset.mem_range.mp hm3; omega)
    rw [hrew]
    have hpart : Finset.range (E + 1) =
        (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 0) ∪
        (Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 1) := by
      ext m3; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
    have hdisj : Disjoint ((Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 0))
        ((Finset.range (E + 1)).filter (fun m3 => m3 % 2 = 1)) :=
      Finset.disjoint_left.mpr fun m3 h1 h2 => by simp only [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj,
      sum_parity_eq_box4CardParity hJB hE3 (by decide),
      sum_parity_eq_box4CardParity hJB hE3 le_rfl]
  unfold box4CardExact; change (box4Finset B J T).card = (box4CardParity B J E 0 + box4CardParity B J E 1) / 2
  omega

/-- **100%-Sound Single-Rectangle `linWeight` Grassmann Bound (`finrank_sub_le_box4_rect`):**
    If `V ≤ MvPolynomial.restrictSupport GenericField (cols : Set K1_13_2_2.JetExp)` has no nonzero element
    with `W_b * b + W_j * j + W_t * t < L`, and `box4Finset b0 j0 t0 ⊆ cols` with `j0 ≤ b0` and
    `W_b * b0 + W_j * j0 + W_t * t0 < L`, then `finrank V ≤ cols.card - box4CardExact b0 j0 t0`! -/
theorem finrank_sub_le_box4_rect {cols : Finset K1_13_2_2.JetExp}
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set K1_13_2_2.JetExp))
    {W_b W_j W_t L b0 j0 t0 : ℕ} (hj0b0 : j0 ≤ b0)
    (hsub : box4Finset b0 j0 t0 ⊆ cols)
    (hrect : W_b * b0 + W_j * j0 + W_t * t0 < L)
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V →
      L ≤ Koala6978.Jet4.Subcase2bCore.linWeight W_b W_j W_t (shape4 f)) :
    Module.finrank GenericField ↥V ≤ cols.card - box4CardExact b0 j0 t0 := by
  classical
  let B0 := MvPolynomial.restrictSupport GenericField (cols : Set K1_13_2_2.JetExp)
  let B2 := MvPolynomial.restrictSupport GenericField (box4Finset b0 j0 t0 : Set K1_13_2_2.JetExp)
  haveI : Module.Finite GenericField B0 := MvPolynomial.restrictSupport_finite cols.finite_toSet
  have hB2_le : B2 ≤ B0 := MvPolynomial.restrictSupport_mono _ (Finset.coe_subset.mpr hsub)
  have hdisj : V ⊓ B2 = ⊥ := by
    rw [eq_bot_iff]; intro f ⟨hfV, hfB2⟩; by_contra hf0
    have hLf := hno_small f hf0 hfV
    change f ∈ MvPolynomial.restrictSupport GenericField (box4Finset b0 j0 t0 : Set K1_13_2_2.JetExp) at hfB2
    rw [MvPolynomial.mem_restrictSupport_iff] at hfB2
    have hfb : (shape4 f).b ≤ b0 := by
      simp only [shape4, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := mem_box4Finset_iff.mp (Finset.mem_coe.mp (hfB2 hm))
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hfj : (shape4 f).j ≤ j0 := by
      simp only [shape4, MvPolynomial.weightedTotalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := mem_box4Finset_iff.mp (Finset.mem_coe.mp (hfB2 hm))
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
    have hft : (shape4 f).t ≤ t0 := by
      simp only [shape4, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      exact (mem_box4Finset_iff.mp (Finset.mem_coe.mp (hfB2 hm))).2.2
    unfold Koala6978.Jet4.Subcase2bCore.linWeight at hLf
    have hmul : W_b * (shape4 f).b + W_j * (shape4 f).j + W_t * (shape4 f).t ≤
        W_b * b0 + W_j * j0 + W_t * t0 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hfb) (Nat.mul_le_mul_left _ hfj))
        (Nat.mul_le_mul_left _ hft)
    omega
  have hgr := grassmann_inf_finrank (B₀ := B0) (W := V) (B₂ := B2) hV_le hB2_le
  rw [hdisj, finrank_bot, add_zero, MvPolynomial.finrank_restrictSupport_finset,
    MvPolynomial.finrank_restrictSupport_finset, card_box4Finset_eq_box4CardExact hj0b0] at hgr
  exact Nat.le_sub_of_add_le hgr

/-! ### Section 6: Singular Non-Invariant `separant^[k] f` Bound (`sing_ni_k_step_77`, `sing_ni_k_bound_77`) -/

private theorem shape_iter_separant_t_eq {f : Row 4} {t1 : ℕ}
    (hft : (shape f).t ≤ t1) (ht_lt : t1 < K1.p) :
    ∀ n, n < (shape f).t → (shape (separant^[n] f)).t = (shape f).t - n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ m ih =>
    intro hm_lt
    rw [Function.iterate_succ_apply']
    have hm_eq := ih (by omega)
    have hmt : 1 ≤ (shape (separant^[m] f)).t := by omega
    have hltp : (shape (separant^[m] f)).t < K1.p := by omega
    have hle := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape (separant^[m] f)) (shape (separant^[m] f)))).2.2
    have hge : (shape (separant^[m] f)).t - 1 ≤ (shape (separant (separant^[m] f))).t := by
      set gm := separant^[m] f
      set d := (shape gm).t
      have hne0 : gm ≠ 0 := by intro h0; dsimp only [d] at hmt; rw [h0] at hmt; simp [shape] at hmt
      have hsup : gm.degreeOf 3 = d := rfl
      rw [MvPolynomial.degreeOf_eq_sup] at hsup
      obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup gm.support (MvPolynomial.support_nonempty.mpr hne0) (fun s => s 3)
      have hu3 : u 3 = d := hmax.symm.trans hsup
      let u' : Fin 4 →₀ ℕ := u - Finsupp.single (3 : Fin 4) 1
      have hu_add : u' + Finsupp.single (3 : Fin 4) 1 = u := by
        ext i; fin_cases i <;> simp [u', Finsupp.tsub_apply] <;> omega
      have hmem_s : u' ∈ (separant gm).support := by
        rw [MvPolynomial.mem_support_iff]; change (MvPolynomial.pderiv 3 gm).coeff u' ≠ 0
        rw [MvPolynomial.coeff_pderiv, hu_add]
        have hu'3 : u' 3 + 1 = d := by simp [u']; omega
        have hcast_d : ((u' 3 : Polynomial Geom) + 1) = ((d : ℕ) : Polynomial Geom) := by
          rw [← hu'3]; push_cast; rfl
        rw [hcast_d]
        have hne_d : ((d : ℕ) : Polynomial Geom) ≠ 0 := by
          have hdK : (d : K) ≠ 0 := fun h0 =>
            Nat.not_dvd_of_pos_of_lt (by omega) hltp ((CharP.cast_eq_zero_iff K K1.p d).mp h0)
          have h1 : (d : Geom) ≠ 0 := fun h0 => hdK (K1_13.embed.injective (by rw [map_natCast, map_zero]; exact h0))
          intro h0; apply h1
          have hc := congrArg (fun p : Polynomial Geom => p.coeff 0) h0
          simpa [Polynomial.C_eq_natCast] using hc
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu) hne_d
      have hle_deg : u' 3 ≤ (shape (separant gm)).t := by
        change u' 3 ≤ (separant gm).degreeOf 3; rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hmem_s
      have : u' 3 = d - 1 := by simp [u']; omega
      omega
    change (shape (separant (separant^[m] f))).t ≤ (shape (separant^[m] f)).t - 1 at hle; omega

/-- Single-`k` singular non-invariant mark bound via `bkk_4cut_gen_5D_bvp_swap` against any irreducible `Q₁`
    (such as `f` itself, or an irreducible factor of `Q_anchor66`!). -/
theorem sing_ni_k_step_77 {w_msg : I → K} {Γ Γ_k : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_k ⊆ Γ)
    {f : Row 4} {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht_lt : t1 < K1.p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (shape f).t)
    (Q₁ : Row 4) (hQ₁ : Irreducible Q₁) (hQ₁t : 0 < (shape Q₁).t) (hndvd : ¬ Q₁ ∣ separant^[k] f)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hprod_lt_p : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * q₁.b < K1.p)
    (hQ₁on : ∀ γ ∈ Γ_k, atJet Q₁ (extend (s γ)) = 0)
    (hon : ∀ γ ∈ Γ_k, atJet (separant^[k] f) (extend (s γ)) = 0)
    (hsep_ne : ∀ γ ∈ Γ_k, atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0)
    (hnot_inv : ∀ γ ∈ Γ_k, ∀ W ∈ (intersectionIdeal (separant^[k] f) Q₁).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) → ¬ Invariant (separant^[k] f) W) :
    let bk := max 1 (b1 - k)
    let jk := max 3 (j1 - 3 * k)
    let tk := t1 - k
    let pbk := max bk jk
    let bfk := max pbk (max (jk + 1) 5)
    let jfk := max jk 4
    let c0k : BJHCap := (bfk, jfk, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2k : BJHCap := (max bfk (jfk + 1), jfk + 1, 1)
    let c3pk : BJHCap := (max (bfk - 1) 4, max (jfk - 2) 4, 0)
    let c4bk : BJHCap := bjhLiftedCap ⟨pbk, jk, tk⟩ 133437
    Γ_k.card ≤ bvpTerm c0k c1 c2k c1 c4bk 1 + bvpTerm c0k c1 c2k c3pk c4bk 1 := by
  classical
  dsimp only
  let g := separant^[k] f
  have hgt : 1 ≤ (shape g).t := by
    have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; dsimp only [g]; omega
  have hg0 : g ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
  let bk := max 1 (b1 - k); let jk := max 3 (j1 - 3 * k); let tk := t1 - k
  let pbk := max bk jk
  let p_g : Shape := ⟨pbk, jk, tk⟩
  have hp_g : K1_13_7_1.Chamber p_g := ⟨by dsimp only [p_g, pbk, bk, jk]; omega, by dsimp only [p_g, jk, tk]; omega⟩
  have hpt_g : 1 ≤ p_g.t := by have := hf_box.2.2; dsimp only [p_g, tk]; dsimp only at this; omega
  have hg_box : InBox (shape g) p_g := by
    have h1 := shape_iter_separant_le hf_box k
    exact ⟨h1.1.trans (by dsimp only [p_g, pbk, bk]; omega), h1.2.1.trans (by dsimp only [p_g, jk]; omega), h1.2.2⟩
  let S_keep := (intersectionIdeal g Q₁).minimalPrimesFinset.filter fun W =>
    ¬ ∃ γ ∈ Γ_k, W ≤ markIdeal (extend (s γ))
  have hm_k : Messages6977 w_msg Γ_k s := hm.mono hsub
  have hnot_keep : ∀ γ ∈ Γ_k, ∀ W ∈ S_keep, ¬ (W ≤ markIdeal (extend (s γ))) := fun γ hγ W hW hWM =>
    (Finset.mem_filter.mp hW).2 ⟨γ, hγ, hWM⟩
  exact bkk_4cut_gen_5D_bvp_swap hm_k g hg0 hp_g hpt_g hg_box hon Q₁ hQ₁ hQ₁t hndvd
    hq₁_pos hq₁_ch hQ₁_box hQ₁on hprod_lt_p S_keep hnot_keep
    (fun W hW _ hhit => by
      obtain ⟨γ₀, hγ₀, hWM₀⟩ := hhit
      refine ⟨fun hsepW => hsep_ne γ₀ hγ₀ (K1_13_6_1.mem_markIdeal.mp (hWM₀ hsepW)),
        hnot_inv γ₀ hγ₀ W hW hWM₀,
        fun γ hγ _ => hsep_ne γ hγ⟩)

/-- **Full Singular Non-Invariant Bound (`sing_ni_k_bound_77`):**
    Sums `sing_ni_k_step_77` over `k ∈ Icc 1 (t1 - 1)` against `Q₁ = f`, matching `singNiKCost`! -/
theorem sing_ni_k_bound_77 {w_msg : I → K} {Γ Γ_ni : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht1 : 1 ≤ (shape f).t) (ht_lt : t1 < K1.p)
    (hprod_lt_p : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p)
    (hon : ∀ γ ∈ Γ_ni, atJet f (extend (s γ)) = 0)
    (hcov : ∀ γ ∈ Γ_ni, ∃ k, 1 ≤ k ∧ k < (shape f).t ∧
      atJet (separant^[k] f) (extend (s γ)) = 0 ∧
      atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
      ∀ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) → ¬ Invariant (separant^[k] f) W) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_ni.card ≤ singNiKCost b1 j1 t1 c0 := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  rw [singNiKCost_eq_sum]
  let Γ_k (k : ℕ) : Finset K := Γ_ni.filter fun γ =>
    k < (shape f).t ∧
    atJet (separant^[k] f) (extend (s γ)) = 0 ∧
    atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
    ∀ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) → ¬ Invariant (separant^[k] f) W
  have hcov_u : Γ_ni ⊆ (Finset.Icc 1 (t1 - 1)).biUnion Γ_k := fun γ hγ => by
    obtain ⟨k, hk1, hk_lt, h1, h2, h3⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by have := hf_box.2.2; dsimp only at this; omega⟩,
      Finset.mem_filter.mpr ⟨hγ, hk_lt, h1, h2, h3⟩⟩
  refine ((Finset.card_le_card hcov_u).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  by_cases hk_lt : k < (shape f).t
  · have hndvd : ¬ f ∣ separant^[k] f := by
      intro ⟨R, hR⟩
      have hgt : 1 ≤ (shape (separant^[k] f)).t := by
        have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; omega
      have hg0 : separant^[k] f ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
      have hR0 : R ≠ 0 := fun h0 => hg0 (by rw [hR, h0, mul_zero])
      have hdm := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
      rw [← hR] at hdm
      have ht_eq := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt
      change (shape (separant^[k] f)).t = (shape f).t + R.degreeOf 3 at hdm
      omega
    have hq_box : InBox (shape f) ⟨bf, jf, t1⟩ := ⟨hf_box.1.trans (by dsimp only [bf, pb]; omega),
      hf_box.2.1.trans (by dsimp only [jf]; omega), hf_box.2.2⟩
    have hprod_k : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * bf < K1.p := by
      have hle : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) ≤ pb := by
        have hj3 : 3 ≤ j1 := by
          have h3 := Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j (toGen f)
          have ht_eq : (shape4 (toGen f)).t = (shape f).t := MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
          have hj_eq : (shape4 (toGen f)).j = (shape f).j := by
            have hsupp : (toGen f).support = f.support :=
              MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
            simp only [shape4, shape, MvPolynomial.weightedTotalDegree, K1_13.indexDegree, hsupp]
            refine Finset.sup_congr rfl fun m _ => ?_
            change (Finsupp.weight (fun i : Fin 4 => i.val) m : ℕ) = m.sum (fun i c => i.val * c)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_comm]
          have hjb := hf_box.2.1; dsimp only at hjb; omega
        dsimp only [pb]; omega
      exact (Nat.mul_le_mul_right bf hle).trans_lt hprod_lt_p
    exact sing_ni_k_step_77 hm ((Finset.filter_subset _ _).trans hsub) hf_box h3t ht_lt hk1 hk_lt
      f hf ht1 hndvd (q₁ := ⟨bf, jf, t1⟩) ⟨by dsimp only [bf]; omega, by dsimp only [jf]; omega⟩
      (by dsimp only [bf, jf, pb]; omega) hq_box hprod_k
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.2)
  · have hemp : Γ_k k = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => hk_lt (Finset.mem_filter.mp hγ).2.1
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- Existential-cover single-`k` singular non-invariant mark bound via `bkk_4cut_gen_5D_bvp_swap_cov`. -/
theorem sing_ni_k_step_77_cov {w_msg : I → K} {Γ Γ_k : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_k ⊆ Γ)
    {f : Row 4} {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht_lt : t1 < K1.p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (shape f).t)
    (Q₁ : Row 4) (hQ₁ : Irreducible Q₁) (hQ₁t : 0 < (shape Q₁).t) (hndvd : ¬ Q₁ ∣ separant^[k] f)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hprod_lt_p : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * q₁.b < K1.p)
    (hQ₁on : ∀ γ ∈ Γ_k, atJet Q₁ (extend (s γ)) = 0)
    (hon : ∀ γ ∈ Γ_k, atJet (separant^[k] f) (extend (s γ)) = 0)
    (hsep_ne : ∀ γ ∈ Γ_k, atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0)
    (hcov_ni : ∀ γ ∈ Γ_k, ∃ W ∈ (intersectionIdeal (separant^[k] f) Q₁).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] f) W) :
    let bk := max 1 (b1 - k)
    let jk := max 3 (j1 - 3 * k)
    let tk := t1 - k
    let pbk := max bk jk
    let bfk := max pbk (max (jk + 1) 5)
    let jfk := max jk 4
    let c0k : BJHCap := (bfk, jfk, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2k : BJHCap := (max bfk (jfk + 1), jfk + 1, 1)
    let c3pk : BJHCap := (max (bfk - 1) 4, max (jfk - 2) 4, 0)
    let c4bk : BJHCap := bjhLiftedCap ⟨pbk, jk, tk⟩ 133437
    Γ_k.card ≤ bvpTerm c0k c1 c2k c1 c4bk 1 + bvpTerm c0k c1 c2k c3pk c4bk 1 := by
  classical
  dsimp only
  let g := separant^[k] f
  have hgt : 1 ≤ (shape g).t := by
    have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; dsimp only [g]; omega
  have hg0 : g ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
  let bk := max 1 (b1 - k); let jk := max 3 (j1 - 3 * k); let tk := t1 - k
  let pbk := max bk jk
  let p_g : Shape := ⟨pbk, jk, tk⟩
  have hp_g : K1_13_7_1.Chamber p_g := ⟨by dsimp only [p_g, pbk, bk, jk]; omega, by dsimp only [p_g, jk, tk]; omega⟩
  have hpt_g : 1 ≤ p_g.t := by have := hf_box.2.2; dsimp only [p_g, tk]; dsimp only at this; omega
  have hg_box : InBox (shape g) p_g := by
    have h1 := shape_iter_separant_le hf_box k
    exact ⟨h1.1.trans (by dsimp only [p_g, pbk, bk]; omega), h1.2.1.trans (by dsimp only [p_g, jk]; omega), h1.2.2⟩
  let S_keep := (intersectionIdeal g Q₁).minimalPrimesFinset.filter fun W => Invariant g W
  have hm_k : Messages6977 w_msg Γ_k s := hm.mono hsub
  exact Koala6978.Jet4.Subcase2b5D.bkk_4cut_gen_5D_bvp_swap_cov hm_k g hg0 hp_g hpt_g hg_box hon Q₁ hQ₁ hQ₁t hndvd
    hq₁_pos hq₁_ch hQ₁_box hQ₁on hprod_lt_p (w_min := 1) le_rfl S_keep
    (fun ZP hZ _ _ => by
      have hcomm : intersectionIdeal g Q₁ = intersectionIdeal Q₁ g := by
        unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
      have hmin : (intersectionIdeal Q₁ g).IsMinimalPrime ZP := hcomm ▸ Ideal.mem_minimalPrimesFinset.mp hZ
      have h1 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hQ₁ hQ₁t hndvd).1 ZP hmin).2.1
      simpa only [Nat.cast_one, hcomm] using h1)
    (fun γ hγ => by
      obtain ⟨W, hWm, hWM, hni⟩ := hcov_ni γ hγ
      exact ⟨W, hWm, fun hs => hni (Finset.mem_filter.mp hs).2, hWM⟩)
    (fun W hW hnot hhit => by
      obtain ⟨γ₀, hγ₀, hWM₀⟩ := hhit
      refine ⟨fun hsepW => hsep_ne γ₀ hγ₀ (K1_13_6_1.mem_markIdeal.mp (hWM₀ hsepW)),
        fun hinv => hnot (Finset.mem_filter.mpr ⟨hW, hinv⟩),
        fun γ hγ _ => hsep_ne γ hγ⟩)

/-- **Existential-Cover Full Singular Non-Invariant Bound (`sing_ni_k_bound_77_cov`):**
    Sums `sing_ni_k_step_77_cov` over `k ∈ Icc 1 (t1 - 1)` against `Q₁ = f`, matching `singNiKCost`! -/
theorem sing_ni_k_bound_77_cov {w_msg : I → K} {Γ Γ_ni : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni ⊆ Γ)
    {f : Row 4} (hf : Irreducible f) {b1 j1 t1 : ℕ}
    (hf_box : InBox (shape f) ⟨b1, j1, t1⟩) (h3t : 3 * t1 ≤ j1) (ht1 : 1 ≤ (shape f).t) (ht_lt : t1 < K1.p)
    (hprod_lt_p : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p)
    (hon : ∀ γ ∈ Γ_ni, atJet f (extend (s γ)) = 0)
    (hcov : ∀ γ ∈ Γ_ni, ∃ k, 1 ≤ k ∧ k < (shape f).t ∧
      atJet (separant^[k] f) (extend (s γ)) = 0 ∧
      atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
      ∃ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] f) W) :
    let pb := max b1 j1
    let bf := max pb (max (j1 + 1) 5)
    let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    Γ_ni.card ≤ singNiKCost b1 j1 t1 c0 := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  rw [singNiKCost_eq_sum]
  let Γ_k (k : ℕ) : Finset K := Γ_ni.filter fun γ =>
    k < (shape f).t ∧
    atJet (separant^[k] f) (extend (s γ)) = 0 ∧
    atJet (separant (separant^[k] f)) (extend (s γ)) ≠ 0 ∧
    ∃ W ∈ (intersectionIdeal (separant^[k] f) f).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] f) W
  have hcov_u : Γ_ni ⊆ (Finset.Icc 1 (t1 - 1)).biUnion Γ_k := fun γ hγ => by
    obtain ⟨k, hk1, hk_lt, h1, h2, h3⟩ := hcov γ hγ
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by have := hf_box.2.2; dsimp only at this; omega⟩,
      Finset.mem_filter.mpr ⟨hγ, hk_lt, h1, h2, h3⟩⟩
  refine ((Finset.card_le_card hcov_u).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk1 := (Finset.mem_Icc.mp hk).1
  by_cases hk_lt : k < (shape f).t
  · have hndvd : ¬ f ∣ separant^[k] f := by
      intro ⟨R, hR⟩
      have hgt : 1 ≤ (shape (separant^[k] f)).t := by
        have := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt; omega
      have hg0 : separant^[k] f ≠ 0 := fun h0 => by rw [h0] at hgt; simp [shape] at hgt
      have hR0 : R ≠ 0 := fun h0 => hg0 (by rw [hR, h0, mul_zero])
      have hdm := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.ne_zero hR0
      rw [← hR] at hdm
      have ht_eq := shape_iter_separant_t_eq hf_box.2.2 ht_lt k hk_lt
      change (shape (separant^[k] f)).t = (shape f).t + R.degreeOf 3 at hdm
      omega
    have hq_box : InBox (shape f) ⟨bf, jf, t1⟩ := ⟨hf_box.1.trans (by dsimp only [bf, pb]; omega),
      hf_box.2.1.trans (by dsimp only [jf]; omega), hf_box.2.2⟩
    have hprod_k : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) * bf < K1.p := by
      have hle : max (max 1 (b1 - k)) (max 3 (j1 - 3 * k)) ≤ pb := by
        have hj3 : 3 ≤ j1 := by
          have h3 := Koala6978.Jet4.Subcase2bSound.shape4_three_t_le_j (toGen f)
          have ht_eq : (shape4 (toGen f)).t = (shape f).t := MvPolynomial.degreeOf_map_of_injective (IsFractionRing.injective (Polynomial Geom) GenericField) f 3
          have hj_eq : (shape4 (toGen f)).j = (shape f).j := by
            have hsupp : (toGen f).support = f.support :=
              MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
            simp only [shape4, shape, MvPolynomial.weightedTotalDegree, K1_13.indexDegree, hsupp]
            refine Finset.sup_congr rfl fun m _ => ?_
            change (Finsupp.weight (fun i : Fin 4 => i.val) m : ℕ) = m.sum (fun i c => i.val * c)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_comm]
          have hjb := hf_box.2.1; dsimp only at hjb; omega
        dsimp only [pb]; omega
      exact (Nat.mul_le_mul_right bf hle).trans_lt hprod_lt_p
    exact sing_ni_k_step_77_cov hm ((Finset.filter_subset _ _).trans hsub) hf_box h3t ht_lt hk1 hk_lt
      f hf ht1 hndvd (q₁ := ⟨bf, jf, t1⟩) ⟨by dsimp only [bf]; omega, by dsimp only [jf]; omega⟩
      (by dsimp only [bf, jf, pb]; omega) hq_box hprod_k
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.2.2.2)
  · have hemp : Γ_k k = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => hk_lt (Finset.mem_filter.mp hγ).2.1
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-! ### Section 7: Zero-`TrueWeightLE F` Universal `10B` Integration & Continued-Marks Engine -/

private theorem one_le_affineDegree_of_dim_one (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
    (hd : K1_13_6_3.dimension P = 1) : (1 : ℚ) ≤ MvPolynomial.affineDegree P := by
  let H := MvPolynomial.affineHilbertPolynomial P
  change H.natDegree = 1 at hd
  have he (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x := by
    rw [Polynomial.eval_eq_sum_range, hd]; norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have h (j : ℕ) : H.eval ((n + j : ℕ) : ℚ) = MvPolynomial.affineHilbertFunction P (n + j) :=
    hn _ (Nat.le_add_right ..)
  have hdiff : H.coeff 1 = (MvPolynomial.affineHilbertFunction P (n + 1) : ℚ) -
      (MvPolynomial.affineHilbertFunction P (n + 0) : ℚ) := by
    rw [← h 0, ← h 1, he, he]; push_cast; ring
  have hdeg : MvPolynomial.affineDegree P = H.coeff 1 := by
    change (H.natDegree.factorial : ℚ) * H.leadingCoeff = H.coeff 1
    rw [Polynomial.leadingCoeff, hd]; norm_num
  let z : ℤ := (MvPolynomial.affineHilbertFunction P (n + 1) : ℤ) -
    (MvPolynomial.affineHilbertFunction P (n + 0) : ℤ)
  have hz : (z : ℚ) = MvPolynomial.affineDegree P := by
    rw [hdeg, hdiff]; push_cast [z]; rfl
  have hp : (0 : ℤ) < z := by
    have hpos : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact MvPolynomial.affineDegree_pos hP
    exact_mod_cast hpos
  rw [← hz]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)

private theorem one_le_affineDegree_of_dim_two (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
    (hd : K1_13_6_3.dimension P = 2) : (1 : ℚ) ≤ MvPolynomial.affineDegree P := by
  let H := MvPolynomial.affineHilbertPolynomial P
  change H.natDegree = 2 at hd
  have he (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2 := by
    rw [Polynomial.eval_eq_sum_range, hd]; norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial P
  have h (j : ℕ) : H.eval ((n + j : ℕ) : ℚ) = MvPolynomial.affineHilbertFunction P (n + j) :=
    hn _ (Nat.le_add_right ..)
  have hdiff : 2 * H.coeff 2 = (MvPolynomial.affineHilbertFunction P (n + 2) : ℚ) -
      2 * (MvPolynomial.affineHilbertFunction P (n + 1) : ℚ) +
      (MvPolynomial.affineHilbertFunction P (n + 0) : ℚ) := by
    rw [← h 0, ← h 1, ← h 2, he, he, he]; push_cast; ring
  have hdeg : MvPolynomial.affineDegree P = 2 * H.coeff 2 := by
    change (H.natDegree.factorial : ℚ) * H.leadingCoeff = 2 * H.coeff 2
    rw [Polynomial.leadingCoeff, hd]; norm_num
  let z : ℤ := (MvPolynomial.affineHilbertFunction P (n + 2) : ℤ) -
    2 * (MvPolynomial.affineHilbertFunction P (n + 1) : ℤ) +
    (MvPolynomial.affineHilbertFunction P (n + 0) : ℤ)
  have hz : (z : ℚ) = MvPolynomial.affineDegree P := by
    rw [hdeg, hdiff]; push_cast [z]; rfl
  have hp : (0 : ℤ) < z := by
    have hpos : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact MvPolynomial.affineDegree_pos hP
    exact_mod_cast hpos
  rw [← hz]; exact_mod_cast (show (1 : ℤ) ≤ z by omega)

/-- `TrueWeightLE` preservation under `lowerFlow` (`weight` drops by `1` on every term!). -/
theorem trueWeight_lowerFlow {q : Row 3} {D : ℕ} (hTW : K1_13.TrueWeightLE (liftLower q) D) :
    K1_13.TrueWeightLE (lowerFlow q) D := by
  let P := liftLower q
  have hCD : K1_13.TrueWeightLE (K1_13_6.coefficientDerivative P) D := by
    intro u hu
    have hcoeff : (K1_13_6.coefficientDerivative P).coeff u = (P.coeff u).derivative := by
      unfold K1_13_6.coefficientDerivative; rw [MvPolynomial.coeff_sum]
      by_cases hup : u ∈ P.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; rw [MvPolynomial.coeff_monomial, if_neg hbu]
        · intro h; exact (h hup).elim
      · rw [Finset.sum_eq_zero fun b hb => by rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = u) => hup (h ▸ hb))],
          MvPolynomial.notMem_support_iff.mp hup, Polynomial.derivative_zero]
    have hmemP : u ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
      intro h0; exact hu (by rw [h0, Polynomial.derivative_zero])
    have hle := hTW u hmemP
    rw [hcoeff]
    have hd : (P.coeff u).derivative.natDegree ≤ (P.coeff u).natDegree :=
      (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)
    exact (Nat.add_le_add_right hd _).trans hle
  have hterm (i : Fin 3) : K1_13.TrueWeightLE
      (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P) D := by
    intro u hu
    have hne := MvPolynomial.mem_support_iff.mp hu
    have hsi : i.succ ∈ u.support := by
      by_contra hnot
      apply hne
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.succ),
        MvPolynomial.coeff_mul_X', if_neg hnot, mul_zero]
    have hsi_le : Finsupp.single i.succ 1 ≤ u := by
      intro j; by_cases hj : j = i.succ
      · subst hj; rw [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsi)
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
    let v := u - Finsupp.single i.succ 1
    have hv_add : v + Finsupp.single i.succ 1 = u := tsub_add_cancel_of_le hsi_le
    have hcoeff : (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P).coeff u =
        Polynomial.C ((i.val + 1 : ℕ) : Geom) *
          (P.coeff (v + Finsupp.single i.castSucc 1) * ((v i.castSucc + 1 : ℕ) : Polynomial Geom)) := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.succ),
        MvPolynomial.coeff_mul_X', if_pos hsi, MvPolynomial.coeff_pderiv]; simp [v]
    have hmemP : v + Finsupp.single i.castSucc 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
      intro h0; exact hu (by rw [h0, zero_mul, mul_zero])
    have hle := hTW (v + Finsupp.single i.castSucc 1) hmemP
    have hdeg : ((MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P).coeff u).natDegree ≤
        (P.coeff (v + Finsupp.single i.castSucc 1)).natDegree := by
      rw [hcoeff]
      calc (Polynomial.C ((i.val + 1 : ℕ) : Geom) *
            (P.coeff (v + Finsupp.single i.castSucc 1) * ((v i.castSucc + 1 : ℕ) : Polynomial Geom))).natDegree
          ≤ (Polynomial.C ((i.val + 1 : ℕ) : Geom)).natDegree +
            ((P.coeff (v + Finsupp.single i.castSucc 1)).natDegree +
              (((v i.castSucc + 1 : ℕ) : Polynomial Geom)).natDegree) :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_mul_le _)
        _ ≤ 0 + ((P.coeff (v + Finsupp.single i.castSucc 1)).natDegree + 0) := by
            gcongr
            · rw [Polynomial.natDegree_C]
            · rw [← Polynomial.C_eq_natCast]; rw [Polynomial.natDegree_C]
        _ = _ := by omega
    have hsum : u.sum (fun j a => (133671 - j.val) * a) ≤
        (v + Finsupp.single i.castSucc 1).sum (fun j a => (133671 - j.val) * a) := by
      rw [← hv_add, Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have hi : i.val < 3 := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    exact (Nat.add_le_add hdeg hsum).trans hle
  have hadd_tw {A B : Row 4} (hA : K1_13.TrueWeightLE A D) (hB : K1_13.TrueWeightLE B D) :
      K1_13.TrueWeightLE (A + B) D := fun u hu => by
    have hd : ((A + B).coeff u).natDegree ≤ max (A.coeff u).natDegree (B.coeff u).natDegree := by
      rw [MvPolynomial.coeff_add]; exact Polynomial.natDegree_add_le _ _
    rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with h1 | h2
    · by_cases h2' : u ∈ B.support
      · have := hA u h1; have := hB u h2'; omega
      · rw [MvPolynomial.notMem_support_iff.mp h2', Polynomial.natDegree_zero] at hd
        have := hA u h1; omega
    · by_cases h1' : u ∈ A.support
      · have := hA u h1'; have := hB u h2; omega
      · rw [MvPolynomial.notMem_support_iff.mp h1', Polynomial.natDegree_zero] at hd
        have := hB u h2; omega
  have hsum_tw : K1_13.TrueWeightLE (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
      MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc P) D := by
    rw [Fin.sum_univ_three]
    exact hadd_tw (hadd_tw (hterm 0) (hterm 1)) (hterm 2)
  exact hadd_tw hCD hsum_tw

/-- **Universal `2B` `TrueWeightLE` Witness on Any `F`-Invariant Prime (`exists_tw_witness_of_inv`):**
    Given ANY `F`-invariant prime `P` (`toGeneric F ∈ P`, `toGeneric (separant F) ∉ P`) containing an
    irreducible `q_a` with `TrueWeightLE q_a 2000000000`, EITHER `P` hits `≤ 1` mark in `Γ`, OR there
    exists `H : Row 4` with `TrueWeightLE H 2000000000`, `toGeneric H ∈ P`, `toGeneric (separant H) ∉ P`!
    Requires ZERO `TrueWeightLE F`! -/
theorem exists_tw_witness_of_inv {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s)
    {F q_a : Row 4} {b_a j_a t_a : ℕ}
    (hqa_irr : Irreducible q_a) (hqa_box : InBox (shape q_a) ⟨b_a, j_a, t_a⟩)
    (hqa_t : 1 ≤ (shape q_a).t) (hqa_tlt : t_a < K1.p) (hqa_jlt : j_a < K1.p)
    (hqa_j4 : ¬ (j_a = 3 ∧ t_a = 1))
    (hqa_tw : K1_13.TrueWeightLE q_a 2000000000)
    (P : Ideal GeoJets) (hPp : P.IsPrime)
    (hhit : ∃ γ₀ ∈ Γ, P ≤ markIdeal (extend (s γ₀)))
    (hqaP : toGeneric q_a ∈ P)
    (hFP : toGeneric F ∈ P) (hsepFP : toGeneric (separant F) ∉ P) (hinvP : Invariant F P) :
    (∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, P ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
    (∃ H : Row 4, K1_13.TrueWeightLE H 2000000000 ∧ toGeneric H ∈ P ∧ toGeneric (separant H) ∉ P) := by
  by_cases hsep_qa : toGeneric (separant q_a) ∈ P
  · rcases sing_prime_dichotomy hm hqa_irr hqa_box hqa_t hqa_tlt hqa_jlt hqa_j4 P hPp hhit hqaP hsep_qa with
      huniq | ⟨_, k, _, _, hskP, hsk1_not⟩ | ⟨_, q_C, _, _, hqCP, hsep_lf_not, htw_qC⟩
    · exact Or.inl huniq
    · exact Or.inr ⟨separant^[k] q_a, trueWeight_iter_separant hqa_tw k, hskP, hsk1_not⟩
    · right; refine ⟨lowerFlow q_C, trueWeight_lowerFlow (htw_qC 2000000000 hqa_tw), ?_, hsep_lf_not⟩
      have hfn := hinvP (liftLower q_C) hqCP
      have hsep_lift : separant (liftLower q_C) = 0 := by
        unfold separant; rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
        intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
        exact Fin.castSucc_ne_last i hi
      have hfn_eq : K1_13_6.flowNumerator F (liftLower q_C) = separant F * lowerFlow q_C := by
        unfold K1_13_6.flowNumerator; rw [hsep_lift, mul_zero, sub_zero]; rfl
      rw [hfn_eq] at hfn
      have hfn' : toGeneric (separant F) * toGeneric (lowerFlow q_C) ∈ P := by
        unfold toGeneric at hfn ⊢; rwa [map_mul] at hfn
      exact (hPp.mem_or_mem hfn').resolve_left hsepFP
  · exact Or.inr ⟨q_a, hqa_tw, hqaP, hsep_qa⟩

/-! ### Section 6.5: Symbolic-Power-3 (`TrueWeightLE ≤ 5,000,000,000 < 3p`) Trajectory Vanishing & Integration -/

private theorem natCast_ne_zero_sym3 {F : Type} [Field F] [Algebra Geom F]
    {n : ℕ} (hn : 0 < n) (hp : n < K1.p) : (n : F) ≠ 0 := by
  intro h
  have hf := K1_13_6_3_2.factorial_ne_zero (algebraMap Geom F) hp
  cases n with
  | zero => omega
  | succ n => exact hf (by rw [Nat.factorial_succ, Nat.cast_mul, h, zero_mul])

private def horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) : Subsemiring (Polynomial F) where
  carrier := {P | ∀ n, D (P.coeff n) = P.derivative.coeff n}
  zero_mem' n := by simp
  one_mem' n := by
    rw [Polynomial.derivative_one, Polynomial.coeff_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {P Q} hP hQ n := by
    simp only [Polynomial.coeff_add, map_add, hP n, hQ n]
  mul_mem' {P Q} hP hQ n := by
    have hMul (a b : F) : D (a * b) = a * D b + D a * b := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a)]
    change D ((P * Q).coeff n) = (P * Q).derivative.coeff n
    simp only [Polynomial.coeff_mul, map_sum, hMul, hP _, hQ _, Polynomial.derivative_mul,
      Polynomial.coeff_add, Finset.sum_add_distrib]
    abel

private theorem hasse_comm_sym3 {F : Type} [Field F] (i j : ℕ) (P : Polynomial F) :
    Polynomial.hasseDeriv i (Polynomial.hasseDeriv j P) =
      Polynomial.hasseDeriv j (Polynomial.hasseDeriv i P) := by
  have hi := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) i j) P
  have hj := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) j i) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hi hj
  rw [hi, hj, Nat.add_comm j i, Nat.choose_symm_add (a := i) (b := j)]

private theorem hasse_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {P : Polynomial F} (hP : P ∈ horizontal_sym3 D) (i : ℕ) :
    Polynomial.hasseDeriv i P ∈ horizontal_sym3 D := by
  intro n
  rw [← Polynomial.hasseDeriv_one', hasse_comm_sym3 1 i, Polynomial.hasseDeriv_one',
    Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, D.leibniz, D.map_natCast,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hP (n + i)]

private theorem shifted_coefficients_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (x : F) (hx : D x = 1) (b : Polynomial Geom) :
    Polynomial.taylor x (b.map (algebraMap Geom F)) ∈ horizontal_sym3 D := by
  have hX : ((Polynomial.X : Polynomial F) + Polynomial.C x) ∈ horizontal_sym3 D := by
    intro n
    simp only [Polynomial.coeff_add, Polynomial.derivative_X_add_C, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_one]
    split_ifs <;> simp_all
  induction b using Polynomial.induction_on' with
  | add a b ha hb =>
    simpa only [Polynomial.map_add, map_add] using (horizontal_sym3 D).add_mem ha hb
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.taylor_monomial]
    refine (horizontal_sym3 D).mul_mem (fun j => ?_) ((horizontal_sym3 D).pow_mem hX n)
    simp only [Polynomial.coeff_C, Polynomial.derivative_C, Polynomial.coeff_zero]
    split_ifs <;> simp

private theorem divided_step_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (y : F) (n : ℕ) (hn : n + 1 < K1.p) :
    D (K1_13_6_3_2.dividedIterate D y n) = K1_13_6_3_2.dividedIterate D y (n + 1) * ((n : F) + 1) := by
  have hf : (n.factorial : F) ≠ 0 :=
    K1_13_6_3_2.factorial_ne_zero (algebraMap Geom F) (Nat.lt_of_succ_lt hn)
  have hs : (n : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]; exact natCast_ne_zero_sym3 (Nat.succ_pos _) hn
  simp only [K1_13_6_3_2.dividedIterate]
  rw [D.leibniz_div_const _ _ (D.map_natCast _), smul_eq_mul, Function.iterate_succ_apply',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hf, hs]

private theorem coeff_centered_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {L : ℕ} (hL : 0 < L) (x y : F) (n : ℕ) :
    (Polynomial.taylor x (K1_13_6_3_2.fromTaylor (M := L) x (fun j => K1_13_6_3_2.dividedIterate D y j.val))).coeff n =
      if n < L then K1_13_6_3_2.dividedIterate D y n else 0 := by
  by_cases hn : n < L
  · rw [ite_eq_left hn, Polynomial.taylor_coeff]
    exact K1_13_6_3_2.fromTaylor_hasse x (fun j : Fin L => K1_13_6_3_2.dividedIterate D y j.val) ⟨n, hn⟩
  · rw [ite_eq_right hn]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_taylor]
    exact (K1_13_6_3_2.fromTaylor_degree _ _ hL).trans_le (Nat.le_of_not_lt hn)

private theorem centered_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {L : ℕ} (hL : 0 < L) (hp : L < K1.p) (x y : F)
    (hcut : ((D : F → F)^[L]) y = 0) :
    Polynomial.taylor x (K1_13_6_3_2.fromTaylor (M := L) x (fun j => K1_13_6_3_2.dividedIterate D y j.val)) ∈
      horizontal_sym3 D := by
  intro n
  rw [Polynomial.coeff_derivative, coeff_centered_sym3 D hL, coeff_centered_sym3 D hL]
  by_cases hnext : n + 1 < L
  · rw [ite_eq_left hnext, ite_eq_left (show n < L by omega)]
    exact divided_step_sym3 D y n (hnext.trans hp)
  · rw [ite_eq_right hnext, zero_mul]
    by_cases hn : n < L
    · have he : n + 1 = L := by omega
      have hz : K1_13_6_3_2.dividedIterate D y L = 0 := by
        rw [K1_13_6_3_2.dividedIterate, hcut, zero_div]
      rw [ite_eq_left hn, divided_step_sym3 D y n (by rwa [he]), he, hz, zero_mul]
    · rw [ite_eq_right hn, map_zero]

private theorem trajectory_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (x : F) (hx : D x = 1) (H : Row 4) (U : Polynomial F)
    (hU : Polynomial.taylor x U ∈ horizontal_sym3 D) :
    Polynomial.taylor x (K1_13_6_3.trajectory (algebraMap Geom F) H U) ∈ horizontal_sym3 D := by
  let t := (Polynomial.taylorAlgHom x).toRingHom
  let g := t.comp (Polynomial.mapRingHom (algebraMap Geom F))
  let a : Fin 4 → Polynomial F := fun i => Polynomial.hasseDeriv i.val (Polynomial.taylor x U)
  have ha (i : Fin 4) : t (Polynomial.hasseDeriv i.val U) = a i :=
    (Polynomial.hasseDeriv_taylor U x i.val).symm
  have ht : t (K1_13_6_3.trajectory (algebraMap Geom F) H U) = MvPolynomial.eval₂ g a H := by
    rw [K1_13_6_3.trajectory, MvPolynomial.hom_eval₂]; simp only [ha]; rfl
  change t (K1_13_6_3.trajectory (algebraMap Geom F) H U) ∈ horizontal_sym3 D
  rw [ht]
  let g' : Polynomial Geom →+* horizontal_sym3 D := g.codRestrict _ (shifted_coefficients_sym3 D x hx)
  let a' : Fin 4 → horizontal_sym3 D := fun i => ⟨a i, hasse_horizontal_sym3 D hU i.val⟩
  let P : horizontal_sym3 D := MvPolynomial.eval₂ g' a' H
  have hm : (P : Polynomial F) = MvPolynomial.eval₂ g a H :=
    MvPolynomial.hom_eval₂ H g' (horizontal_sym3 D).subtype a'
  rw [← hm]; exact P.2

private theorem trajectory_degree_sym3 {F : Type} [Field F] [Algebra Geom F]
    (H : Row 4) {B : ℕ} (hH : K1_13.TrueWeightLE H B)
    {U : Polynomial F} (hU : U.natDegree ≤ 133671) :
    (K1_13_6_3.trajectory (algebraMap Geom F) H U).natDegree ≤ B := by
  classical
  rw [K1_13_6_3.trajectory, MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hprod : (∏ i ∈ m.support, Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤
      m.sum (fun i e => (133671 - i.val) * e) := by
    unfold Finsupp.sum
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change ((Polynomial.hasseDeriv i.val U) ^ m i).natDegree ≤ (133671 - i.val) * m i
    rw [Nat.mul_comm]
    exact Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le U i.val).trans
      (Nat.sub_le_sub_right hU _))
  exact (Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_map_le hprod).trans (hH m hm)

private theorem X_pow_p_dvd_of_horizontal_coeff0 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {H : Polynomial F} (hH : H ∈ horizontal_sym3 D)
    (h0 : H.coeff 0 = 0) : Polynomial.X ^ K1.p ∣ H := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have he := hH n
    rw [Polynomial.coeff_derivative, ih (Nat.lt_of_succ_lt hn), map_zero] at he
    have hs : (n : F) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]; exact natCast_ne_zero_sym3 (Nat.succ_pos _) hn
    exact (mul_eq_zero.mp he.symm).resolve_right hs

private def toGenericHom_sing : Row 4 →+* GeoJets :=
  MvPolynomial.map K1_13_6.genericCoeffs

private theorem clearDenom_any_sing (f : GenJets) :
    ∃ (d : Polynomial Geom) (R : Row 4), d ≠ 0 ∧
      toGen R = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * f := by
  by_cases hf : f = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hf]⟩
  · obtain ⟨R, d, _, hd0, hR⟩ := clearDenom_genJets f hf
    exact ⟨d, R, hd0, hR⟩

private theorem clearDenom_ideal_pow_sing {W : Ideal GeoJets} (n : ℕ) :
    ∀ f ∈ (W.comap genToGeo) ^ n,
      ∃ (d : Polynomial Geom) (R : Row 4), d ≠ 0 ∧
        toGen R = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * f ∧
        R ∈ (W.comap toGenericHom_sing) ^ n := by
  induction n with
  | zero =>
    intro f _
    obtain ⟨d, R, hd0, hR⟩ := clearDenom_any_sing f
    exact ⟨d, R, hd0, hR, by rw [pow_zero]; exact (Ideal.one_eq_top (R := Row 4)).symm ▸ Submodule.mem_top⟩
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨da, Ra, hda, hRa, hRa_mem⟩ := ih a ha
      obtain ⟨db, Rb, hdb, hRb⟩ := clearDenom_any_sing b
      have hRb_mem : Rb ∈ W.comap toGenericHom_sing := by
        change toGeneric Rb ∈ W
        rw [← genToGeo_toGen, hRb, map_mul]
        exact W.mul_mem_left _ hb
      refine ⟨da * db, Ra * Rb, mul_ne_zero hda hdb, ?_, ?_⟩
      · rw [map_mul, hRa, hRb, map_mul, MvPolynomial.C_mul]; ring
      · rw [pow_succ]; exact Ideal.mul_mem_mul hRa_mem hRb_mem
    · obtain ⟨dx, Rx, hdx, hRx, hRx_mem⟩ := hx
      obtain ⟨dy, Ry, hdy, hRy, hRy_mem⟩ := hy
      refine ⟨dx * dy, MvPolynomial.C dy * Rx + MvPolynomial.C dx * Ry, mul_ne_zero hdx hdy, ?_, ?_⟩
      · simp only [map_add, map_mul, toGen, MvPolynomial.map_C]
        change MvPolynomial.C (algebraMap (Polynomial Geom) GenericField dy) * toGen Rx +
            MvPolynomial.C (algebraMap (Polynomial Geom) GenericField dx) * toGen Ry = _
        rw [hRx, hRy]; ring
      · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hRx_mem) (Ideal.mul_mem_left _ _ hRy_mem)

private theorem dvd_of_X_pow_dvd_mul_coeff0_ne {F : Type} [Field F]
    {a : Polynomial F} (ha0 : a.coeff 0 ≠ 0) :
    ∀ (k : ℕ) (b : Polynomial F), Polynomial.X ^ k ∣ a * b → Polynomial.X ^ k ∣ b := by
  intro k
  induction k with
  | zero => intro _ _; exact one_dvd _
  | succ k ih =>
    intro b h
    have hX_not : ¬ Polynomial.X ∣ a := fun ⟨q, hq⟩ => ha0 (by rw [hq, Polynomial.coeff_X_mul_zero])
    have hX_dvd_ab : Polynomial.X ∣ a * b := (dvd_pow_self Polynomial.X (Nat.succ_ne_zero k)).trans h
    have hX_dvd_b : Polynomial.X ∣ b := (Polynomial.prime_X.dvd_mul.mp hX_dvd_ab).resolve_left hX_not
    obtain ⟨b', rfl⟩ := hX_dvd_b
    rw [pow_succ', show a * (Polynomial.X * b') = Polynomial.X * (a * b') by ring] at h
    have h' : Polynomial.X ^ k ∣ a * b' := (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left Polynomial.X (ih b' h')

private def universalPolynomial_sing : Polynomial K1_13_6_3.CoeffRing :=
  ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (MvPolynomial.X j)

private def universalTrajectory_sing (R : Row 4) : Polynomial K1_13_6_3.CoeffRing :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.hasseDeriv i.val universalPolynomial_sing) R

private def coeffEval_sing {F : Type*} [Field F] (k : Geom →+* F) (U : Polynomial F) :
    K1_13_6_3.CoeffRing →+* F :=
  MvPolynomial.eval₂Hom k (fun j => U.coeff j.val)

private theorem map_universalPolynomial_sing {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) :
    universalPolynomial_sing.map (coeffEval_sing k U) = U := by
  rw [← Polynomial.coe_mapRingHom]
  simp only [universalPolynomial_sing, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
    coeffEval_sing, MvPolynomial.eval₂Hom_X']
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
  exact (U.as_sum_range' _ hd).symm

private theorem map_universalTrajectory_sing {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4) :
    (universalTrajectory_sing R).map (coeffEval_sing k U) = K1_13_6_3.trajectory k R U := by
  rw [← Polynomial.coe_mapRingHom, universalTrajectory_sing, MvPolynomial.hom_eval₂, K1_13_6_3.trajectory]
  refine congrArg₂ (fun f g => MvPolynomial.eval₂ f g R) ?_ ?_
  · rw [Polynomial.mapRingHom_comp]; congr 1; ext a; simp [coeffEval_sing]
  · funext i
    rw [Polynomial.coe_mapRingHom, ← Polynomial.hasseDeriv_map, map_universalPolynomial_sing k hd]

private def evaluateFresh_sing : Polynomial K1_13_6_3.CoeffRing →+* K1_13_6_3.FreshCoeffRing :=
  Polynomial.eval₂RingHom (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)

private theorem evaluateFresh_sing_hasse (i : ℕ) :
    evaluateFresh_sing (Polynomial.hasseDeriv i universalPolynomial_sing) =
      K1_13_6_3.jetLinear K1_13_6_3.genericArgument i := by
  classical
  simp only [universalPolynomial_sing, map_sum, K1_13_6_3.jetLinear]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.hasseDeriv_monomial]
  simp only [evaluateFresh_sing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_mul, map_natCast, MvPolynomial.map_X, map_pow]
  ac_rfl

private theorem evaluateFresh_sing_trajectory (R : Row 4) :
    evaluateFresh_sing (universalTrajectory_sing R) = K1_13_6_3.freshJetMap (toGeneric R) := by
  change (evaluateFresh_sing.comp
      (MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
        (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPolynomial_sing))) R =
    (K1_13_6_3.freshJetMap.comp (MvPolynomial.map K1_13_6.genericCoeffs)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, K1_13_6_3.freshJetMap]
    change Polynomial.eval₂ (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)
        (a.map MvPolynomial.C) = MvPolynomial.C (K1_13_6.genericCoeffs a)
    have hm : (MvPolynomial.map K1_13_6_3.geomConstants).comp (MvPolynomial.C : Geom →+* K1_13_6_3.CoeffRing) =
        (MvPolynomial.C : GeoField →+* K1_13_6_3.FreshCoeffRing).comp K1_13_6_3.geomConstants := by
      apply RingHom.ext; simp
    rw [Polynomial.eval₂_map, hm, ← Polynomial.hom_eval₂]
    have hx : Polynomial.eval₂RingHom K1_13_6_3.geomConstants K1_13_6_3.genericArgument = K1_13_6.genericCoeffs := by
      apply Polynomial.ringHom_ext
      · intro b; exact Polynomial.eval₂_C _ _
      · exact Polynomial.eval₂_X _ _
    change MvPolynomial.C ((Polynomial.eval₂RingHom K1_13_6_3.geomConstants K1_13_6_3.genericArgument) a) = _
    rw [hx]
  · intro i
    simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      K1_13_6_3.freshJetMap] using evaluateFresh_sing_hasse i.val

private theorem fresh_mem_of_trajectory_zero_sing {F : Type*} [Field F] (k : Geom →+* F)
    {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4)
    (hR : K1_13_6_3.trajectory k R U = 0) :
    toGeneric R ∈ K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel k U) := by
  change K1_13_6_3.freshJetMap (toGeneric R) ∈ K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel k U)
  rw [← evaluateFresh_sing_trajectory]
  let T := universalTrajectory_sing R
  have hz : T.map (coeffEval_sing k U) = 0 := (map_universalTrajectory_sing k hd R).trans hR
  have hc (n : ℕ) : T.coeff n ∈ K1_13_6_3.coefficientKernel k U := by
    change coeffEval_sing k U (T.coeff n) = 0
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun V : Polynomial F => V.coeff n) hz
  change evaluateFresh_sing T ∈ _
  rw [congrArg evaluateFresh_sing T.as_sum_range, map_sum]
  apply Ideal.sum_mem; intro n _
  rw [evaluateFresh_sing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))

private theorem fresh_le_source_sing {P : K1_13_6_3.JetIdeal} [P.IsPrime]
    {U : Polynomial (K1_13_6_3.JetField P)}
    (hdeg : U.natDegree < K1_13.taylorLength)
    (hjet : ∀ i : Fin 4,
      (Polynomial.hasseDeriv i.val U).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
        K1_13_6_3.onComponent P (MvPolynomial.X i)) :
    K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U) ≤ P := by
  let oldCoeffs : GeoField →+* K1_13_6_3.JetField P := (K1_13_6_3.onComponent P).comp MvPolynomial.C
  let oldEval : K1_13_6_3.FreshCoeffRing →+* K1_13_6_3.JetField P :=
    MvPolynomial.eval₂Hom oldCoeffs (fun j => U.coeff j.val)
  have hmap : oldEval.comp (MvPolynomial.map K1_13_6_3.geomConstants) =
      coeffEval_sing (K1_13_6_3.componentConstants P) U := by
    ext a <;> simp [oldEval, oldCoeffs, coeffEval_sing, K1_13_6_3.componentConstants]
  have hkill : K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U) ≤
      RingHom.ker oldEval := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha; exact (DFunLike.congr_fun hmap a).trans ha
  have holdJL (i : ℕ) : oldEval (K1_13_6_3.jetLinear K1_13_6_3.genericArgument i) =
      (Polynomial.hasseDeriv i U).eval (oldCoeffs K1_13_6_3.genericArgument) := by
    have hsum : U = ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (U.coeff j.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
      exact U.as_sum_range' _ hdeg
    rw [congrArg (fun V => (Polynomial.hasseDeriv i V).eval (oldCoeffs K1_13_6_3.genericArgument)) hsum]
    simp only [K1_13_6_3.jetLinear, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, map_mul, oldEval,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_natCast, map_pow]
    ring
  have hcomp : oldEval.comp K1_13_6_3.freshJetMap = K1_13_6_3.onComponent P := by
    ext a
    · simp [oldEval, K1_13_6_3.freshJetMap, oldCoeffs]
    · rw [RingHom.comp_apply, K1_13_6_3.freshJetMap, MvPolynomial.eval₂Hom_X', holdJL]
      exact hjet a
  intro a ha
  have hz : K1_13_6_3.onComponent P a = 0 := (DFunLike.congr_fun hcomp a).symm.trans (hkill ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (GeoJets ⧸ P) (K1_13_6_3.JetField P)
  exact hz.trans (map_zero _).symm

set_option maxRecDepth 200000 in
/-- **Zero-`TrueWeightLE F` Integration Theorem with `TrueWeightLE q_b ≤ 5,000,000,000 < 3p` (`integrate_no_g_tw_sym3_76`):**
    Extends `integrate_no_g_tw_77` to allow `q_b` with `TrueWeightLE q_b 5000000000` whenever
    `toGen q_b ∈ (ZP.comap genToGeo) ^ 3` (e.g. from `symbolic_power_subset_power_local` on `B_24K`!)! -/
theorem integrate_no_g_tw_sym3_76 {F : Row 4} {ZP P : K1_13_6_3.JetIdeal} (hp : P.IsPrime)
    (hZP : ZP ≤ P)
    {q_a q_b H : Row 4}
    (hqa_tw : K1_13.TrueWeightLE q_a 2000000000)
    (hqb_tw : K1_13.TrueWeightLE q_b 2000000000 ∨
      (K1_13.TrueWeightLE q_b 5000000000 ∧ toGen q_b ∈ (ZP.comap genToGeo) ^ 3))
    (hH_tw : K1_13.TrueWeightLE H 2000000000)
    (hqaP : toGeneric q_a ∈ P) (hqbP : toGeneric q_b ∈ P)
    (hHP : toGeneric H ∈ P) (hsepH_P : toGeneric (separant H) ∉ P)
    (hFP : toGeneric F ∈ P) (hsepP : toGeneric (separant F) ∉ P)
    (hmemP : toGeneric (K1_13_6.membershipTest F) ∈ P) (hinvP : Invariant F P) :
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A ∧
      intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A ∧ K1_13_6_3.freshImage A ≤ P ∧
      toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < K1_13.taylorLength → P ≤ markIdeal S →
        atJet (separant F) S ≠ 0 → K1_13_6_3.coeffPoint S ∈ MvPolynomial.zeroLocus Geom A := by
  rcases hqb_tw with hqb2 | ⟨hqb5, hqb_pow3⟩
  · exact integrate_no_g_tw_77 hp hZP hqa_tw hqb2 hH_tw hqaP hqbP hHP hsepH_P hFP hsepP hmemP hinvP
  · let _ : P.IsPrime := hp
    let e := K1_13_6_3_2.rowAt P
    let x := K1_13_6_3_2.abscissa e
    let y := K1_13_6_3_2.jetCoordinate e 0
    let k := K1_13_6_3_2.toComponent P
    obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof F P hp hFP hsepP hinvP
    have hs : e (separant F) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
    have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[K1_13.taylorLength]) y = 0 := by
      have hz := (K1_13_6_3_2.rowAt_eq_zero P (K1_13_6.membershipTest F)).mpr hmemP
      change e (K1_13_6.jetNumerator F K1_13.taylorLength) = 0 at hz
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
    have hcanon : K1_13_6_3_2.chartTaylor e F = K1_13_6_3_2.differentialTaylor D x y := by
      unfold K1_13_6_3_2.chartTaylor K1_13_6_3_2.differentialTaylor
      apply congrArg (K1_13_6_3_2.fromTaylor (M := K1_13.taylorLength) x)
      funext i; unfold K1_13_6_3_2.dividedIterate
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction, mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
    have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k =
        K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F := by
      rw [← hcanon]; exact P0_9_6_3_1.chartTaylor_toComponent P F
    have hdeg : (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F).natDegree < K1_13.taylorLength := by
      rw [← hmap]; exact Polynomial.natDegree_map_le.trans_lt (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
    have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
      P0_9_6_3_1.initial_dividedIterate e D hshift i
    have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = K1_13_6_3.componentConstants P :=
      RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
    have htraj_of (R : Row 4) (hR_tw : K1_13.TrueWeightLE R 2000000000) (hRP : toGeneric R ∈ P) :
        K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) R
          (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
      have hzero : MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom
          (fun i => K1_13_6_3_2.dividedIterate D y i.val) R = 0 := by
        simp only [hinitial]
        exact (P0_9_6_3_1.rowAt_eval P R).trans ((K1_13_6_3_2.rowAt_eq_zero P R).mpr hRP)
      have hh := congrArg (fun U : Polynomial (K1_13_6_3_2.ContractedField P) => U.map k)
        (K1_13_6_3_2_2.proof (K1_13_6_3_2.ContractedField P) D x y hx hM R 2000000000
          hR_tw (by decide) hzero)
      rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
      exact hh
    -- Prove `trajectory q_b U = 0` via `toGen q_b ∈ (ZP.comap genToGeo) ^ 3` + `X ^ (3 * p) ∣ φ q_b`!
    have htraj_qb : K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) q_b
        (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
      let U0 := K1_13_6_3_2.differentialTaylor D x y
      have hU0_deg : U0.natDegree ≤ 133671 := by
        have hlt : U0.natDegree < K1_13.taylorLength :=
          K1_13_6_3_2.fromTaylor_degree x (fun j : Fin K1_13.taylorLength =>
            K1_13_6_3_2.dividedIterate D y j.val) (by decide)
        have htl : K1_13.taylorLength = 133672 := by decide
        omega
      have hU0_horiz : Polynomial.taylor x U0 ∈ horizontal_sym3 D :=
        centered_horizontal_sym3 D (by decide) (by decide) x y hM
      let φ : Row 4 →+* Polynomial (K1_13_6_3_2.ContractedField P) :=
        (Polynomial.taylorAlgHom x).toRingHom.comp
          (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap Geom (K1_13_6_3_2.ContractedField P)))
            (fun i : Fin 4 => Polynomial.hasseDeriv i.val U0))
      have hφ_eq (R : Row 4) : φ R = Polynomial.taylor x (K1_13_6_3.trajectory (algebraMap Geom _) R U0) := rfl
      have hφ_coeff0 (R : Row 4) : (φ R).coeff 0 = e R := by
        rw [hφ_eq, Polynomial.taylor_coeff_zero]
        have hjet0 (i : Fin 4) : (Polynomial.hasseDeriv i.val U0).eval x = K1_13_6_3_2.dividedIterate D y i.val :=
          K1_13_6_3_2.fromTaylor_hasse x (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
            (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
        have hev : (K1_13_6_3.trajectory (algebraMap Geom (K1_13_6_3_2.ContractedField P)) R U0).eval x =
            MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom (fun i => (Polynomial.hasseDeriv i.val U0).eval x) R := by
          change Polynomial.evalRingHom x (MvPolynomial.eval₂ _ _ R) = _
          have hc : (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap Geom (K1_13_6_3_2.ContractedField P))) =
              (Polynomial.aeval x).toRingHom := by
            apply Polynomial.ringHom_ext
            · intro a; simp
            · simp
          rw [MvPolynomial.hom_eval₂, hc]; rfl
        rw [hev]
        simp only [hjet0, hinitial]
        exact P0_9_6_3_1.rowAt_eval P R
      obtain ⟨d, R_pow, hd0, hR_eq, hR_mem⟩ := clearDenom_ideal_pow_sing 3 (toGen q_b) hqb_pow3
      have hCd_eq : MvPolynomial.C d * q_b = R_pow := by
        apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective (Polynomial Geom) GenericField)
        change toGen (MvPolynomial.C d * q_b) = toGen R_pow
        rw [hR_eq, map_mul]; simp only [toGen, MvPolynomial.map_C]
      have hle_comap : ZP.comap toGenericHom_sing ≤ (Ideal.span {Polynomial.X ^ K1.p}).comap φ := by
        intro A hA
        change φ A ∈ Ideal.span {Polynomial.X ^ K1.p}
        rw [Ideal.mem_span_singleton]
        refine X_pow_p_dvd_of_horizontal_coeff0 D (trajectory_horizontal_sym3 D x hx A U0 hU0_horiz) ?_
        rw [hφ_coeff0]
        exact (K1_13_6_3_2.rowAt_eq_zero P A).mpr (hZP hA)
      have hpow_le : (ZP.comap toGenericHom_sing) ^ 3 ≤
          (Ideal.span {Polynomial.X ^ (3 * K1.p)}).comap φ := by
        have h1 := Ideal.pow_right_mono hle_comap 3
        refine h1.trans ?_
        intro A hA
        have h2 : φ A ∈ (Ideal.span {Polynomial.X ^ K1.p}) ^ 3 := by
          have hm : Ideal.map φ ((Ideal.comap φ (Ideal.span {Polynomial.X ^ K1.p})) ^ 3) ≤
              (Ideal.span {Polynomial.X ^ K1.p}) ^ 3 := by
            rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le 3
          exact hm (Ideal.mem_map_of_mem φ hA)
        rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm] at h2
        exact h2
      have hdvd_prod : Polynomial.X ^ (3 * K1.p) ∣ φ (MvPolynomial.C d) * φ q_b := by
        rw [← map_mul, hCd_eq]
        exact Ideal.mem_span_singleton.mp (hpow_le hR_mem)
      have hCd_coeff0 : (φ (MvPolynomial.C d)).coeff 0 ≠ 0 := by
        rw [hφ_coeff0]
        intro hz
        have hmemP := (K1_13_6_3_2.rowAt_eq_zero P (MvPolynomial.C d)).mp hz
        have hcd_ne : K1_13_6.genericCoeffs d ≠ 0 := by
          have hinj : Function.Injective K1_13_6.genericCoeffs :=
            (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
          exact (map_ne_zero_iff _ hinj).mpr hd0
        have hu : IsUnit (toGeneric (MvPolynomial.C d)) := by
          unfold toGeneric; rw [MvPolynomial.map_C]
          exact (isUnit_iff_ne_zero.mpr hcd_ne).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hmemP hu)
      have hdvd_qb : Polynomial.X ^ (3 * K1.p) ∣ φ q_b :=
        dvd_of_X_pow_dvd_mul_coeff0_ne hCd_coeff0 (3 * K1.p) (φ q_b) hdvd_prod
      have hqb_deg : (φ q_b).natDegree < 3 * K1.p := by
        rw [hφ_eq, Polynomial.natDegree_taylor]
        exact (trajectory_degree_sym3 q_b hqb5 hU0_deg).trans_lt (by decide)
      have hφ_zero : φ q_b = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_qb hne
        rw [Polynomial.natDegree_X_pow] at hle; omega
      have htraj0 : K1_13_6_3.trajectory (algebraMap Geom (K1_13_6_3_2.ContractedField P)) q_b U0 = 0 := by
        have hinv := congrArg (Polynomial.taylor (-x)) hφ_zero
        rw [hφ_eq, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, map_zero] at hinv
        exact hinv
      have hh := congrArg (fun V : Polynomial (K1_13_6_3_2.ContractedField P) => V.map k) htraj0
      rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
      exact hh
    have htraj_qa := htraj_of q_a hqa_tw hqaP
    have htraj_H := htraj_of H hH_tw hHP
    have hjet (i : Fin 4) :
        (Polynomial.hasseDeriv i.val (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F)).eval
          (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
          K1_13_6_3.onComponent P (MvPolynomial.X i) := by
      rw [← hmap]
      change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) = _
      rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
      change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
      rw [Polynomial.eval_map_apply]
      have hT := K1_13_6_3_2.fromTaylor_hasse x
        (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
        (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
      change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
        K1_13_6_3_2.dividedIterate D y i.val at hT
      rw [hT, hinitial]
      exact K1_13_6_3_2.toComponent_jetCoordinate P i
    let U := K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F
    let A := K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U
    have hspec := K1_13_6_3_2_3.proof F P hFP hsepP
    have hfresh_le : K1_13_6_3.freshImage A ≤ P := fresh_le_source_sing hdeg hjet
    have hqab_le : intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (hs | hs)
      · exact hs ▸ fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_qa
      · rcases hs with rfl; exact fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_qb
    have hHA : toGeneric H ∈ K1_13_6_3.freshImage A :=
      fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_H
    have hsepHA : toGeneric (separant H) ∉ K1_13_6_3.freshImage A :=
      fun hs => hsepH_P (hfresh_le hs)
    have hAprime : A.IsPrime := RingHom.ker_isPrime _
    obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
    have hbir : K1_13_6_3.FreshBirational A :=
      P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA
    have hdim_eq : K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A :=
      (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA).trans hAdim_ext
    exact ⟨A, hAprime, hAe, hbir, hdim_eq, hqab_le, hfresh_le, hHA, hsepHA, hspec⟩

/-- **Zero-`TrueWeightLE F` Universal `10B` Continued-Marks Engine with `symPow3` support (`continued_marks_sing_bound_sym3_76`):**
    Allows `pq.2` to have `TrueWeightLE pq.2 5000000000` whenever `toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3`! -/
theorem continued_marks_sing_bound_sym3_76 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F0 Q1 : Row 4) (hF0 : Irreducible F0) (hF0t : 0 < (shape F0).t) (hndvd : ¬ F0 ∣ Q1)
    {bF bQ1 : ℕ} (hF0b : (shape F0).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hOf : K1_13_6_3.JetIdeal → Row 4)
    (hOf_b : ∀ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, (shape (hOf ZP)).b ≤ bF)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F0 Q1).IsMinimalPrime ZP),
        toGeneric (hOf ZP) ∈ ZP ∧ toGeneric (separant (hOf ZP)) ∉ ZP ∧
        Invariant (hOf ZP) ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (hOf ZP)) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3)) ∧
        (toGeneric (K1_13_6.membershipTest (hOf ZP)) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).IsMinimalPrime C ∧
            Invariant (hOf ZP) C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) := by
  classical
  have hmc : Messages6977 w_msg Γc s := hm.mono hΓc_sub
  have hmc78 : Messages6978 w_msg Γc s := hmc.to6978
  obtain ⟨hloc, hwt_sum⟩ := Koala6978.Jet4.Descent.cutCycle_bounds_77 hF0 hF0t hndvd
  have hdegΓ : ∀ γ ∈ Γc, (s γ).natDegree < K1_13.taylorLength := fun γ hγ =>
    (hmc.degree γ hγ).trans_lt (by decide : Koala6978.Jet4.Descent.bankDegree6977 < K1_13.taylorLength)
  have hinjPt : Set.InjOn (K1_13_6_3.markPoint s) (Γc : Set K) :=
    P0_9_6_3.markPoint_inj hmc.distinct hdegΓ
  have hsum_min : ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP ≤
      ((bF * bQ1 : ℕ) : ℚ) := by
    have hle_wt : ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP ≤
        ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset,
          (K1_13_6_3.cycleWeight (intersectionIdeal F0 Q1) ZP : ℚ) * MvPolynomial.affineDegree ZP := by
      refine Finset.sum_le_sum fun ZP hZ => ?_
      have hz := Ideal.mem_minimalPrimesFinset.mp hZ
      have hne : cycleLength (intersectionIdeal F0 Q1) ZP hz.isPrime ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc ZP hz).2.2
      have h1w : 1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal F0 Q1) ZP := by
        have hle := ENat.toNat_le_toNat (hloc ZP hz).2.1 hne
        simpa only [K1_13_6_3.cycleWeight, dite_eq_left hz.isPrime, ENat.toNat_one] using hle
      exact le_mul_of_one_le_left (MvPolynomial.affineDegree_nonneg _) (by exact_mod_cast h1w)
    have hsh : ((shape F0).b * (shape Q1).b : ℕ) ≤ bF * bQ1 := Nat.mul_le_mul hF0b hQ1b
    exact (hle_wt.trans hwt_sum).trans (by exact_mod_cast hsh)
  -- Split `Γc` into `Γ2u` (`≤ 1` mark on some `ZP ∈ MinPrimes(F0, Q1)`) and `Γ1 := Γc \ Γ2u`!
  let Γ2u := Γc.filter fun γ => ∃ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset,
    ZP ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γc, ZP ≤ markIdeal (extend (s γ')) → γ' = γ
  let Γ1 := Γc \ Γ2u
  have hcard_split : Γc.card = Γ2u.card + Γ1.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  -- Part A: `Γ2u.card ≤ bF * bQ1 ≤ 2 * 133671 * (bF * bQ1)`!
  have hpart2 : Γ2u.card ≤ 2 * 133671 * (bF * bQ1) := by
    have hpick2u (γ : Γ2u) : ∃ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset,
        ZP ≤ markIdeal (extend (s γ.val)) ∧ ∀ γ' ∈ Γc, ZP ≤ markIdeal (extend (s γ')) → γ' = γ.val :=
      (Finset.mem_filter.mp γ.property).2
    choose z2u hz2u_m hz2u_le hz2u_uniq using hpick2u
    have hinj2u : Function.Injective z2u := fun a b hab => Subtype.ext (
      hz2u_uniq b a.val (Finset.mem_filter.mp a.property).1 (hab ▸ hz2u_le a))
    have hcard_le : Γ2u.card ≤ (intersectionIdeal F0 Q1).minimalPrimesFinset.card := by
      have h1 : Γ2u.card = (Finset.univ.image z2u).card := by
        rw [Finset.card_image_of_injective _ hinj2u, Finset.card_univ, Fintype.card_coe]
      rw [h1]; exact Finset.card_le_card fun ZP hZ => by
        obtain ⟨γu, _, rfl⟩ := Finset.mem_image.mp hZ; exact hz2u_m γu
    have hmin_Q : ((intersectionIdeal F0 Q1).minimalPrimesFinset.card : ℚ) ≤ ((bF * bQ1 : ℕ) : ℚ) := by
      calc ((intersectionIdeal F0 Q1).minimalPrimesFinset.card : ℚ)
          = ∑ _ ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, (1 : ℚ) := by simp
        _ ≤ ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP :=
            Finset.sum_le_sum fun ZP hZ =>
              one_le_affineDegree_of_dim_two ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime.ne_top
                (hloc ZP (Ideal.mem_minimalPrimesFinset.mp hZ)).1
        _ ≤ ((bF * bQ1 : ℕ) : ℚ) := hsum_min
    have hmin_N : (intersectionIdeal F0 Q1).minimalPrimesFinset.card ≤ bF * bQ1 := by exact_mod_cast hmin_Q
    omega
  -- Part B: `Γ1.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1)`!
  have hpart1 : Γ1.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) := by
    have hΓ1_sub : Γ1 ⊆ Γc := Finset.sdiff_subset
    let allCurves := ((intersectionIdeal F0 Q1).minimalPrimesFinset.filter fun ZP =>
        toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP).biUnion fun ZP =>
      (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).minimalPrimesFinset
    let Γ1u := Γ1.filter fun γ => ∃ C ∈ allCurves,
      C ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ1, C ≤ markIdeal (extend (s γ')) → γ' = γ
    let Γ1i := Γ1 \ Γ1u
    have hcard1 : Γ1.card = Γ1u.card + Γ1i.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hpick1u (γ : Γ1u) : ∃ C ∈ allCurves,
        C ≤ markIdeal (extend (s γ.val)) ∧ ∀ γ' ∈ Γ1, C ≤ markIdeal (extend (s γ')) → γ' = γ.val :=
      (Finset.mem_filter.mp γ.property).2
    choose c1u hc1u_m hc1u_le hc1u_uniq using hpick1u
    have hinj1u : Function.Injective c1u := fun a b hab => Subtype.ext (
      hc1u_uniq b a.val (Finset.mem_filter.mp a.property).1 (hab ▸ hc1u_le a))
    let S1u := Finset.univ.image c1u
    have hcard1u : Γ1u.card = S1u.card := by
      rw [Finset.card_image_of_injective _ hinj1u, Finset.card_univ, Fintype.card_coe]
    have hpick1i (γ : Γ1i) : ∃ (A : K1_13_6_3.CoeffIdeal) (H : Row 4),
        A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        K1_13_6_3.dimension A = 1 ∧ K1_13_6_3.freshImage A ∈ allCurves ∧
        K1_13_6_3.freshImage A ≤ markIdeal (extend (s γ.val)) ∧
        toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
        γ.val ∈ K1_13_6_3.marksOn Γ1i s A := by
      have hγ1 : γ.val ∈ Γ1 := (Finset.mem_sdiff.mp γ.property).1
      have hγc : γ.val ∈ Γc := hΓ1_sub hγ1
      have hnot2u : γ.val ∉ Γ2u := (Finset.mem_sdiff.mp hγ1).2
      have hnot1u : γ.val ∉ Γ1u := (Finset.mem_sdiff.mp γ.property).2
      obtain ⟨ZP, hz, hhZ, hsephZ, hinvZ, hZS, hsepS, ⟨pq, hpqM, hqab_le, hqb_ok⟩, hcase⟩ := hΓc γ.val hγc
      obtain ⟨b_a, j_a, t_a, hqa_irr, hqa_box, hqa_t, hqa_tlt, hqa_jlt, hqa_j4, hqa_ndvd, hqa_tw, hqb_tw5⟩ := hBad pq hpqM
      have hqb_cond : K1_13.TrueWeightLE pq.2 2000000000 ∨
          (K1_13.TrueWeightLE pq.2 5000000000 ∧ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3) :=
        hqb_ok.elim Or.inl (fun hp3 => Or.inr ⟨hqb_tw5, hp3⟩)
      have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
      have hnot_dim2_A : ∀ (A : K1_13_6_3.CoeffIdeal) (H : Row 4),
          A.IsPrime → (K1_13_6_3.extendIdeal A).IsPrime → K1_13_6_3.FreshBirational A →
          K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A →
          intersectionIdeal pq.1 pq.2 ≤ K1_13_6_3.freshImage A →
          toGeneric H ∈ K1_13_6_3.freshImage A → toGeneric (separant H) ∉ K1_13_6_3.freshImage A →
          K1_13_6_3.coeffPoint (extend (s γ.val)) ∈ MvPolynomial.zeroLocus Geom A →
          K1_13_6_3.dimension A ≠ 2 := fun A H hAp hAe hAbir hAdim_eq hqab_A hHA hsepHA hmemA hdim2 => by
        have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
        obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_A
        have hTdim : K1_13_6_3.dimension T = 2 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
        have hTeq : T = K1_13_6_3.freshImage A := by
          by_contra hne
          have hlt := P0_9_6_3.dim_lt_of_prime_lt hT.isPrime hfp (lt_of_le_of_ne hTA hne)
          omega
        exact hnot_g2 γ.val hγc (Finset.mem_filter.mpr ⟨hΓc_sub hγc, A, hAp, hAe, hAbir, hdim2,
          ⟨pq, hpqM, hTeq ▸ hT⟩, ⟨H, hHA, hsepHA⟩,
          K1_13_6_3.mem_marksOn.mpr ⟨hΓc_sub hγc, hmemA⟩⟩)
      rcases hcase with hmemZ | ⟨C, hprop, hCmin, hinvC, hCS⟩
      · exfalso
        have hqaZ : toGeneric pq.1 ∈ ZP := hqab_le (Ideal.subset_span (Or.inl rfl))
        have hqbZ : toGeneric pq.2 ∈ ZP := hqab_le (Ideal.subset_span (Or.inr rfl))
        rcases exists_tw_witness_of_inv hmc hqa_irr hqa_box hqa_t hqa_tlt hqa_jlt hqa_j4 hqa_tw
            ZP hz.isPrime ⟨γ.val, hγc, hZS⟩ hqaZ hhZ hsephZ hinvZ with
          ⟨γ₀, hγ₀, huniq⟩ | ⟨H, hH_tw, hHZ, hsepHZ⟩
        · have hEq : γ.val = γ₀ := huniq γ.val hγc hZS
          exact hnot2u (Finset.mem_filter.mpr ⟨hγc, ZP, Ideal.mem_minimalPrimesFinset.mpr hz, hZS,
            fun γ' hγ' h' => (huniq γ' hγ' h').trans hEq.symm⟩)
        · obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hqab_A, hfresh_le, hHA, hsepHA, hAspec⟩ :=
            integrate_no_g_tw_sym3_76 hz.isPrime le_rfl hqa_tw hqb_cond hH_tw hqaZ hqbZ hHZ hsepHZ hhZ hsephZ hmemZ hinvZ
          haveI : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
          obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_A
          have hTdim : K1_13_6_3.dimension T = 2 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
          have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
            rw [← hAdim_eq, ← hTdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
          have hAdim_ge2 : 2 ≤ K1_13_6_3.dimension A := by
            rw [← hAdim_eq, ← hZdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
          exact hnot_dim2_A A H hAp hAe hAbir hAdim_eq hqab_A hHA hsepHA
            (hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val hγc) hZS hsepS) (by omega)
      · have hCmem : C ∈ allCurves := Finset.mem_biUnion.mpr ⟨ZP,
          Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hz, hprop⟩,
          Ideal.mem_minimalPrimesFinset.mpr hCmin⟩
        have hZC : ZP ≤ C := le_sup_left.trans hCmin.le
        have hhC : toGeneric (hOf ZP) ∈ C := hZC hhZ
        have hsepC : toGeneric (separant (hOf ZP)) ∉ C := fun h => hsepS (K1_13_6_1.mem_markIdeal.mp (hCS h))
        have hqaC : toGeneric pq.1 ∈ C := hZC (hqab_le (Ideal.subset_span (Or.inl rfl)))
        have hqbC : toGeneric pq.2 ∈ C := hZC (hqab_le (Ideal.subset_span (Or.inr rfl)))
        have hmemC : toGeneric (K1_13_6.membershipTest (hOf ZP)) ∈ C :=
          hCmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        rcases exists_tw_witness_of_inv (hmc.mono hΓ1_sub) hqa_irr hqa_box hqa_t hqa_tlt hqa_jlt hqa_j4 hqa_tw
            C hCmin.isPrime ⟨γ.val, hγ1, hCS⟩ hqaC hhC hsepC hinvC with
          ⟨γ₀, hγ₀, huniq⟩ | ⟨H, hH_tw, hHC, hsepHC⟩
        · exfalso
          have hEq : γ.val = γ₀ := huniq γ.val hγ1 hCS
          exact hnot1u (Finset.mem_filter.mpr ⟨hγ1, C, hCmem, hCS,
            fun γ' hγ' h' => (huniq γ' hγ' h').trans hEq.symm⟩)
        · obtain ⟨A, hAp, hAe, hAbir, hAdim_eq, hqab_A, hfresh_le, hHA, hsepHA, hAspec⟩ :=
            integrate_no_g_tw_sym3_76 hCmin.isPrime hZC hqa_tw hqb_cond hH_tw hqaC hqbC hHC hsepHC hhC hsepC hmemC hinvC
          have hfp : (K1_13_6_3.freshImage A).IsPrime := P0_9_6_3.fresh_prime hAe
          haveI : (K1_13_6_3.freshImage A).IsPrime := hfp
          have hCdim : K1_13_6_3.dimension C = 1 := by
            let _ : ZP.IsPrime := hz.isPrime
            have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hCmin
            change K1_13_6_3.dimension C + 1 = K1_13_6_3.dimension ZP at hd; omega
          obtain ⟨T, hT, hTA⟩ := Ideal.exists_minimalPrimes_le hqab_A
          have hTdim : K1_13_6_3.dimension T = 2 := ((Koala6978.Jet4.Descent.cutCycle_bounds_77 hqa_irr hqa_t hqa_ndvd).1 T hT).1
          have hAdim_le2 : K1_13_6_3.dimension A ≤ 2 := by
            rw [← hAdim_eq, ← hTdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hTA
          have hAdim_ge1 : 1 ≤ K1_13_6_3.dimension A := by
            rw [← hAdim_eq, ← hCdim]; exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hfresh_le
          have hmemA := hAspec (extend (s γ.val)) (by rw [Polynomial.natDegree_map]; exact hdegΓ γ.val hγc) hCS hsepS
          have hne2 := hnot_dim2_A A H hAp hAe hAbir hAdim_eq hqab_A hHA hsepHA hmemA
          have hdim1 : K1_13_6_3.dimension A = 1 := by omega
          have hCeq : K1_13_6_3.freshImage A = C := by
            by_contra hne
            have hlt := P0_9_6_3.dim_lt_of_prime_lt hfp hCmin.isPrime (lt_of_le_of_ne hfresh_le hne)
            omega
          exact ⟨A, H, hAp, hAe, hAbir, hdim1, hCeq.symm ▸ hCmem, hCeq.symm ▸ hCS, hHA, hsepHA,
            K1_13_6_3.mem_marksOn.mpr ⟨γ.property, hmemA⟩⟩
    choose fA1 fH1 hA1p hA1e hA1bir hA1d1 hA1mem hA1leM hH1A hsepH1A hγA1 using hpick1i
    let U₁ := Γ1i.attach.image fA1
    have hU1info (A : K1_13_6_3.CoeffIdeal) (hA : A ∈ U₁) :
        A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
        K1_13_6_3.dimension A = 1 ∧ (K1_13_6_3.marksOn Γ1i s A).Nonempty ∧
        K1_13_6_3.freshImage A ∈ allCurves ∧
        ∃ H : Row 4, toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨hA1p γ, hA1e γ, hA1bir γ, hA1d1 γ, ⟨γ.val, hγA1 γ⟩, hA1mem γ, fH1 γ, hH1A γ, hsepH1A γ⟩
    have hinjU1 : Set.InjOn K1_13_6_3.freshImage (U₁ : Set K1_13_6_3.CoeffIdeal) := fun A hA B hB heq => by
      have hAi := hU1info A hA
      obtain ⟨H, hHA', hsepHA'⟩ := hAi.2.2.2.2.2.2
      exact P0_9_6_3.freshImage_injective H ⟨hAi.1, 0, hHA', hsepHA'⟩ ⟨(hU1info B hB).1, 0, heq ▸ hHA', heq ▸ hsepHA'⟩ heq
    let S1i := U₁.image K1_13_6_3.freshImage
    have hdisjS1 : Disjoint S1u S1i := by
      rw [Finset.disjoint_left]; intro C h1 h2
      obtain ⟨γu, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨A, hA, hAC⟩ := Finset.mem_image.mp h2
      obtain ⟨γi, _, rfl⟩ := Finset.mem_image.mp hA
      have hEq : γi.val = γu.val := hc1u_uniq γu γi.val
        (Finset.mem_sdiff.mp γi.property).1 (hAC ▸ hA1leM γi)
      exact (Finset.mem_sdiff.mp γi.property).2 (hEq ▸ γu.property)
    have hS1_sub : S1u ∪ S1i ⊆ allCurves := by
      intro C hC; rcases Finset.mem_union.mp hC with h1 | h2
      · obtain ⟨γu, _, rfl⟩ := Finset.mem_image.mp h1; exact hc1u_m γu
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h2; exact (hU1info A hA).2.2.2.2.2.1
    have hdeg1_ge1 (C : K1_13_6_3.JetIdeal) (hC : C ∈ allCurves) : (1 : ℚ) ≤ MvPolynomial.affineDegree C := by
      obtain ⟨ZP, hZf, hCm⟩ := Finset.mem_biUnion.mp hC
      have hZm := (Finset.mem_filter.mp hZf).1; have hprop := (Finset.mem_filter.mp hZf).2
      have hz := Ideal.mem_minimalPrimesFinset.mp hZm
      have hCmin := Ideal.mem_minimalPrimesFinset.mp hCm
      let _ : ZP.IsPrime := hz.isPrime
      have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hCmin
      have hZdim : K1_13_6_3.dimension ZP = 2 := (hloc ZP hz).1
      change K1_13_6_3.dimension C + 1 = K1_13_6_3.dimension ZP at hd
      exact one_le_affineDegree_of_dim_one C hCmin.isPrime.ne_top (by omega)
    let C₁ := K1_13_6_3.piecesOf U₁ (K1_13_6_3.marksOn Γ1i s) (fun _ _ _ h => (K1_13_6_3.mem_marksOn.mp h).1)
    have hΓ1i_sub : Γ1i ⊆ Γc := Finset.sdiff_subset.trans hΓ1_sub
    have hcurves : C₁.curves s := fun i => by
      let A := U₁.equivFin.symm i; have hAi := hU1info A.val A.property
      exact K1_13_6_3.curveSections_of_prime hAi.1 hAi.2.2.2.1
        (fun γ hγ => hdegΓ γ (hΓ1i_sub (K1_13_6_3.mem_marksOn.mp hγ).1))
        (hinjPt.mono fun γ hγ => hΓ1i_sub (K1_13_6_3.mem_marksOn.mp hγ).1)
        (fun γ hγ => (K1_13_6_3.mem_marksOn.mp hγ).2)
    have hpos1 : ∀ i, 0 < C₁.degree i := fun i => by
      let A := U₁.equivFin.symm i; have hAi := hU1info A.val A.property
      exact K1_13_6_3.degreeAllowance_pos hAi.1 hAi.2.2.2.2.1
    have hcap1 := Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C₁ (hmc78.mono hΓ1i_sub) hcurves hpos1
    have hcov1 : Γ1i ⊆ C₁.union := fun γ hγ => by
      let γ' : Γ1i := ⟨γ, hγ⟩
      have hAmem : fA1 γ' ∈ U₁ := Finset.mem_image.mpr ⟨γ', Finset.mem_attach _ _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨U₁.equivFin ⟨fA1 γ', hAmem⟩, Finset.mem_univ _, by
        simpa [C₁, K1_13_6_3.piecesOf] using hγA1 γ'⟩
    have hbiUnion_le : ∀ T : Finset K1_13_6_3.JetIdeal,
        ∑ C ∈ T.biUnion (fun S => (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset),
          MvPolynomial.affineDegree C ≤
        ∑ S ∈ T, ∑ C ∈ (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset,
          MvPolynomial.affineDegree C := by
      intro T; refine Finset.induction_on T (by simp) fun S t hS ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert hS]
      have hsu := Finset.sum_union_inter
        (s₁ := (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset)
        (s₂ := t.biUnion fun S' => (divisorIdeal S' (K1_13_6.membershipTest (hOf S'))).minimalPrimesFinset)
        (f := MvPolynomial.affineDegree)
      have hnn : 0 ≤ ∑ C ∈ (divisorIdeal S (K1_13_6.membershipTest (hOf S))).minimalPrimesFinset ∩
          t.biUnion (fun S' => (divisorIdeal S' (K1_13_6.membershipTest (hOf S'))).minimalPrimesFinset),
          MvPolynomial.affineDegree C := Finset.sum_nonneg fun _ _ => MvPolynomial.affineDegree_nonneg _
      linarith
    have hdeg_eq : ∑ A ∈ U₁, MvPolynomial.affineDegree A = ∑ A ∈ U₁, MvPolynomial.affineDegree (K1_13_6_3.freshImage A) :=
      Finset.sum_congr rfl fun A hA => by
        have hAi := hU1info A hA; exact P0_9_6_3.curve_degree A hAi.1 hAi.2.1 hAi.2.2.2.1 hAi.2.2.1
    have hsum_allCurves : ∑ C ∈ allCurves, MvPolynomial.affineDegree C ≤
        ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      calc ∑ C ∈ allCurves, MvPolynomial.affineDegree C
          ≤ ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset.filter (fun ZP => toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP),
              ∑ C ∈ (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).minimalPrimesFinset, MvPolynomial.affineDegree C :=
            hbiUnion_le _
        _ ≤ ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset.filter (fun ZP => toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP),
              ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * MvPolynomial.affineDegree ZP := by
            refine Finset.sum_le_sum fun ZP hZf => ?_
            have hZm := (Finset.mem_filter.mp hZf).1; have hprop := (Finset.mem_filter.mp hZf).2
            let _ := (Ideal.mem_minimalPrimesFinset.mp hZm).isPrime
            have hmemDeg : (toGeneric (K1_13_6.membershipTest (hOf ZP))).totalDegree ≤ 1 + 2 * 133672 * (bF - 1) := by
              have h1 := (K1_13_6_3_6.totalDegree_toGeneric _).le.trans
                (P0_9_6_3.jetNumerator_degree (hOf_b ZP hZm) K1_13.taylorLength)
              have htl : K1_13.taylorLength = 133672 := by decide
              rwa [htl] at h1
            exact MvPolynomial.principalCut_sum_affineDegree_minimalPrimes_le hprop hmemDeg
        _ = ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) *
              ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset.filter (fun ZP => toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP),
                MvPolynomial.affineDegree ZP := (Finset.mul_sum ..).symm
        _ ≤ ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) *
              ∑ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, MvPolynomial.affineDegree ZP :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (by positivity)
        _ ≤ ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_min (by positivity)
    have htotQ1 : (Γ1u.card : ℚ) + 2 * (C₁.total : ℚ) ≤
        2 * ((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ) := by
      have h1 : (Γ1u.card : ℚ) ≤ 2 * ∑ C ∈ S1u, MvPolynomial.affineDegree C := by
        rw [hcard1u, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun C hC => ?_
        have := hdeg1_ge1 C (hS1_sub (Finset.mem_union_left _ hC)); push_cast; linarith
      have h2 : 2 * (C₁.total : ℚ) ≤ 2 * ∑ C ∈ S1i, MvPolynomial.affineDegree C := by
        calc 2 * (C₁.total : ℚ) ≤ 2 * ∑ A ∈ U₁, MvPolynomial.affineDegree A :=
              mul_le_mul_of_nonneg_left K1_13_6_3.piecesOf_le_degree (by positivity)
          _ = 2 * ∑ A ∈ U₁, MvPolynomial.affineDegree (K1_13_6_3.freshImage A) := by rw [hdeg_eq]
          _ = 2 * ∑ C ∈ S1i, MvPolynomial.affineDegree C := by rw [Finset.sum_image hinjU1]
      calc (Γ1u.card : ℚ) + 2 * (C₁.total : ℚ)
          ≤ 2 * ∑ C ∈ S1u, MvPolynomial.affineDegree C + 2 * ∑ C ∈ S1i, MvPolynomial.affineDegree C := add_le_add h1 h2
        _ = 2 * ∑ C ∈ S1u ∪ S1i, MvPolynomial.affineDegree C := by rw [← mul_add, Finset.sum_union hdisjS1]
        _ ≤ 2 * ∑ C ∈ allCurves, MvPolynomial.affineDegree C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub
              fun _ _ _ => MvPolynomial.affineDegree_nonneg _) (by positivity)
        _ ≤ 2 * (((1 + 2 * 133672 * (bF - 1) : ℕ) : ℚ) * ((bF * bQ1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_allCurves (by positivity)
        _ = _ := by ring
    have htotN1 : Γ1u.card + 2 * C₁.total ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) := by exact_mod_cast htotQ1
    have hle1i : Γ1i.card ≤ 2 * C₁.total := (Finset.card_le_card hcov1).trans hcap1
    omega
  omega

/-- Backward-compatible `TrueWeightLE ≤ 2,000,000,000` specialization of `continued_marks_sing_bound_sym3_76`. -/
theorem continued_marks_sing_bound_77 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F0 Q1 : Row 4) (hF0 : Irreducible F0) (hF0t : 0 < (shape F0).t) (hndvd : ¬ F0 ∣ Q1)
    {bF bQ1 : ℕ} (hF0b : (shape F0).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hOf : K1_13_6_3.JetIdeal → Row 4)
    (hOf_b : ∀ ZP ∈ (intersectionIdeal F0 Q1).minimalPrimesFinset, (shape (hOf ZP)).b ≤ bF)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F0 Q1).IsMinimalPrime ZP),
        toGeneric (hOf ZP) ∈ ZP ∧ toGeneric (separant (hOf ZP)) ∉ ZP ∧
        Invariant (hOf ZP) ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (hOf ZP)) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
        (toGeneric (K1_13_6.membershipTest (hOf ZP)) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest (hOf ZP)) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest (hOf ZP))).IsMinimalPrime C ∧
            Invariant (hOf ZP) C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) :=
  continued_marks_sing_bound_sym3_76 hm hΓc_sub BadPairs
    (fun pq hpq => by
      obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
      exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
    hnot_g2 F0 Q1 hF0 hF0t hndvd hF0b hQ1b hOf hOf_b
    (fun γ hγ => by
      obtain ⟨ZP, hz, h1, h2, h3, h4, h5, ⟨pq, hpq, hle⟩, hcase⟩ := hΓc γ hγ
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
      exact ⟨ZP, hz, h1, h2, h3, h4, h5, ⟨pq, hpq, hle, Or.inl htw2⟩, hcase⟩)

/-- Smooth continued-marks specialization of `continued_marks_sing_bound_sym3_76` (`hOf := fun _ => F`). -/
theorem continued_marks_tw10b_sym3_76 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t) (hndvd : ¬ F ∣ Q1)
    {bF bQ1 : ℕ} (hFb : (shape F).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
        toGeneric (separant F) ∉ ZP ∧
        Invariant F ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant F) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3)) ∧
        (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C ∧
            Invariant F C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) :=
  continued_marks_sing_bound_sym3_76 hm hΓc_sub BadPairs hBad hnot_g2 F Q1 hF hFt hndvd hFb hQ1b
    (fun _ => F) (fun _ _ => hFb) (fun γ hγ => by
      obtain ⟨ZP, hz, hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩ := hΓc γ hγ
      exact ⟨ZP, hz, hz.le (Ideal.subset_span (Or.inl rfl)), hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩)

/-- Convenience specialization of `continued_marks_sing_bound_77` for smooth continued marks (`hOf := fun _ => F`). -/
theorem continued_marks_tw10b_77 {w_msg : I → K} {Γ Γc : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hΓc_sub : Γc ⊆ Γ)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γc, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (F Q1 : Row 4) (hF : Irreducible F) (hFt : 0 < (shape F).t) (hndvd : ¬ F ∣ Q1)
    {bF bQ1 : ℕ} (hFb : (shape F).b ≤ bF) (hQ1b : (shape Q1).b ≤ bQ1)
    (hΓc : ∀ γ ∈ Γc,
      ∃ (ZP : K1_13_6_3.JetIdeal) (hz : (intersectionIdeal F Q1).IsMinimalPrime ZP),
        toGeneric (separant F) ∉ ZP ∧
        Invariant F ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧
        atJet (separant F) (extend (s γ)) ≠ 0 ∧
        (∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
        (toGeneric (K1_13_6.membershipTest F) ∈ ZP ∨
          ∃ C : K1_13_6_3.JetIdeal,
            toGeneric (K1_13_6.membershipTest F) ∉ ZP ∧
            (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C ∧
            Invariant F C ∧ C ≤ markIdeal (extend (s γ)))) :
    Γc.card ≤ 2 * (1 + 2 * 133672 * (bF - 1)) * (bF * bQ1) + 2 * 133671 * (bF * bQ1) :=
  continued_marks_sing_bound_77 hm hΓc_sub BadPairs hBad hnot_g2 F Q1 hF hFt hndvd hFb hQ1b
    (fun _ => F) (fun _ _ => hFb) (fun γ hγ => by
      obtain ⟨ZP, hz, hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩ := hΓc γ hγ
      exact ⟨ZP, hz, hz.le (Ideal.subset_span (Or.inl rfl)), hsepZ, hinvZ, hZS, hsepS, hpq, hcase⟩)

end
end Koala6978.Jet4.Subcase2bSing
