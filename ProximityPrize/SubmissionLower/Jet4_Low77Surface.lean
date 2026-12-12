import ProximityPrize.SubmissionLower.Jet4_Low77Coeff
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGeom

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Jet4.Subcase2b
noncomputable section

open Polynomial MvPolynomial Finset
open P3 (I K node)
open K1_13 (Geom Row Shape shape InBox extend embed OrderAt atJet indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant intersectionIdeal divisorIdeal
  Invariant CanonicalChart markIdeal)
open Koala6978.Jet4.AlgGeo (exists_generators_maximalIdeal_of_height_le)
open Koala6978.Jet4.Descent (Messages6977 agreement6977 bankDegree6977 taylorLen77
  orderAtPrime mem_maxPow_orderAtPrime not_mem_maxPow_orderAtPrime_succ
  le_orderAtPrime_of_mem_maxPow orderAtPrime_ge_one_iff orderAtPrime_mul
  cycleLength_ge_mul_orderAtPrime canonical_chart_of_irred_on_noncyl
  branch_of_noncontinued_77 noncyl_comap3_height_le_one subcase2c_row1_bound
  ContinuedMark77 continued_marks_global_bound cutCycle_bounds_77)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000 maxOrder8000 primaryBox8000
  jetExponents8000 jetColumns8000 row4_8000_generic_layers_77)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq shape4_j_eq shape4_t_eq shape4_mul_eq
  linWeight MemSymbolicPower B_A)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000 chShape g0Box)
open Koala6978.Jet4.Subcase2bSound (Subcase2bCtx symPowSubmodule jetSubmodule8000
  shape4_three_t_le_j shape4_j_le_two_b_add_t)
open scoped BigOperators
open scoped Pointwise

/-- Unrounded mixed-volume price for a three-variable irreducible vanishing
on a noncontinued family. The geometric construction is from promoted
submission a4fbcd5d. Taking the actual two shape coordinates avoids the
lookup and its weight-560 limit. -/
theorem row3_g0_bound_exact_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface2b hm ZP (Γ_of ZP))
    (hcard2 : ∀ ZP ∈ T, 2 ≤ (Γ_of ZP).card)
    (g0 : GenJets) (hg0_irred : Irreducible g0) (hg0_t0 : (shape4 g0).t = 0)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo)
    (hbchar : (shape4 g0).b < K1.p) :
    let b := (shape4 g0).b
    let j := (shape4 g0).j
    1920 * (∑ ZP ∈ T, (Γ_of ZP).card) ≤
      B_A ⟨max (b+1) (max (j+1) 6), max (j+1) 6, 1⟩
        ⟨max (b+1) (j+1), j+1, 1⟩ ⟨max b j,j,0⟩ := by
  classical
  by_cases hT : T = ∅
  · subst hT; simp
  obtain ⟨ZP0, hZP0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  let gs0 := hgood ZP0 hZP0
  have hpair2 (ZP : Ideal GeoJets) (hZP : ZP ∈ T) :
      ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ ZP ≤ markIdeal (extend (s γ₁)) ∧ ZP ≤ markIdeal (extend (s γ₂)) := by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp (show 1 < (Γ_of ZP).card by have := hcard2 ZP hZP; omega)
    exact ⟨γ₁, (hgood ZP hZP).hΓ_sub hγ₁, γ₂, (hgood ZP hZP).hΓ_sub hγ₂, hne,
      (hgood ZP hZP).hΓ_on γ₁ hγ₁, (hgood ZP hZP).hΓ_on γ₂ hγ₂⟩
  -- Basic shape bounds: `2 ≤ j`, `j ≤ 2 * b`, `b + 5 * j ≤ 560`, `1 ≤ g0.degreeOf 2`!
  let _ : ZP0.IsPrime := gs0.hZ_prime
  have hnc0 := hnoncyl_of_invariant hm gs0.hZ_ht gs0.hF_mem gs0.hF_sep gs0.hF_inv (hpair2 ZP0 hZP0)
    g0 (hg0_mem ZP0 hZP0) hg0_irred.ne_zero
  set b := (shape4 g0).b
  set j := (shape4 g0).j
  have hj_ge2 : 2 ≤ j := hnc0.1
  have hj_le_2b : j ≤ 2 * b := by
    have := shape4_j_le_two_b_add_t g0; rw [hg0_t0] at this; omega
  -- Lift `g0` to primitive irreducible `G0 : Row 4`!
  obtain ⟨G0, u0, hG0_irred, hu0, htoGen_G0, hsupp_G0, hsh_G0⟩ := clearDenom_irred_genToRow4 hg0_irred
  have hG0_3 : G0.degreeOf 3 = 0 := by change (shape G0).t = 0; rw [hsh_G0]; exact hg0_t0
  have hG0_2_pos : 1 ≤ G0.degreeOf 2 := by
    by_contra h0
    have hG0_2 : G0.degreeOf 2 = 0 := by omega
    have hg0_2 : g0.degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← hsupp_G0, ← MvPolynomial.degreeOf_eq_sup]; exact hG0_2
    have hg0_3 : g0.degreeOf 3 = 0 := hg0_t0
    have hg0_1_lt : g0.degreeOf 1 < K1.p := by
      have h1 : g0.degreeOf 1 ≤ b := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
        have hle : m.sum (fun _ e => e) ≤ g0.totalDegree := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
        have hbe : g0.totalDegree = b := rfl
        omega
      have hp : b < K1.p := hbchar
      omega
    exact row2_impossible_on_invariant hm gs0.hZ_ht gs0.hF_mem gs0.hF_sep gs0.hF_inv (hpair2 ZP0 hZP0)
      hg0_irred.ne_zero (hg0_mem ZP0 hZP0) hg0_2 hg0_3 hg0_1_lt
  have hG0_2_lt_p : G0.degreeOf 2 < K1.p := by
    have h1 : G0.degreeOf 2 ≤ b := by
      rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
      have hle : m.sum (fun _ e => e) ≤ G0.totalDegree := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
      have hbe : G0.totalDegree = b := by change (shape G0).b = b; rw [hsh_G0]
      omega
    have hp : b < K1.p := hbchar
    omega
  -- `pderiv 2 g0 ≠ 0` and `IsRelPrime g0 (pderiv 2 g0)` (since `1 ≤ deg 2 g0 < K1.p` and `Irreducible g0`)!
  have hg0_2_eq : g0.degreeOf 2 = G0.degreeOf 2 := by
    rw [MvPolynomial.degreeOf_eq_sup, ← hsupp_G0, ← MvPolynomial.degreeOf_eq_sup]
  have hpd2_g0_ne : MvPolynomial.pderiv 2 g0 ≠ 0 := by
    have hne : g0.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0_irred.ne_zero
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image g0.support (fun u => u 2) hne
    have hm2 : m 2 = g0.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact le_antisymm (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm) (Finset.sup_le hmax)
    intro h0
    have hc := congrArg (fun U : GenJets => U.coeff (m - Finsupp.single (2 : Fin 4) 1)) h0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hadd : m - Finsupp.single (2 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 1 = m := by
      ext i; by_cases hi : i = 2
      · subst hi; simp; omega
      · simp [Finsupp.single_eq_of_ne hi]
    rw [hadd] at hc
    have hm2_ne : (((((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) + 1 : ℕ) : GenericField)) ≠ 0 := by
      have hval : ((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) + 1 = G0.degreeOf 2 := by
        simp; omega
      rw [hval]
      have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((G0.degreeOf 2 : ℕ) : Geom)) =
          ((G0.degreeOf 2 : ℕ) : GenericField) := by simp
      rw [← h1]
      refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
      refine Polynomial.C_ne_zero.mpr fun hz => ?_
      have hdvd := (CharP.cast_eq_zero_iff Geom K1.p (G0.degreeOf 2)).mp hz
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hm2_ne) hc
  have hrel_pd2 : IsRelPrime g0 (MvPolynomial.pderiv 2 g0) := by
    apply hg0_irred.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hpd2_g0_ne (by simp [hq, h])
    have hmul := Koala6978.Jet4.Subcase2bCore.weightedTotalDegree_mul_eq (Pi.single (2 : Fin 4) 1) hg0_irred.ne_zero hq0
    rw [← hq, MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_piSingle] at hmul
    have hlt := MvPolynomial.degreeOf_pderiv_le_sub_one (2 : Fin 4) g0
    omega
  -- For EVERY `ZP ∈ T`, `genToGeo (pderiv 2 g0) ∉ ZP` (by `noncyl_comap3_height_le_one` + `isRelPrime_genToGeo`!)
  have hpd2_not_Z (ZP : Ideal GeoJets) (hZP : ZP ∈ T) : genToGeo (MvPolynomial.pderiv 2 g0) ∉ ZP := by
    intro hmem
    let gs := hgood ZP hZP
    let _ : ZP.IsPrime := gs.hZ_prime
    have hht3 := noncyl_comap3_height_le_one gs.hZ_prime gs.hZ_ht gs.hF_mem gs.hF_sep
    let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
    let Z3 := ZP.comap incl3
    have hZ3p : Z3.IsPrime := Ideal.comap_isPrime incl3 ZP
    let proj3 : GeoJets →+* MvPolynomial (Fin 3) GeoField :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 (fun i => MvPolynomial.X i))
    have hincl_proj (U : GeoJets) (hU3 : U.degreeOf 3 = 0) : incl3 (proj3 U) = U := by
      conv_rhs => rw [U.as_sum]
      conv_lhs => rw [U.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm3 : m 3 = 0 := by
        have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
      have hproj_m : proj3 (MvPolynomial.monomial m (U.coeff m)) =
          MvPolynomial.C (U.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
        dsimp only [proj3]
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
        change MvPolynomial.C (U.coeff m) * (Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 0) ^ m 0 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 1) ^ m 1 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 2) ^ m 2 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.last 3) ^ m 3) = _
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hm3, pow_zero, mul_one]
      rw [hproj_m, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      simp only [incl3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four, hm3, pow_zero, mul_one]
      rfl
    have hg0_geo3 : (genToGeo g0).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, support_genToGeo, ← MvPolynomial.degreeOf_eq_sup]; exact hg0_t0
    have hpd2_geo3 : (genToGeo (MvPolynomial.pderiv 2 g0)).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, support_genToGeo, ← MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hg0_t0.le)
    let a3 := proj3 (genToGeo g0)
    let b3 := proj3 (genToGeo (MvPolynomial.pderiv 2 g0))
    have ha3_Z3 : a3 ∈ Z3 := by change incl3 a3 ∈ ZP; rw [hincl_proj _ hg0_geo3]; exact hg0_mem ZP hZP
    have hb3_Z3 : b3 ∈ Z3 := by change incl3 b3 ∈ ZP; rw [hincl_proj _ hpd2_geo3]; exact hmem
    have ha3_ne : a3 ≠ 0 := fun h0 => hg0_irred.ne_zero (genToGeo_injective
      (by rw [← hincl_proj _ hg0_geo3]; change incl3 a3 = genToGeo 0; rw [h0, map_zero, map_zero]))
    have hex_p3 : ∃ p3 : MvPolynomial (Fin 3) GeoField, Prime p3 ∧ p3 ∣ a3 ∧ p3 ∈ Z3 := by
      have hgen : ∀ x : MvPolynomial (Fin 3) GeoField, x ≠ 0 → x ∈ Z3 → ∃ p3, Prime p3 ∧ p3 ∣ x ∧ p3 ∈ Z3 := by
        intro x hx0 hxZ
        induction x using UniqueFactorizationMonoid.induction_on_prime with
        | h₁ => exact (hx0 rfl).elim
        | h₂ u hu => exact (hZ3p.ne_top (Z3.eq_top_of_isUnit_mem hxZ hu)).elim
        | h₃ c p hc0 hp ih =>
          rcases hZ3p.mem_or_mem hxZ with hpZ | hcZ
          · exact ⟨p, hp, dvd_mul_right p c, hpZ⟩
          · obtain ⟨q, hq, hqc, hqZ⟩ := ih hc0 hcZ
            exact ⟨q, hq, hqc.trans (dvd_mul_left c p), hqZ⟩
      exact hgen a3 ha3_ne ha3_Z3
    obtain ⟨p3, hp3, hp3_a3, hp3_Z3⟩ := hex_p3
    have hp3_eq : Ideal.span {p3} = Z3 := by
      let _ := hZ3p
      have hp3_p : (Ideal.span {p3}).IsPrime := (Ideal.span_singleton_prime hp3.ne_zero).mpr hp3
      have hle : Ideal.span {p3} ≤ Z3 := (Ideal.span_singleton_le_iff_mem _).mpr hp3_Z3
      by_contra hne
      have hlt1 : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {p3} :=
        lt_of_le_of_ne bot_le fun h0 => hp3.ne_zero (Ideal.mem_bot.mp (h0.symm ▸ Ideal.mem_span_singleton_self p3))
      have hlt2 : Ideal.span {p3} < Z3 := lt_of_le_of_ne hle hne
      have h1 := Ideal.height_strict_mono_of_isPrime hlt1
      have h2 := Ideal.height_strict_mono_of_isPrime hlt2
      have hbot0 : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)).height = 0 := by
        exact Ideal.height_bot
      rw [hbot0] at h1
      have hge2 : (2 : ℕ∞) ≤ Z3.height := by
        cases hq : (Ideal.span {p3}).height with
        | top => rw [hq] at h2; exact absurd h2 (not_lt.mpr le_top)
        | coe k =>
          cases hz : Z3.height with
          | top => exact le_top
          | coe m => rw [hq] at h1; rw [hq, hz] at h2; norm_cast at h1 h2 ⊢; omega
      exact absurd (hge2.trans hht3) (by decide)
    have hp3_b3 : p3 ∣ b3 := Ideal.mem_span_singleton.mp (hp3_eq ▸ hb3_Z3)
    have hincl_p3_nu : ¬ IsUnit (incl3 p3) := by
      intro hu
      have h1 := hu.map proj3
      have hpi : proj3 (incl3 p3) = p3 := by
        have hgen : ∀ u : MvPolynomial (Fin 3) GeoField, proj3 (incl3 u) = u := by
          intro u
          induction u using MvPolynomial.induction_on with
          | C c =>
            change proj3 (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (MvPolynomial.C c)) = MvPolynomial.C c
            simp [proj3, MvPolynomial.rename_C]
          | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
          | mul_X x i ihx =>
            rw [map_mul, map_mul, ihx]
            congr 1
            change proj3 (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (MvPolynomial.X i)) = MvPolynomial.X i
            simp [proj3, MvPolynomial.rename_X, Fin.lastCases_castSucc]
        exact hgen p3
      rw [hpi] at h1
      exact hp3.not_isUnit h1
    have hd1 : incl3 p3 ∣ genToGeo g0 := by rw [← hincl_proj _ hg0_geo3]; exact map_dvd incl3 hp3_a3
    have hd2 : incl3 p3 ∣ genToGeo (MvPolynomial.pderiv 2 g0) := by
      rw [← hincl_proj _ hpd2_geo3]; exact map_dvd incl3 hp3_b3
    exact hincl_p3_nu (isRelPrime_genToGeo hg0_irred.ne_zero hpd2_g0_ne hrel_pd2 hd1 hd2)
  -- Build `H := partialFlow G0`, `h_gen := toGen H`: linear in `X 3` with leading coeff `3 * C u0 * pderiv 2 g0`!
  let H : Row 4 := K1_13_6.partialFlow G0
  let h_gen : GenJets := toGen H
  -- Compute `H = R_H + C (C 3) * X 3 * pderiv 2 G0` where `R_H.degreeOf 3 = 0`!
  let R_H : Row 4 := K1_13_6.coefficientDerivative G0 +
    MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 G0 +
    MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 G0
  have hH_eq : H = R_H + MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X 3 * MvPolynomial.pderiv 2 G0 := by
    dsimp only [H, R_H]
    unfold K1_13_6.partialFlow
    rw [Fin.sum_univ_three]
    have hcast2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hsucc2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    simp only [hcast2, hsucc2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.zero_add, Nat.reduceAdd,
      Nat.cast_one, Nat.cast_ofNat]
    rw [← add_assoc, ← add_assoc]
  have hRH_deg3 : R_H.degreeOf 3 = 0 := by
    have hcd3 : (K1_13_6.coefficientDerivative G0).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
      unfold K1_13_6.coefficientDerivative at hm
      obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
      have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) hu
      rw [← MvPolynomial.degreeOf_eq_sup, hG0_3] at hle; rw [h1]; omega
    dsimp only [R_H]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ?_ ?_))
    · refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le hcd3.le ?_)
      refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
      have h2' := (MvPolynomial.degreeOf_pderiv_le (0 : Fin 4) 3 G0).trans hG0_3.le
      omega
    · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
      have h2' := (MvPolynomial.degreeOf_pderiv_le (1 : Fin 4) 3 G0).trans hG0_3.le
      omega
  have hpd2_G0_deg3 : (MvPolynomial.pderiv (2 : Fin 4) G0).degreeOf 3 = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hG0_3.le)
  -- Shape bounds on `H` (`b ≤ b + 1`, `j ≤ j + 1`, `t = 1`)!
  have hH_shape : (shape4 h_gen).b ≤ b + 1 ∧ (shape4 h_gen).j ≤ j + 1 ∧ (shape4 h_gen).t = 1 := by
    have hsh_eq : shape4 h_gen = shape H := shape4_toGen H
    rw [hsh_eq]
    have hG0_b : G0.totalDegree = b := by change (shape G0).b = b; rw [hsh_G0]
    have hG0_j : indexDegree G0 = j := by change (shape G0).j = j; rw [hsh_G0]
    have hdeg_le_b : H.totalDegree ≤ b + 1 := by
      have hcd_b : (K1_13_6.coefficientDerivative G0).totalDegree ≤ b := by
        rw [← hG0_b]; unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun m hm => ?_
        unfold K1_13_6.coefficientDerivative at hm
        obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
        exact h1 ▸ Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hu
      have hterm_b (c : Geom) (i k : Fin 4) :
          (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X k * MvPolynomial.pderiv i G0 : Row 4).totalDegree ≤ b + 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X k : Row 4).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        have h2 : (MvPolynomial.pderiv i G0).totalDegree ≤ b := by
          rw [← hG0_b]; unfold MvPolynomial.totalDegree
          refine Finset.sup_le fun m hm => ?_
          have hmem : m + Finsupp.single i 1 ∈ G0.support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
          have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hmem
          have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
            fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
          omega
        omega
      rw [hH_eq]; dsimp only [R_H]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (hcd_b.trans (Nat.le_succ b)) (hterm_b 1 0 1)))
          (hterm_b 2 1 2)))
        (hterm_b 3 2 3))
    have hdeg_le_j : indexDegree H ≤ j + 1 := by
      have hwt_add (U V : Row 4) : indexDegree (U + V) ≤ max (indexDegree U) (indexDegree V) := by
        unfold indexDegree; refine Finset.sup_le fun m hm => ?_
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact le_max_of_le_left (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) h1)
        · exact le_max_of_le_right (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) h2)
      have hcd_j : indexDegree (K1_13_6.coefficientDerivative G0) ≤ j := by
        rw [← hG0_j]; unfold indexDegree
        refine Finset.sup_le fun m hm => ?_
        unfold K1_13_6.coefficientDerivative at hm
        obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
        exact h1 ▸ Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hu
      have hterm_j (c : Geom) (i : Fin 3) :
          indexDegree (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc G0 : Row 4) ≤ j + 1 := by
        rw [← hG0_j]; unfold indexDegree
        refine Finset.sup_le fun m hm => ?_
        obtain ⟨a, ha, d, hd, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
        obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
        have ha1_0 : a1 = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset ha1)
        have ha2_x : a2 = Finsupp.single i.succ 1 := by rw [MvPolynomial.support_X] at ha2; exact Finset.mem_singleton.mp ha2
        subst ha1_0; subst ha2_x; simp only [zero_add]
        have hmem : d + Finsupp.single i.castSucc 1 ∈ G0.support := by
          rw [MvPolynomial.mem_support_iff] at hd ⊢; rw [MvPolynomial.coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
        have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hmem
        have hs1 : (Finsupp.single i.succ 1 + d).sum (fun k a => k.val * a) =
            d.sum (fun k a => k.val * a) + i.succ.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
          fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
        have hs2 : (d + Finsupp.single i.castSucc 1).sum (fun k a => k.val * a) =
            d.sum (fun k a => k.val * a) + i.castSucc.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
          fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
        have hval : i.succ.val = i.castSucc.val + 1 := Fin.val_succ i
        rw [hs2] at hle; rw [hs1]; omega
      rw [hH_eq]; dsimp only [R_H]
      exact (hwt_add _ _).trans (max_le
        ((hwt_add _ _).trans (max_le
          ((hwt_add _ _).trans (max_le (hcd_j.trans (Nat.le_succ j)) (hterm_j 1 0)))
          (hterm_j 2 1)))
        (hterm_j 3 2))
    have hdeg_t1 : H.degreeOf 3 = 1 := by
      have hle1 : H.degreeOf 3 ≤ 1 := by
        rw [hH_eq]
        refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (by omega) ?_)
        refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X (3 : Fin 4) : Row 4).degreeOf 3 ≤ 1 :=
          (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; simp)
        omega
      have hge1 : 1 ≤ H.degreeOf 3 := by
        have hpd2_G0_ne : MvPolynomial.pderiv (2 : Fin 4) G0 ≠ 0 := by
          intro h0
          have h1 : toGen (MvPolynomial.pderiv (2 : Fin 4) G0) = 0 := by rw [h0, map_zero]
          have h2 : toGen (MvPolynomial.pderiv (2 : Fin 4) G0) = MvPolynomial.C u0 * MvPolynomial.pderiv (2 : Fin 4) g0 := by
            change MvPolynomial.map _ (MvPolynomial.pderiv 2 G0) = _
            rw [← MvPolynomial.pderiv_map]
            change MvPolynomial.pderiv 2 (toGen G0) = _
            rw [htoGen_G0, Derivation.leibniz, MvPolynomial.pderiv_C]; simp [smul_eq_mul, mul_comm]
          rw [h2] at h1
          exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hu0) hpd2_g0_ne h1
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpd2_G0_ne
        have hm3 : m 3 = 0 := by
          have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
          rw [← MvPolynomial.degreeOf_eq_sup, hpd2_G0_deg3] at this; omega
        have hmem_H : m + Finsupp.single (3 : Fin 4) 1 ∈ H.support := by
          rw [MvPolynomial.mem_support_iff, hH_eq, MvPolynomial.coeff_add]
          have hR0 : R_H.coeff (m + Finsupp.single (3 : Fin 4) 1) = 0 := by
            apply MvPolynomial.notMem_support_iff.mp; intro hmr
            have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hmr
            rw [← MvPolynomial.degreeOf_eq_sup, hRH_deg3] at hle
            have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
            omega
          rw [hR0, zero_add, mul_assoc, MvPolynomial.coeff_C_mul]
          have hX3 : (MvPolynomial.X (3 : Fin 4) * MvPolynomial.pderiv (2 : Fin 4) G0).coeff (m + Finsupp.single 3 1) =
              (MvPolynomial.pderiv (2 : Fin 4) G0).coeff m := by
            rw [mul_comm, MvPolynomial.coeff_mul_X]
          rw [hX3]
          have h3_ne : (Polynomial.C (3 : Geom) : Polynomial Geom) ≠ 0 := by
            refine Polynomial.C_ne_zero.mpr fun hz => ?_
            have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp hz
            have := Nat.le_of_dvd (by decide) hdvd; exact absurd this (by decide)
          exact mul_ne_zero h3_ne (MvPolynomial.mem_support_iff.mp hm)
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hmem_H
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      exact le_antisymm hle1 hge1
    exact ⟨hdeg_le_b, hdeg_le_j, hdeg_t1⟩
  have hh_ne : h_gen ≠ 0 := fun h0 => by
    have := hH_shape.2.2; rw [h0, Koala6978.Jet4.Subcase2bSound.shape4_zero] at this; exact absurd this (by decide)
  -- Factor `h_gen` in the UFD `GenJets`: pick the UNIQUE irreducible `g1 ∣ h_gen` with `(shape4 g1).t = 1`!
  -- Every other factor `q` has `(shape4 q).t = 0` and divides `pderiv 2 g0`, so `genToGeo q ∉ ZP` for ALL `ZP ∈ T`!
  have hlead_eq : MvPolynomial.pderiv 3 h_gen = MvPolynomial.C (3 * u0) * MvPolynomial.pderiv 2 g0 := by
    have h1 : MvPolynomial.pderiv 3 h_gen = toGen (MvPolynomial.pderiv 3 H) := by
      change MvPolynomial.pderiv 3 (MvPolynomial.map _ H) = MvPolynomial.map _ (MvPolynomial.pderiv 3 H)
      exact MvPolynomial.pderiv_map
    have hpd3_RH : MvPolynomial.pderiv 3 R_H = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : R_H.coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup, hRH_deg3] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    have hpd3_pd2 : MvPolynomial.pderiv 3 (MvPolynomial.pderiv 2 G0) = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : (MvPolynomial.pderiv 2 G0).coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup, hpd2_G0_deg3] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    have hpd3_H : MvPolynomial.pderiv 3 H = MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.pderiv 2 G0 := by
      rw [hH_eq, map_add, hpd3_RH, zero_add, Derivation.leibniz, Derivation.leibniz,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, hpd3_pd2]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]; exact mul_comm _ _
    rw [h1, hpd3_H, map_mul]
    have h2 : toGen (MvPolynomial.pderiv 2 G0) = MvPolynomial.C u0 * MvPolynomial.pderiv 2 g0 := by
      change MvPolynomial.map _ (MvPolynomial.pderiv 2 G0) = _
      rw [← MvPolynomial.pderiv_map]; change MvPolynomial.pderiv 2 (toGen G0) = _
      rw [htoGen_G0, Derivation.leibniz, MvPolynomial.pderiv_C]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    have h3c : toGen (MvPolynomial.C (Polynomial.C (3 : Geom))) = MvPolynomial.C (3 : GenericField) := by
      simp [toGen, Polynomial.C_ofNat, map_ofNat]
    rw [h3c, h2, ← mul_assoc, ← MvPolynomial.C_mul]
  -- Extract irreducible `g1 ∣ h_gen` with `(shape4 g1).t = 1` and complementary `q_rem` (`h_gen = g1 * q_rem`, `(shape4 q_rem).t = 0`)!
  have hex_fac : ∀ f : GenJets, f ≠ 0 → (shape4 f).t = 1 →
      ∃ g1 q_rem : GenJets, Irreducible g1 ∧ (shape4 g1).t = 1 ∧ f = g1 * q_rem ∧ (shape4 q_rem).t = 0 := by
    intro f hf0
    induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hf0 rfl).elim
    | h₂ u hu =>
      intro ht1
      rw [Koala6978.Jet4.Subcase2bSound.shape4_eq_zero_of_isUnit hu] at ht1
      exact absurd ht1 (by decide)
    | h₃ a p ha0 hp ih =>
      intro ht1
      have hmul := shape4_mul_eq hp.ne_zero ha0
      rw [ht1] at hmul
      by_cases hp1 : (shape4 p).t = 1
      · exact ⟨p, a, hp.irreducible, hp1, rfl, by omega⟩
      · have hp0 : (shape4 p).t = 0 := by omega
        have ha1 : (shape4 a).t = 1 := by omega
        obtain ⟨g1, q_rem, hg1, hg1t, rfl, hqt⟩ := ih ha0 ha1
        refine ⟨g1, p * q_rem, hg1, hg1t, by ring, ?_⟩
        have hq0 : q_rem ≠ 0 := fun h => ha0 (by simp [h])
        have hm := shape4_mul_eq hp.ne_zero hq0
        omega
  obtain ⟨g1, q_rem, hg1_irred, hg1_t1, hh_fac, hq_t0⟩ := hex_fac h_gen hh_ne hH_shape.2.2
  have hq_ne : q_rem ≠ 0 := fun h => hh_ne (by simp [hh_fac, h])
  have hg1_shape : (shape4 g1).b ≤ b + 1 ∧ (shape4 g1).j ≤ j + 1 ∧ (shape4 g1).t = 1 := by
    have hmul := shape4_mul_eq (k := GenericField) hg1_irred.ne_zero hq_ne
    rw [← hh_fac] at hmul
    exact ⟨by omega, by omega, hg1_t1⟩
  -- `q_rem ∣ MvPolynomial.pderiv 3 h_gen = C (3 * u0) * pderiv 2 g0`, so `genToGeo q_rem ∉ ZP` for ALL `ZP ∈ T`!
  have hq_dvd_pd3 : q_rem ∣ MvPolynomial.pderiv 3 h_gen := by
    have hpd3_q : MvPolynomial.pderiv 3 q_rem = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : q_rem.coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        change _ ≤ (shape4 q_rem).t at hle; rw [hq_t0] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    rw [hh_fac, Derivation.leibniz, hpd3_q, smul_zero, zero_add, smul_eq_mul]
    exact dvd_mul_right q_rem _
  have hg1_mem : ∀ ZP ∈ T, g1 ∈ ZP.comap genToGeo := by
    intro ZP hZP
    let gs := hgood ZP hZP
    let _ : ZP.IsPrime := gs.hZ_prime
    have hG0_Z : toGeneric G0 ∈ ZP := by
      rw [← genToGeo_comp_toGen, htoGen_G0, map_mul]
      exact ZP.mul_mem_left _ (hg0_mem ZP hZP)
    have hH_Z : toGeneric H ∈ ZP := partialFlow_mem_of_invariant gs.hF_sep gs.hF_inv hG0_Z hG0_3
    have hh_Z : genToGeo h_gen ∈ ZP := by simpa only [h_gen, genToGeo_comp_toGen] using hH_Z
    rw [hh_fac, map_mul] at hh_Z
    have hq_not_Z : genToGeo q_rem ∉ ZP := by
      intro hqZ
      obtain ⟨w_q, hw_q⟩ := hq_dvd_pd3
      have hpd3_Z : genToGeo (MvPolynomial.pderiv 3 h_gen) ∈ ZP := by
        rw [hw_q, map_mul]; exact ZP.mul_mem_right _ hqZ
      rw [hlead_eq, map_mul] at hpd3_Z
      have h3u_ne : (3 : GenericField) * u0 ≠ 0 := by
        refine mul_ne_zero ?_ hu0
        have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((3 : ℕ) : Geom)) = (3 : GenericField) := by simp [Polynomial.C_ofNat, map_ofNat]
        rw [← h1]
        refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
        refine Polynomial.C_ne_zero.mpr fun hz => ?_
        have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp hz
        have := Nat.le_of_dvd (by decide) hdvd; exact absurd this (by decide)
      have hc_not_Z : genToGeo (MvPolynomial.C (3 * u0)) ∉ ZP := by
        simp only [genToGeo, MvPolynomial.map_C]
        intro hmem
        exact gs.hZ_prime.ne_top (ZP.eq_top_of_isUnit_mem hmem
          ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr h3u_ne)).map MvPolynomial.C))
      exact hpd2_not_Z ZP hZP ((gs.hZ_prime.mem_or_mem hpd3_Z).resolve_left hc_not_Z)
    exact (gs.hZ_prime.mem_or_mem hh_Z).resolve_right hq_not_Z
  -- `IsRelPrime g1 g0` (since `Irreducible g1`, `t(g1) = 1`, `t(g0) = 0`)!
  have hrel_10 : IsRelPrime g1 g0 := by
    apply hg1_irred.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hg0_irred.ne_zero (by rw [h, mul_zero] at hq; exact hq)
    have hmul := shape4_mul_eq (k := GenericField) hg1_irred.ne_zero hq0
    rw [← hq] at hmul; omega
  let bHi := b
  let jHi := j
  have hb_le : b ≤ bHi := le_rfl
  have hj_le : j ≤ jHi := le_rfl
  let g0_box : Shape := ⟨max (bHi + 1) (max (jHi + 1) 6), max (jHi + 1) 6, 1⟩
  have hbent := bent_mixed_weighted_77 hm T Γ_of hgood g0_box g1 hg1_irred
    (by omega) (by rw [hg1_t1]; decide) hg1_mem
    ⟨by dsimp only [g0_box]; omega, by dsimp only [g0_box]; omega, by dsimp only [g0_box]; omega⟩
    (by dsimp only [g0_box]; omega) (by dsimp only [g0_box]; omega) (by dsimp only [g0_box]; omega)
    g1 g0 hg1_irred.ne_zero hg0_irred.ne_zero hrel_10
  -- Monotonicity of `B_A` from `(chShape (shape4 g1), chShape (shape4 g0))` to `(p1_hi, p2_hi)`!
  have hmono : B_A g0_box (chShape (shape4 g1)) (chShape (shape4 g0)) ≤
      B_A g0_box ⟨max (bHi + 1) (jHi + 1), jHi + 1, 1⟩ ⟨max bHi jHi, jHi, 0⟩ := by
    apply Koala6978.Jet4.Subcase2bCore.B_A_mono
    · dsimp only [g0_box]; omega
    · dsimp only [g0_box]; omega
    · dsimp only [g0_box]; omega
    · exact ⟨le_max_right _ _, shape4_three_t_le_j g0⟩
    · exact ⟨le_max_right _ _, by change 3 * 1 ≤ jHi + 1; omega⟩
    · exact ⟨by simp only [chShape]; omega, by simp only [chShape]; omega, by simp only [chShape]; omega⟩
    · exact ⟨by simp only [chShape]; omega, by simp only [chShape]; omega, by simp only [chShape]; omega⟩
  -- For every `ZP ∈ T`, `orderAtPrimeGen0 (ZP.comap genToGeo) g1 ≥ 1` and `orderAtPrimeGen0 ... g0 ≥ 1`!
  have hsum_le : (∑ ZP ∈ T, (Γ_of ZP).card) ≤
      ∑ ZP ∈ T, orderAtPrimeGen0 (ZP.comap genToGeo) g1 * orderAtPrimeGen0 (ZP.comap genToGeo) g0 * (Γ_of ZP).card := by
    refine Finset.sum_le_sum fun ZP hZP => ?_
    haveI : ZP.IsPrime := (hgood ZP hZP).hZ_prime
    haveI : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
    rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
    have h1 := orderAtPrimeGen_pos_of_mem (P := ZP.comap genToGeo) (hg1_mem ZP hZP) hg1_irred.ne_zero
    have h2 := orderAtPrimeGen_pos_of_mem (P := ZP.comap genToGeo) (hg0_mem ZP hZP) hg0_irred.ne_zero
    have hmul : 1 ≤ orderAtPrimeGen (ZP.comap genToGeo) g1 * orderAtPrimeGen (ZP.comap genToGeo) g0 :=
      Nat.mul_pos h1 h2
    calc (Γ_of ZP).card = 1 * (Γ_of ZP).card := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hmul
  exact ((Nat.mul_le_mul_left 1920 hsum_le).trans hbent).trans hmono

end
end Koala6978.Jet4.Subcase2b
namespace Koala6977.Low.Surface

open Finset MvPolynomial Koala6977.Low.Last Koala6977.Low.Projection
open K1 (I K)
open K1_13 (extend)
open K1_13_6 (GenericField GeoJets separant toGeneric)
open Koala6978.Jet4.Subcase2b Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Descent (Messages6977)

noncomputable abbrev P (z : Ideal GeoJets) : Ideal GenJets := z.comap genToGeo
noncomputable abbrev Q (z : Ideal GeoJets) : Ideal (Coeff GenericField) := (P z).comap incl.toRingHom

theorem prime_of_good {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    {hm : Messages6977 w Γ s} {z : Ideal GeoJets} {marks : Finset K}
    (gs : GoodSurface2b hm z marks) : (P z).IsPrime := by
  let _ := gs.hZ_prime
  exact Ideal.comap_isPrime _ _

private theorem f_mem {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    {hm : Messages6977 w Γ s} {z : Ideal GeoJets} {marks : Finset K}
    (gs : GoodSurface2b hm z marks) :
    toGen gs.F ∈ P z ∧ toGen (separant gs.F) ∉ P z := by
  have e (f : K1_13.Row 4) : genToGeo (toGen f) = toGeneric f := MvPolynomial.map_map _ _ f
  change genToGeo (toGen gs.F) ∈ z ∧ genToGeo (toGen (separant gs.F)) ∉ z
  simpa only [e] using And.intro gs.hF_mem gs.hF_sep

theorem surface_divisibility {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (T : Finset (Ideal GeoJets)) (marks : Ideal GeoJets → Finset K)
    (hgood : ∀ z ∈ T, GoodSurface2b hm z (marks z)) :
    let hp := fun z hz => prime_of_good (hgood z hz)
    (∀ (f : GenJets), f ≠ 0 → f.degreeOf 3 < K1.p → ∀ r,
      f ∈ symPowSubmodule T P hp r → r ≤ f.degreeOf 3) ∨
    ∃ gen : Ideal (Coeff GenericField) → Coeff GenericField,
      (∀ q ∈ T.image Q, Prime (gen q) ∧ q = Ideal.span {gen q}) ∧
      (∀ z ∈ T, incl (∏ q ∈ T.image Q, gen q) ∈ P z) ∧
      (∀ (f : GenJets), f ≠ 0 → f.degreeOf 3 < K1.p → ∀ r,
        f ∈ symPowSubmodule T P hp r → (∏ q ∈ T.image Q, gen q)^(r-f.degreeOf 3) ∣ (pres f).leadingCoeff) := by
  classical
  let _ : Fact K1.p.Prime := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
  let hp := fun z hz => prime_of_good (hgood z hz)
  have hh z (hz : z ∈ T) : (P z).height = 2 :=
    (height_comap_genToGeo_eq (hgood z hz).hZ_prime).trans (hgood z hz).hZ_ht
  let v := fun z => orderAtPrimeGen0 (P z)
  have ht z (hz : z ∈ T) : (Q z).height ≤ 1 := by
    let _ := hp z hz
    let gs := hgood z hz
    have ⟨hF,hs⟩ := f_mem gs
    apply contraction_height _ (hh z hz).le hF
    change MvPolynomial.pderiv 3 (MvPolynomial.map (algebraMap (Polynomial K1_13.Geom) GenericField) gs.F) ∉ P z
    rw [MvPolynomial.pderiv_map]
    exact hs
  have hv z (hz : z ∈ T) (r : ℕ) (f : GenJets) (hf : f ≠ 0)
      (hs : f ∈ symPowSubmodule T P hp r) : r ≤ v z f := by
    let _ := hp z hz
    unfold v
    rw [orderAtPrimeGen0_of_isPrime]
    exact orderAtPrimeGen_ge_of_mem_symPow _ r f hf (hs z hz)
  have res := projection_witness T P v hp ht
    (fun z hz f hf => by
      let _ := hp z hz
      simpa [v,orderAtPrimeGen0_of_isPrime] using orderAtPrimeGen_zero_of_not_mem _ hf)
    (fun z hz a b ha hb => by
      let _ := hp z hz
      simpa [v,orderAtPrimeGen0_of_isPrime] using orderAtPrimeGen_mul _ (hh z hz) ha hb)
    (fun z hz f hf ht => by
      let _ := hp z hz
      have ⟨hF,hs⟩ := f_mem (hgood z hz)
      simpa [v,orderAtPrimeGen0_of_isPrime] using orderAtPrimeGen_row3_le_one (hh z hz) hF hs hf ht)
    (fun z hz f hf hd => by
      let _ := hp z hz
      simpa [v,orderAtPrimeGen0_of_isPrime] using orderAtPrimeGen_pderiv_ge _ 3 hf hd) K1.p
  rcases res with h | ⟨a,ha,hmem,hdiv⟩
  · exact Or.inl fun f hf ht r hs => h f hf ht r (fun z hz => hv z hz r f hf hs)
  · exact Or.inr ⟨a,ha,hmem,fun f hf ht r hs => hdiv f hf ht r (fun z hz => hv z hz r f hf hs)⟩

/-- Actual mark mass is grouped into disjoint fibers of the three-variable
contraction. The mixed-volume chart is used once per distinct generator. -/
theorem mass_fiber {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (T : Finset (Ideal GeoJets)) (marks : Ideal GeoJets → Finset K)
    (hgood : ∀ z ∈ T, GoodSurface2b hm z (marks z)) (hcard : ∀ z ∈ T, 2 ≤ (marks z).card)
    (gen : Ideal (Coeff GenericField) → Coeff GenericField)
    (hgen : ∀ q ∈ T.image Q, Prime (gen q) ∧ q = Ideal.span {gen q})
    (q : Ideal (Coeff GenericField)) (hq : q ∈ T.image Q)
    (hbchar : (shape4 (incl (gen q))).b < K1.p) :
    let b := (shape4 (incl (gen q))).b
    let j := (shape4 (incl (gen q))).j
    1920 * (∑ z ∈ T.filter (fun z => Q z = q), (marks z).card) ≤
      B_A ⟨max (b+1) (max (j+1) 6),max (j+1) 6,1⟩ ⟨max (b+1) (j+1),j+1,1⟩ ⟨max b j,j,0⟩ := by
  classical
  have ⟨ha,hqeq⟩ := hgen q hq
  apply row3_g0_bound_exact_77 hm _ marks
    (fun z hz => hgood z (mem_filter.mp hz).1) (fun z hz => hcard z (mem_filter.mp hz).1)
    _ (incl_irreducible ha) (incl_last _) _ hbchar
  intro z hz
  change gen q ∈ Q z
  rw [(mem_filter.mp hz).2]
  apply (congrArg (fun I : Ideal _ => gen q ∈ I) hqeq).mpr
  exact Ideal.subset_span (Set.mem_singleton _)

end Koala6977.Low.Surface
