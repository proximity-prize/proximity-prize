import ProximityPrize.SubmissionLower.Jet4_Subcase2b5DCutA
import ProximityPrize.SubmissionLower.Jet4_Subcase2b5DCutB

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

/-!
# Generalized 5D BKK 4-Cuts (`bvpPoly` & `enextPoly`/`enextNextPoly`) (`Jet4_Subcase2b5DCut`)

Split from `Jet4_Subcase2b5D.lean` to keep per-module compilation time and RSS low.
Provides:
1. `bkk_4cut_gen_5D_bvp`: Unconditional generalized 5D `bvpPoly` 4-cut (`mainSharedCostBvp`).
2. `bkk_4cut_gen_5D_enext`: Generalized 5D `enextPoly`/`enextNextPoly` 4-cut (`mainSharedCostEnx`).
3. `bkk_4cut_bvp_5D_gen`: Pure-singular / general `bvpPoly` 4-cut.
-/

namespace Koala6978.Jet4.Subcase2b5D

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp)
open K1_13_6 (GeoJets GeoField GenericField toGeneric separant intersectionIdeal cycleLength
  divisorIdeal markIdeal Invariant)
open K1_13_6_2_4 (pointIdeal cylinder sectionIdeal oldEmbedding OfDim DimLE LengthAt)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder VanishesTo exists_minimal_proper_hasse_cut
  hasseDeriv_map orderAt_hasseDeriv mem_maximalIdeal_pow_of_vanishesTo
  principalCut_cycleLength_ge)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 bjhAdd bjhScale bjhMix Allowed3
  bjhLiftedCap capFamily6 zero_mem6 mixedDegree6 mixedDegree6_nonneg
  properCut6 divisorBound6 cycleComparison6 ambient_budget6)
open Koala6978.Jet4.Subcase2bRoute (enextPoly enextPoly_allowed3 evalAlg5_enextPoly_eq_zero
  enextPoly_mem_iff_membershipTest_mem bvpPoly bvpPoly_allowed3 evalAlg5_bvpPoly_iff)
open Koala6978.Jet4.Descent (Messages6977 evalAlg5 jetPoint5Alg toAlg5 liftRow4To5 flowRow4To5
  cutCycle_bounds_77 allowed3_mono allowed3_hasseDeriv allowed3Row5_mono
  allowed3Row5_liftRow4To5 allowed3Row5_flowRow4To5 atJet_flowRow4To5
  cycleLength_intersection_ge_of_vanishesTo hasseDeriv_comp_vanishesTo
  nodeCapacity_count_77 errors6977 incidenceGap6977)
open Koala6978.Jet4.Subcase2bCase2a (mixedDegree6_scale_slot3 mixedDegree6_add_scale_slot3)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast bjhMixFast_eq cdivNat bvpTerm enxTerm mainSharedCostBvp mainSharedCostEnx)
open MvPolynomial (affineDegree affineDegree_nonneg)
open scoped BigOperators

private theorem flowRow4To5_toAlg5_eq_cut (f : Row 4) :
    toAlg5 (toGenericField5 (flowRow4To5 f)) =
      oldEmbedding (toGeneric (K1_13_6.partialFlow f)) +
      MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant f)) * MvPolynomial.X (4 : Fin 5) := by
  have hdecomp : flowRow4To5 f =
      liftRow4To5 (K1_13_6.partialFlow f) +
      MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) := by
    unfold flowRow4To5 Koala6978.Jet4.AlgGeo.partialFlow5 K1_13_6.partialFlow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
    have hpderiv_lift : ∀ (i : Fin 4) (P : Row 4),
        MvPolynomial.pderiv i.castSucc (liftRow4To5 P) = liftRow4To5 (MvPolynomial.pderiv i P) := by
      intro i P; induction P using MvPolynomial.induction_on with
      | C c => simp [liftRow4To5]
      | add p q ihp ihq => simp only [liftRow4To5, map_add] at ihp ihq ⊢; rw [ihp, ihq]
      | mul_X p j ih =>
        simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Derivation.leibniz,
          MvPolynomial.pderiv_X, smul_eq_mul] at ih ⊢
        rw [ih]; by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective 4 h)
          simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
    have hcd : Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f) =
        liftRow4To5 (K1_13_6.coefficientDerivative f) := by
      apply MvPolynomial.ext; intro m
      by_cases hm4 : m (4 : Fin 5) = 0
      · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
        have hmu : u.mapDomain Fin.castSucc = m := by
          ext i; fin_cases i
          · exact mapDomain_castSucc_apply_5d u 0
          · exact mapDomain_castSucc_apply_5d u 1
          · exact mapDomain_castSucc_apply_5d u 2
          · exact mapDomain_castSucc_apply_5d u 3
          · exact (mapDomain_castSucc_last_5d u).trans hm4.symm
        rw [← hmu, Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow]
        unfold liftRow4To5
        rw [MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4),
          MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4)]
        unfold K1_13_6.coefficientDerivative; rw [MvPolynomial.coeff_sum]
        by_cases hu : u ∈ f.support
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; rw [MvPolynomial.coeff_monomial, if_neg hbu]
          · intro h; exact (h hu).elim
        · rw [Finset.sum_eq_zero fun b hb => by
            rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = u) => hu (h ▸ hb))],
            MvPolynomial.notMem_support_iff.mp hu, Polynomial.derivative_zero]
      · have hzero (P : Row 4) : (liftRow4To5 P).coeff m = 0 := by
          by_contra hne
          have hmem : m ∈ (MvPolynomial.rename Fin.castSucc P).support := MvPolynomial.mem_support_iff.mpr hne
          have hsub : (MvPolynomial.rename Fin.castSucc P).support ⊆
              P.support.image (Finsupp.mapDomain Fin.castSucc) := by
            intro e he
            rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at he
            exact Finset.mem_image.mpr (by simpa [Finset.mem_map] using he)
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hsub hmem)
          have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
          rw [mapDomain_castSucc_last_5d] at h4; exact hm4 h4.symm
        rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow, hzero, hzero, Polynomial.derivative_zero]
    have h3 : MvPolynomial.C (((3 : Fin 4).val + 1 : ℕ) : Polynomial Geom) *
        MvPolynomial.pderiv (3 : Fin 4).castSucc (liftRow4To5 f) * MvPolynomial.X (3 : Fin 4).succ =
        MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (separant f) * MvPolynomial.X (4 : Fin 5) := by
      rw [hpderiv_lift 3 f]; rfl
    have hsum3 : (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
        MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
          MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ) =
        ∑ i : Fin 3, liftRow4To5 (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
          MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc f) := by
      symm; refine Finset.sum_nbij Fin.castSucc
        (fun i _ => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.castSucc_injective 3 h)
        (fun j hj => ⟨⟨j.val, by have := (Finset.mem_erase.mp hj).1; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      have hx : (Fin.castSucc i.succ : Fin 5) = (Fin.castSucc i).succ := Fin.ext rfl
      rw [hpderiv_lift i.castSucc f]
      simp only [liftRow4To5, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
        Polynomial.C_eq_natCast, Fin.val_castSucc, hx]; ring
    rw [hcd, h3, hsum3]
    simp only [liftRow4To5, map_add, map_sum]; ring
  rw [hdecomp, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
    Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5,
    Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5]
  simp only [toAlg5, toGenericField5, Koala6978.Jet4.polyToGeneric, MvPolynomial.map_C,
    MvPolynomial.map_X, Nat.cast_ofNat, map_ofNat]

/-- If `C5` is a 1D prime on the graph of `g` above a 2D surface `ZP` containing `enextPoly g`,
    not containing `separant g`, and containing a mark point, then `C5.comap oldEmbedding` is a
    minimal prime of `divisorIdeal ZP (membershipTest g)`! -/
private theorem isMinimalPrime_comap_divisorIdeal_5d
    {f Q₁ g : Row 4} (hf : Irreducible f) (ht : 0 < (shape f).t) (hproper₁ : ¬ f ∣ Q₁)
    {ZP : Ideal GeoJets} (hZmin : (intersectionIdeal f Q₁).IsMinimalPrime ZP)
    (hmem_not : toGeneric (K1_13_6.membershipTest g) ∉ ZP)
    {C5 : Ideal GeoJets5Alg} (hC5p : C5.IsPrime) (hC5dim : OfDim C5 1)
    (hZP_le : ZP ≤ C5.comap oldEmbedding)
    (hflow : toAlg5 (toGenericField5 (flowRow4To5 g)) ∈ C5)
    (hsep : oldEmbedding (toGeneric (separant g)) ∉ C5)
    (hmem5 : enextPoly g ∈ C5)
    {S_poly : Polynomial K} (hC5_pt : C5 ≤ pointIdeal (jetPoint5Alg (extend S_poly))) :
    (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime (C5.comap oldEmbedding) := by
  let C4 : Ideal GeoJets := C5.comap oldEmbedding
  have hC4p : C4.IsPrime := hC5p.comap oldEmbedding
  have hZp : ZP.IsPrime := hZmin.isPrime
  have _ : C5.IsPrime := hC5p
  have hmem4 : toGeneric (K1_13_6.membershipTest g) ∈ C4 :=
    (enextPoly_mem_iff_membershipTest_mem hflow hsep).mp hmem5
  have hdiv_le : divisorIdeal ZP (K1_13_6.membershipTest g) ≤ C4 :=
    sup_le hZP_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem4)
  let z₀ : Fin 5 → GeoField := jetPoint5Alg (extend S_poly)
  let M4 : Ideal GeoJets := markIdeal (extend S_poly)
  have hM4_eq : M4 = (pointIdeal z₀).comap oldEmbedding := by
    ext p
    change K1_13_6.evalGeneric (extend S_poly) p = 0 ↔ evalAlg5 (extend S_poly) (oldEmbedding p) = 0
    rw [evalAlg5_oldEmbedding_5d]; rfl
  have hM4p : M4.IsPrime := RingHom.ker_isPrime (K1_13_6.evalGeneric (extend S_poly))
  have hC4_le_M4 : C4 ≤ M4 := hM4_eq ▸ Ideal.comap_mono hC5_pt
  have hC4_ne_M4 : C4 ≠ M4 := by
    intro hC4_eq
    have hlt : C5 < pointIdeal z₀ := by
      refine lt_of_le_of_ne hC5_pt fun h => ?_
      rw [h, OfDim, pointIdeal] at hC5dim
      have e := (MvPolynomial.eval z₀).quotientKerEquivOfSurjective (K1_13_6_2_4.eval_surjective z₀)
      rw [e.ringKrullDim, ringKrullDim_eq_zero_of_field] at hC5dim
      exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hC5dim
    obtain ⟨v, hv⟩ := K1_13_6_2_4.exists_coordinate_cut hlt
    refine Fin.lastCases ?_ (fun j => ?_) v hv
    · intro hv4
      let s4 : GeoJets := MvPolynomial.C (4 : GeoField) * toGeneric (separant g)
      let p4 : GeoJets := toGeneric (K1_13_6.partialFlow g)
      have hfl_eq : oldEmbedding p4 + oldEmbedding s4 * MvPolynomial.X (Fin.last 4) =
          toAlg5 (toGenericField5 (flowRow4To5 g)) := by
        rw [flowRow4To5_toAlg5_eq_cut g]
        have h4 : oldEmbedding (MvPolynomial.C (4 : GeoField) : GeoJets) = MvPolynomial.C (4 : GeoField) :=
          MvPolynomial.rename_C Fin.castSucc (4 : GeoField)
        have hlast : (Fin.last 4 : Fin 5) = (4 : Fin 5) := rfl
        rw [hlast]; dsimp only [s4, p4]; rw [map_mul, h4]
      have hfl_C5 : oldEmbedding p4 + oldEmbedding s4 * MvPolynomial.X (Fin.last 4) ∈ C5 := hfl_eq.symm ▸ hflow
      have hfl_z0 : MvPolynomial.eval z₀ (oldEmbedding p4) +
          MvPolynomial.eval z₀ (oldEmbedding s4) * z₀ (Fin.last 4) = 0 := by
        have h0 : MvPolynomial.eval z₀ (oldEmbedding p4 + oldEmbedding s4 * MvPolynomial.X (Fin.last 4)) = 0 :=
          hC5_pt hfl_C5
        simpa only [map_add, map_mul, MvPolynomial.eval_X] using h0
      have hs4_sub : oldEmbedding s4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4)) ∈ C5 := by
        have hm : s4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4)) ∈ M4 := by
          rw [hM4_eq]; change MvPolynomial.eval z₀ (oldEmbedding (s4 - MvPolynomial.C _)) = 0
          simp [oldEmbedding]
        rw [← hC4_eq] at hm
        have hm' : oldEmbedding (s4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4))) ∈ C5 := hm
        rw [map_sub] at hm'
        have hc : oldEmbedding (MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4)) : GeoJets) =
            MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4)) := MvPolynomial.rename_C Fin.castSucc _
        rwa [hc] at hm'
      have hp4_sub : oldEmbedding p4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)) ∈ C5 := by
        have hm : p4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)) ∈ M4 := by
          rw [hM4_eq]; change MvPolynomial.eval z₀ (oldEmbedding (p4 - MvPolynomial.C _)) = 0
          simp [oldEmbedding]
        rw [← hC4_eq] at hm
        have hm' : oldEmbedding (p4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4))) ∈ C5 := hm
        rw [map_sub] at hm'
        have hc : oldEmbedding (MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)) : GeoJets) =
            MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)) := MvPolynomial.rename_C Fin.castSucc _
        rwa [hc] at hm'
      have hprod_C5 : oldEmbedding s4 * (MvPolynomial.X (Fin.last 4) - MvPolynomial.C (z₀ (Fin.last 4))) ∈ C5 := by
        have h1 := C5.sub_mem (C5.sub_mem hfl_C5 hp4_sub) (C5.mul_mem_right (MvPolynomial.C (z₀ (Fin.last 4))) hs4_sub)
        have hzero : (MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)) +
            MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4)) * MvPolynomial.C (z₀ (Fin.last 4)) : GeoJets5Alg) = 0 := by
          rw [← map_mul, ← map_add, hfl_z0, map_zero]
        have halg : oldEmbedding s4 * (MvPolynomial.X (Fin.last 4) - MvPolynomial.C (z₀ (Fin.last 4))) =
            (oldEmbedding p4 + oldEmbedding s4 * MvPolynomial.X (Fin.last 4) -
              (oldEmbedding p4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)))) -
            (oldEmbedding s4 - MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4))) * MvPolynomial.C (z₀ (Fin.last 4)) -
            (MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding p4)) +
              MvPolynomial.C (MvPolynomial.eval z₀ (oldEmbedding s4)) * MvPolynomial.C (z₀ (Fin.last 4))) := by ring
        rw [halg, hzero, sub_zero]; exact h1
      have hs4_not : oldEmbedding s4 ∉ C5 := by
        intro hs
        have hmul : MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (separant g)) ∈ C5 := by
          simpa [s4, oldEmbedding] using hs
        rcases hC5p.mem_or_mem hmul with h4 | hsg
        · have h4u : IsUnit (MvPolynomial.C (4 : GeoField) : GeoJets5Alg) :=
            (isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map MvPolynomial.C
          exact hC5p.ne_top (Ideal.eq_top_of_isUnit_mem C5 h4 h4u)
        · exact hsep hsg
      exact hv4 ((hC5p.mem_or_mem hprod_C5).resolve_left hs4_not)
    · intro hvj
      have hm : MvPolynomial.X j - MvPolynomial.C (z₀ j.castSucc) ∈ M4 := by
        rw [hM4_eq]
        change MvPolynomial.eval z₀ (oldEmbedding (MvPolynomial.X j - MvPolynomial.C (z₀ j.castSucc))) = 0
        simp [oldEmbedding]
      rw [← hC4_eq] at hm
      have hm' : oldEmbedding (MvPolynomial.X j - MvPolynomial.C (z₀ j.castSucc)) ∈ C5 := hm
      rw [map_sub] at hm'
      have hx : oldEmbedding (MvPolynomial.X j : GeoJets) = MvPolynomial.X j.castSucc := MvPolynomial.rename_X Fin.castSucc j
      have hc : oldEmbedding (MvPolynomial.C (z₀ j.castSucc) : GeoJets) = MvPolynomial.C (z₀ j.castSucc) := MvPolynomial.rename_C Fin.castSucc _
      rw [hx, hc] at hm'
      exact hvj hm'
  have hC4_lt_M4 : C4 < M4 := lt_of_le_of_ne hC4_le_M4 hC4_ne_M4
  refine ⟨⟨hC4p, hdiv_le⟩, fun Q ⟨hQp, hQdiv⟩ hQC4 => ?_⟩
  by_contra hnot
  have hQ_lt_C4 : Q < C4 := lt_of_le_of_ne hQC4 fun h => hnot (h ▸ le_rfl)
  have hZP_lt_Q : ZP < Q := lt_of_le_of_ne (le_sup_left.trans hQdiv) fun h =>
    hmem_not (h ▸ hQdiv (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have hZdim : K1_13_6_3.dimension ZP = 2 := ((cutCycle_bounds_77 hf ht hproper₁).1 ZP hZmin).1
  have hd1 := P0_9_6_3.dim_lt_of_prime_lt hZp hQp hZP_lt_Q
  have hd2 := P0_9_6_3.dim_lt_of_prime_lt hQp hC4p hQ_lt_C4
  have hd3 := P0_9_6_3.dim_lt_of_prime_lt hC4p hM4p hC4_lt_M4
  omega

/-- **Generalized 5D `enextPoly` / `tangentCut` / `bvpPoly` 4-Cut (`bkk_4cut_gen_5D_enext`):**
    Exact `enext` counterpart of `bkk_4cut_gen_5D_bvp` (`includeInv = false`, `hasS0 = true`),
    supporting BOTH `noS2 = true` (`enxTerm(..., l₁ * lZ)`) and `noS2 = false` (`mainSharedCostEnx`).
    Handles multiple curves (`cycleLength ≥ 2`) unconditionally via the 3-branch dichotomy
    (`enextPoly` / `tangentCut` / Leibniz length doubling + `bvpPoly` + `pieces_curve_capacity_integral_78`)! -/
theorem bkk_4cut_gen_5D_enext_cov {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : Irreducible f) (ht : 0 < (shape f).t)
    {p_f p_g : Shape} (hp_g : K1_13_7_1.Chamber p_g) (hpt_g : 1 ≤ p_g.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4) (hproper₁ : ¬ f ∣ Q₁)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hq₁_b : q₁.b ≤ 35000) (hq₁_j : q₁.j ≤ 15000)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (noS2 : Bool)
    (hQ₁ord : ∀ γ ∈ Γ, OrderAt Q₁ (extend (s γ)) (if noS2 then 1 else l₁))
    (c3_nk : BJHCap) (hc3_ch : Chamber3 c3_nk) (hc3_t0 : c3_nk.2.2 = 0)
    (hc3_pos : 1 ≤ c3_nk.1 ∧ 1 ≤ c3_nk.2.1)
    (hc3_b : c3_nk.1 ≤ 35000) (hc3_j : c3_nk.2.1 ≤ 15000)
    {lZ : ℕ} (hlZ : 1 ≤ lZ)
    (hw_cap : 2 * max l₁ lZ ≤ 1000)
    (S_keep : Finset (Ideal GeoJets))
    (hdesc_S : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (ZP.comap K1_13_6_3_1.sepToGeo).map K1_13_6_3_1.sepToGeo = ZP)
    (hnoS2 : noS2 = true →
      ∀ (ZP : Ideal GeoJets) (hZ : ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset), ZP ∉ S_keep →
        (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
        (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime)
    (hcov_nk : ∀ γ ∈ Γ, ∃ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep ∧ ZP ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_box : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of ZP)) p_g ∧ toGeneric (g_of ZP) ∈ ZP ∧ toGeneric (separant (g_of ZP)) ∉ ZP ∧
      Invariant (g_of ZP) ZP ∧ toGeneric (K1_13_6.membershipTest (g_of ZP)) ∉ ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (g_of ZP) (extend (s γ)) = 0 ∧
        atJet (separant (g_of ZP)) (extend (s γ)) ≠ 0) ∧
      (∀ C4 : Ideal GeoJets, (divisorIdeal ZP (K1_13_6.membershipTest (g_of ZP))).IsMinimalPrime C4 →
        Invariant (g_of ZP) C4 → ∀ γ ∈ Γ, ¬ C4 ≤ markIdeal (extend (s γ))))
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁) →
      ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c3_nk.1 ∧ (shape Q_Z).j ≤ c3_nk.2.1 ∧ toGeneric Q_Z ∉ ZP ∧
        ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let bg' := max p_g.b (max (p_g.j + 1) 5)
    let jg' := max p_g.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bg' (jg' + 1), jg' + 1, 1)
    let c4E : BJHCap := bjhLiftedCap p_g 133669
    Γ.card ≤
      (if noS2 then enxTerm c0 c1 c2 c3_nk c4E (l₁ * lZ) else mainSharedCostEnx c0 c1 c2 c3_nk c4E l₁ lZ) +
      (if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) := by
  classical
  dsimp only
  let bf' := max p_f.b (max (p_f.j + 1) 5)
  let jf' := max p_f.j 4
  let bg' := max p_g.b (max (p_g.j + 1) 5)
  let jg' := max p_g.j 4
  let c0 : BJHCap := (bf', jf', 0)
  let c1 : BJHCap := (q₁.b, q₁.j, 0)
  let c2 : BJHCap := (max bg' (jg' + 1), jg' + 1, 1)
  let c4E : BJHCap := bjhLiftedCap p_g 133669
  have hch_c0 : Chamber3 c0 := ⟨by simp only [c0, jf']; omega, by simp only [c0, bf', jf']; omega⟩
  have hch_c1 : Chamber3 c1 := ⟨by simp only [c1]; omega, hq₁_ch⟩
  have hch_c2 : Chamber3 c2 := ⟨by simp only [c2, jg']; omega, by simp only [c2, bg', jg']; omega⟩
  have hch_c4E : Chamber3 c4E := by
    unfold c4E bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133669) ((2 + 133669 * p_g.t) / 2))
      ((4 + 133669 * (p_g.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hc4E_coords : ∀ v : Fin 5, Allowed3 c4E (Finsupp.single v 1) := by
    have hpj3 : 3 ≤ p_g.j := by have := hp_g.2; omega
    have hpb3 : 3 ≤ p_g.b := by have := hp_g.1; omega
    have hb_ge : 4 ≤ c4E.1 := by
      unfold c4E bjhLiftedCap; dsimp only
      exact (show 4 ≤ 1 + 133669 * (p_g.b - 1) by omega).trans (le_max_left _ _)
    have hj_ge : 4 ≤ c4E.2.1 := by unfold c4E bjhLiftedCap; dsimp only; omega
    have ht_ge : 1 ≤ c4E.2.2 := by
      unfold c4E bjhLiftedCap; dsimp only
      refine le_min (le_min (by omega) ?_) ?_
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    intro v; fin_cases v <;> simp [Allowed3] <;> omega
  have hcoords_of (c3 c4 : BJHCap) :
      ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 ![c0, c1, c2, c3, c4] i := fun v => by
    refine ⟨2, ?_⟩; change Allowed3 (bjhScale 6 c2) (Finsupp.single v 1)
    fin_cases v <;> simp [Allowed3, bjhScale, c2, bg', jg'] <;> omega
  have h0_of (caps : Fin 5 → BJHCap) (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hrow_allowed (P : Row 4) (B0 J0 : ℕ) (hPb : (shape P).b ≤ B0) (hPj : (shape P).j ≤ J0) :
      ∀ m ∈ (oldEmbedding (toGeneric P)).support, Allowed3 (B0, J0, 0) m := fun m hm => by
    rw [← Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5] at hm
    have hm' : m ∈ (liftRow4To5 P).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
      change (MvPolynomial.map (algebraMap GenericField GeoField)
        (MvPolynomial.map Koala6978.Jet4.polyToGeneric (liftRow4To5 P))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    have hboxP : InBox (shape P) ⟨B0, J0, (shape P).t⟩ := ⟨hPb, hPj, le_rfl⟩
    exact allowed3Row5_liftRow4To5 hboxP m hm'
  have hf_allowed : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
    hrow_allowed f bf' jf' (hf_box.1.trans (le_max_left _ _)) (hf_box.2.1.trans (le_max_left _ _))
  have hQ₁_allowed : ∀ m ∈ (oldEmbedding (toGeneric Q₁)).support, Allowed3 c1 m :=
    hrow_allowed Q₁ q₁.b q₁.j hQ₁_box.1 hQ₁_box.2.1
  have hG_allowed_of (g : Row 4) (hg : InBox (shape g) p_g) :
      ∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 g))).support, Allowed3 c2 m := fun m hm => by
    have hm' : m ∈ (flowRow4To5 g).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
      change (MvPolynomial.map (algebraMap GenericField GeoField)
        (MvPolynomial.map Koala6978.Jet4.polyToGeneric (flowRow4To5 g))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    have hg' : InBox (shape g) ⟨bg', jg', jg'⟩ := by
      refine ⟨hg.1.trans (le_max_left _ _), hg.2.1.trans (le_max_left _ _), ?_⟩
      have ht_le : (shape g).t ≤ indexDegree g := by
        change g.degreeOf 3 ≤ indexDegree g; rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun u hu => ?_
        have h2 : u.sum (fun i a => i.val * a) ≤ indexDegree g :=
          Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hu
        rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at h2
        dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2; omega
      exact ht_le.trans (hg.2.1.trans (le_max_left _ _))
    exact allowed3Row5_mono (a := (bg', jg' + 1, 1)) (b := c2)
      (le_max_left _ _) le_rfl le_rfl (allowed3Row5_flowRow4To5 hg') m hm'
  let Surfaces : Finset (Ideal GeoJets) :=
    (intersectionIdeal f Q₁).minimalPrimesFinset.filter fun ZP =>
      ZP ∉ S_keep ∧ ∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))
  have hZ_cut (ZP : Ideal GeoJets) (hZP : ZP ∈ Surfaces) :
      ∃ (isS0 : Bool) (wZ : ℕ) (Qrow : Row 4),
        1 ≤ wZ ∧
        (wZ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hZP).1).isPrime ∧
        toGeneric Qrow ∉ ZP ∧
        (shape Qrow).b ≤ 35000 ∧ (shape Qrow).j ≤ 15000 ∧
        (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet Qrow (extend (s γ)) = 0) ∧
        ((isS0 = true ∧ wZ = l₁ ∧
          (shape Qrow).b ≤ c3_nk.1 ∧ (shape Qrow).j ≤ c3_nk.2.1 ∧
          ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Qrow (extend (s γ)) lZ) ∨
         (isS0 = false ∧ noS2 = false ∧ wZ < l₁ ∧ VanishesTo ZP (toGeneric Q₁) wZ ∧
          (∀ m ∈ (oldEmbedding (toGeneric Qrow)).support, Allowed3 c1 m) ∧
          ∃ α : JetExp, α.sum (fun _ c => c) = wZ ∧ toGeneric Qrow = hasseDeriv α (toGeneric Q₁))) := by
    have hZf := Finset.mem_filter.mp hZP
    have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    have _ : ZP.IsPrime := hZmin.isPrime
    by_cases hvan : noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁
    · have hlen_ge : (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime :=
        hvan.elim (fun hns => hnoS2 hns ZP hZf.1 hZf.2.1 hZf.2.2)
          (cycleLength_intersection_ge_of_vanishesTo hf hproper₁ hZmin)
      obtain ⟨Qrow, hQb, hQj, hQnot, hQord⟩ := hcut_bad ZP hZf.1 hZf.2.1 hZf.2.2 hvan
      refine ⟨true, l₁, Qrow, hl₁, hlen_ge, hQnot,
        hQb.trans hc3_b, hQj.trans hc3_j,
        fun γ hγ hZM => atJet_eq_zero_of_orderAt_5d (hQord γ hγ hZM) (by omega),
        Or.inl ⟨rfl, rfl, hQb, hQj, hQord⟩⟩
    · push Not at hvan
      have hns_f : noS2 = false := Bool.eq_false_iff.mpr hvan.1
      obtain ⟨α, hαlt, hαnot, hαvan, _⟩ := exists_minimal_proper_hasse_cut hvan.2
      have hα_pos : 1 ≤ α.sum (fun _ c => c) := by
        by_contra h0; push Not at h0
        have hα0 : α = 0 := by
          ext i; by_cases hi : i ∈ α.support
          · have hle : α i ≤ α.sum fun _ c => c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
            change α i = 0; omega
          · exact Finsupp.notMem_support_iff.mp hi
        subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero] at hαnot
        exact hαnot (hZmin.1.2 (Ideal.subset_span (by simp)))
      let Qrow : Row 4 := hasseDeriv α Q₁
      have hQeq : toGeneric Qrow = hasseDeriv α (toGeneric Q₁) :=
        hasseDeriv_map K1_13_6.genericCoeffs α Q₁
      have hQbox : InBox (shape Qrow) q₁ := Koala6978.Jet4.Subcase2bRow4.hasseDeriv_inBox hQ₁_box α
      have hQZ_all : ∀ m ∈ (oldEmbedding (toGeneric Qrow)).support, Allowed3 c1 m := by
        rw [hQeq, oldEmbedding_hasseDeriv_5d]
        exact fun m hm => allowed3_hasseDeriv hQ₁_allowed _ m hm
      refine ⟨false, α.sum (fun _ c => c), Qrow, hα_pos,
        cycleLength_intersection_ge_of_vanishesTo hf hproper₁ hZmin hαvan, hQeq.symm ▸ hαnot,
        hQbox.1.trans hq₁_b, hQbox.2.1.trans hq₁_j,
        fun γ hγ _ => by
          have hord := orderAt_hasseDeriv (by simpa only [hns_f, Bool.false_eq_true, ↓reduceIte] using hQ₁ord γ hγ) α
          have hpos : 0 < l₁ - multiOrder α := by change 0 < l₁ - α.sum (fun _ c => c); exact Nat.sub_pos_of_lt hαlt
          exact atJet_eq_zero_of_orderAt_5d hord hpos,
        Or.inr ⟨rfl, hns_f, hαlt, hαvan, hQZ_all, α, rfl, hQeq⟩⟩
  choose isS0 wZ Qrow hwZ1 hwZlen hQrow_not hQrow_b hQrow_j hQrow_on hZcases using hZ_cut
  let QZ (ZP : Ideal GeoJets) (hZP : ZP ∈ Surfaces) : GeoJets := toGeneric (Qrow ZP hZP)
  have hQZnot (ZP : Ideal GeoJets) (hZP : ZP ∈ Surfaces) : QZ ZP hZP ∉ ZP := hQrow_not ZP hZP
  have hQZon (ZP : Ideal GeoJets) (hZP : ZP ∈ Surfaces) :
      ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding (QZ ZP hZP)) = 0 := by
    intro γ hγ hZM; rw [evalAlg5_oldEmbedding_5d]
    exact K1_13_6_1.mem_markIdeal.mpr (hQrow_on ZP hZP γ hγ hZM)
  have hBKK_sum (c3 c4 : BJHCap) (hc3 : Chamber3 c3) (hc4 : Chamber3 c4)
      (Ssub : Finset {x // x ∈ Surfaces}) :
      (∑ ZP ∈ Ssub, (wZ ZP.1 ZP.2 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder ZP.1) {2, 3, 4}) ≤
        (bjhMix ![c0, c1, c2, c3, c4] : ℚ) / 13824 := by
    let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
    let B := capFamily6 caps
    have hch : ∀ i, Chamber3 (caps i) := fun i => by fin_cases i; exact hch_c0; exact hch_c1; exact hch_c2; exact hc3; exact hc4
    obtain ⟨hregQ, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))) := by
      apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
    have hdim0 : DimLE (sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))) 4 :=
      K1_13_6_2_4.dim_le_after_section hregf K1_13_6_2_4.ambient_dim
    have hdim1 : DimLE (sectionIdeal (sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f)))
        (oldEmbedding (toGeneric Q₁))) 3 := K1_13_6_2_4.dim_le_after_section hregQ hdim0
    have hs := cycleComparison6 B (h0_of caps) (hcoords_of c3 c4) _ {2, 3, 4} hdim1 Ssub
      (fun ZP => cylinder ZP.1) (fun ZP => wZ ZP.1 ZP.2)
      (fun Z₁ _ Z₂ _ heq => Subtype.ext (cylinder_injective_5d heq))
      (fun ZP _ => by
        have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp ZP.2).1
        obtain ⟨_, hc, hl⟩ := hAlg ZP.1 hZmin
        exact ⟨hc, (hwZlen ZP.1 ZP.2).trans hl⟩)
    have hcutQ := properCut6 B (h0_of caps) (sectionIdeal ⊥ (oldEmbedding (toGeneric f))) {2, 3, 4} 1
      (by decide) hdim0 (oldEmbedding (toGeneric Q₁)) (fun k _ hk => pow_support_cap6_5d hQ₁_allowed k hk) hregQ
    have hcutf := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide) K1_13_6_2_4.ambient_dim
      (oldEmbedding (toGeneric f)) (fun k _ hk => pow_support_cap6_5d hf_allowed k hk) hregf
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutf
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact (hs.trans (hcutQ.trans hcutf)).trans hab
  let c3Of (ZP : {x // x ∈ Surfaces}) : BJHCap := if isS0 ZP.1 ZP.2 then c3_nk else c1
  have hQZ_all_c3Of (ZP : {x // x ∈ Surfaces}) :
      ∀ m ∈ (oldEmbedding (QZ ZP.1 ZP.2)).support, Allowed3 (c3Of ZP) m := by
    dsimp only [c3Of, QZ]
    rcases hZcases ZP.1 ZP.2 with ⟨ht0, _, hQb, hQj, _⟩ | ⟨ht2, _, _, _, hall, _⟩
    · rw [if_pos ht0]
      exact fun m hm => allowed3_mono (a := (c3_nk.1, c3_nk.2.1, 0)) (b := c3_nk) le_rfl le_rfl (Nat.zero_le _)
        (hrow_allowed _ c3_nk.1 c3_nk.2.1 hQb hQj m hm)
    · rw [if_neg (by rw [ht2]; decide)]; exact hall
  let G_of (ZP : Ideal GeoJets) : GeoJets5Alg := toAlg5 (toGenericField5 (flowRow4To5 (g_of ZP)))
  let Graphs (ZP : Ideal GeoJets) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal (cylinder ZP) (G_of ZP)).minimalPrimesFinset.filter fun S =>
      oldEmbedding (toGeneric (separant (g_of ZP))) ∉ S
  let Curves (ZP : {x // x ∈ Surfaces}) (S : Ideal GeoJets5Alg) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal S (oldEmbedding (QZ ZP.1 ZP.2))).minimalPrimesFinset.filter fun C =>
      ∃ γ ∈ Γ, C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  let IsMain (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : Prop :=
    (isS0 ZP.1 ZP.2 = true ∧ VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) lZ) ∨
    (isS0 ZP.1 ZP.2 = false ∧ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁)
  let minOrd (C : Ideal GeoJets5Alg) (P : GeoJets5Alg) (l : ℕ) : ℕ :=
    if h : VanishesTo C P l then l else multiOrder (exists_minimal_proper_hasse_cut h).choose
  let wCurve (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : ℕ :=
    if isS0 ZP.1 ZP.2 then
      if VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) lZ then lZ
      else max 1 (minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ)
    else
      if VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ then l₁ - wZ ZP.1 ZP.2
      else max 1 (minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2)
  have hwCurve_pos (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : 1 ≤ wCurve ZP C := by
    unfold wCurve; split_ifs with ht0 _ _
    · exact hlZ
    · exact le_max_left 1 _
    · rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨_, _, hwlt, _⟩
      · exact (ht0 h0).elim
      · omega
    · exact le_max_left 1 _
  have hwCurve_le (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : 2 * wCurve ZP C ≤ 1000 := by
    unfold wCurve; split_ifs with ht0 hvanZ hvan1
    · have := le_max_right l₁ lZ; omega
    · have hmo : minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ < lZ := by
        dsimp only [minOrd]; rw [dif_neg hvanZ]; exact (exists_minimal_proper_hasse_cut hvanZ).choose_spec.1
      have := le_max_right l₁ lZ; omega
    · have := le_max_left l₁ lZ; omega
    · have hmo : minOrd C (oldEmbedding (toGeneric Q₁)) l₁ < l₁ := by
        dsimp only [minOrd]; rw [dif_neg hvan1]; exact (exists_minimal_proper_hasse_cut hvan1).choose_spec.1
      have := le_max_left l₁ lZ; omega
  let IsBranch3 (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : Prop :=
    IsMain ZP C ∧ enextPoly (g_of ZP.1) ∈ C ∧
      ∀ v ≤ 2 * wCurve ZP C - 1,
        toGeneric (K1_13_6_1.tangentCut (g_of ZP.1) (Qrow ZP.1 ZP.2) v) ∈ C.comap oldEmbedding
  let effW (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : ℕ :=
    if IsBranch3 ZP C then 2 * wCurve ZP C else wCurve ZP C
  have hfiber_pow_bound (c3_out c4 : BJHCap) (ZP : {x // x ∈ Surfaces}) (a : ℕ) (ha : 1 ≤ a)
      (hscale : a * (c3Of ZP).1 ≤ c3_out.1 ∧ a * (c3Of ZP).2.1 ≤ c3_out.2.1 ∧ a * (c3Of ZP).2.2 ≤ c3_out.2.2) :
      let B := capFamily6 ![c0, c1, c2, c3_out, c4]
      ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 B C {4} ≤
        mixedDegree6 B (cylinder ZP.1) {2, 3, 4} := by
    intro B
    have hZf := Finset.mem_filter.mp ZP.2; have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    obtain ⟨hg_p, _, hsepZ, hinvZ, hmem_notZ, hgonZ, hno_inv_curve⟩ := hg_box ZP.1 hZf.1 hZf.2.1 hZf.2.2
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    obtain ⟨hZdim, hcZ, _⟩ := hAlg ZP.1 hZmin
    have hGnot : G_of ZP.1 ∉ cylinder ZP.1 := flowRow4To5_not_mem_cylinder_5d hsepZ
    have hGstep := divisorBound6 B (h0_of _) (hcoords_of c3_out c4) (cylinder ZP.1) {3, 4} 2
      hcZ.isPrime (by decide) hZdim (G_of ZP.1) (fun k _ hk => pow_support_cap6_5d (hG_allowed_of _ hg_p) k hk) hGnot
      (Graphs ZP.1) id (fun _ => 1) (Set.injOn_id _) (fun S hS => by
        have hSmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hS).1
        exact ⟨hSmin, K1_13_6_2_4.one_le_length hSmin⟩)
    simp only [Nat.cast_one, one_mul, id_eq] at hGstep
    refine (Finset.sum_le_sum fun S hS => ?_).trans hGstep
    have hSf := Finset.mem_filter.mp hS; have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hSdim : OfDim S 2 := K1_13_6_2_4_5.dim_after_proper_cut hcZ.isPrime hZdim hGnot hSmin
    have hcomap := comap_graph_eq_5d hZmin.isPrime rfl hZdim hsepZ hSmin hSf.2
    have hQZnotS : oldEmbedding (QZ ZP.1 ZP.2) ∉ S := fun hm => by
      have hm' : QZ ZP.1 ZP.2 ∈ S.comap oldEmbedding := hm; rw [hcomap] at hm'; exact hQZnot ZP.1 ZP.2 hm'
    have hQZpow_notS : (oldEmbedding (QZ ZP.1 ZP.2)) ^ a ∉ S := fun hm =>
      hQZnotS (hSmin.isPrime.mem_of_pow_mem a hm)
    exact divisorBound6 B (h0_of _) (hcoords_of c3_out c4) S {4} 3 hSmin.isPrime (by decide) hSdim
      ((oldEmbedding (QZ ZP.1 ZP.2)) ^ a)
      (fun k _ hk => pow_support_scale_cap6_5d (hQZ_all_c3Of ZP) hscale k hk) hQZpow_notS
      (Curves ZP S) id (fun C => a * effW ZP C) (Set.injOn_id _) (fun C hC => by
        have hCf := Finset.mem_filter.mp hC
        have hCmin0 := Ideal.mem_minimalPrimesFinset.mp hCf.1
        have hCmin : (sectionIdeal S ((oldEmbedding (QZ ZP.1 ZP.2)) ^ a)).IsMinimalPrime C :=
          (pow_mem_minimalPrimes_iff_5d ha).mpr hCmin0
        refine ⟨hCmin, ?_⟩
        have _ : S.IsPrime := hSmin.isPrime; have _ : C.IsPrime := hCmin.isPrime
        by_cases hb3 : IsBranch3 ZP C
        · simp only [effW, if_pos hb3]
          obtain ⟨_, henxtC, hTmem⟩ := hb3
          obtain ⟨γ₀, hγ₀, hC_pt⟩ := hCf.2
          have hS_le_C : S ≤ C := le_sup_left.trans hCmin0.1.2
          have hCdim : OfDim C 1 := K1_13_6_2_4_5.dim_after_proper_cut hSmin.isPrime hSdim hQZnotS hCmin0
          have hflowS : toAlg5 (toGenericField5 (flowRow4To5 (g_of ZP.1))) ∈ S :=
            hSmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          have hflowC : toAlg5 (toGenericField5 (flowRow4To5 (g_of ZP.1))) ∈ C := hS_le_C hflowS
          have hZP_le_C4 : ZP.1 ≤ C.comap oldEmbedding := hcomap ▸ Ideal.comap_mono hS_le_C
          have hsepC : oldEmbedding (toGeneric (separant (g_of ZP.1))) ∉ C := fun hm => by
            have hZM : ZP.1 ≤ markIdeal (extend (s γ₀)) := fun q hq => by
              have h0 : evalAlg5 (extend (s γ₀)) (oldEmbedding q) = 0 := hC_pt (hZP_le_C4 hq)
              rwa [evalAlg5_oldEmbedding_5d] at h0
            have h0 : evalAlg5 (extend (s γ₀)) (oldEmbedding (toGeneric (separant (g_of ZP.1)))) = 0 := hC_pt hm
            rw [evalAlg5_oldEmbedding_5d] at h0
            exact (hgonZ γ₀ hγ₀ hZM).2 (K1_13_6_1.mem_markIdeal.mp h0)
          have hC4min := isMinimalPrime_comap_divisorIdeal_5d hf ht hproper₁ hZmin hmem_notZ
            hCmin0.isPrime hCdim hZP_le_C4 hflowC hsepC henxtC hC_pt
          have hnotInvC4 : ¬ Invariant (g_of ZP.1) (C.comap oldEmbedding) := fun hinv => by
            apply hno_inv_curve (C.comap oldEmbedding) hC4min hinv γ₀ hγ₀
            intro q hq
            have h0 : evalAlg5 (extend (s γ₀)) (oldEmbedding q) = 0 := hC_pt hq
            rwa [evalAlg5_oldEmbedding_5d] at h0
          have hdesc := hdesc_S ZP.1 hZf.1 hZf.2.1 hZf.2.2
          have hKp : 2 * wCurve ZP C - 1 < K1.p :=
            (show 2 * wCurve ZP C - 1 ≤ 1000 by have := hwCurve_le ZP C; omega).trans_lt (by norm_num [K1.p])
          have hlen1 := lengthAt_sectionIdeal_ge_of_tangentCuts_mem hZmin.isPrime (hCmin0.isPrime.comap oldEmbedding)
            hdesc hinvZ hnotInvC4 hSmin.isPrime hCmin0.isPrime hS_le_C hcomap rfl hflowS hsepC hKp hTmem
          have hKeq : 2 * wCurve ZP C - 1 + 1 = 2 * wCurve ZP C := by have := hwCurve_pos ZP C; omega
          rw [hKeq] at hlen1
          have hpow := lengthAt_sectionIdeal_pow_ge hSmin.isPrime hCmin0.isPrime hS_le_C hQZnotS a
          have hmul : ((a * (2 * wCurve ZP C) : ℕ) : ℕ∞) = (a : ℕ∞) * ((2 * wCurve ZP C : ℕ) : ℕ∞) := by push_cast; rfl
          rw [hmul]
          exact (mul_le_mul' le_rfl hlen1).trans hpow
        · simp only [effW, if_neg hb3]
          unfold wCurve
          have hvan1_D : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) 1 := by
            intro α hα
            have hα0 : α = 0 := by
              ext i; by_cases hi : i ∈ α.support
              · have hle : α i ≤ α.sum fun _ c => c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
                change α i = 0; omega
              · exact Finsupp.notMem_support_iff.mp hi
            subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
            exact hCmin0.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          split_ifs with ht0 hvanZ hvan1
          · exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvanZ)
          · have hmo : minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ =
                multiOrder (exists_minimal_proper_hasse_cut hvanZ).choose := by
              dsimp only [minOrd]; rw [dif_neg hvanZ]
            have hvan_m : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) (max 1 (minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ)) := by
              by_cases hm0 : minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ = 0
              · rw [hm0, max_eq_left (Nat.zero_le 1)]; exact hvan1_D
              · rw [max_eq_right (by omega : 1 ≤ _), hmo]
                exact (exists_minimal_proper_hasse_cut hvanZ).choose_spec.2.2.1
            exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvan_m)
          · rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨_, _, _, _, _, α, hαsum, hQeq⟩
            · exact (ht0 h0).elim
            · have hvanQZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) (l₁ - wZ ZP.1 ZP.2) := by
                change VanishesTo C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) _
                rw [hQeq, oldEmbedding_hasseDeriv_5d]
                have hsum_eq : (α.mapDomain Fin.castSucc).sum (fun _ c => c) = wZ ZP.1 ZP.2 := by
                  rw [← hαsum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
                rw [← hsum_eq]; exact hasseDeriv_comp_vanishesTo hvan1 _
              exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvanQZ)
          · rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨_, _, _, _, _, α, hαsum, hQeq⟩
            · exact (ht0 h0).elim
            · have hmo : minOrd C (oldEmbedding (toGeneric Q₁)) l₁ =
                  multiOrder (exists_minimal_proper_hasse_cut hvan1).choose := by
                dsimp only [minOrd]; rw [dif_neg hvan1]
              have hvanQZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2))
                  (max 1 (minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2)) := by
                by_cases hle : minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2 = 0
                · rw [hle, max_eq_left (Nat.zero_le 1)]; exact hvan1_D
                · rw [max_eq_right (by omega : 1 ≤ _)]
                  change VanishesTo C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) _
                  rw [hQeq, oldEmbedding_hasseDeriv_5d]
                  have hsum_eq : (α.mapDomain Fin.castSucc).sum (fun _ c => c) = wZ ZP.1 ZP.2 := by
                    rw [← hαsum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
                  rw [← hsum_eq, hmo]
                  exact hasseDeriv_comp_vanishesTo (exists_minimal_proper_hasse_cut hvan1).choose_spec.2.2.1 _
              exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvanQZ))
  have hfiber_bound (c4 : BJHCap) (ZP : {x // x ∈ Surfaces}) :
      let B := capFamily6 ![c0, c1, c2, c3Of ZP, c4]
      ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S, (effW ZP C : ℚ) * mixedDegree6 B C {4} ≤
        mixedDegree6 B (cylinder ZP.1) {2, 3, 4} := by
    have h := hfiber_pow_bound (c3Of ZP) c4 ZP 1 le_rfl ⟨by omega, by omega, by omega⟩
    simpa only [one_mul] using h
  let AllTriples : Finset (Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) :=
    Surfaces.attach.sigma fun ZP => (Graphs ZP.1).sigma fun S => Curves ZP S
  have hcover_ex (γ : Γ) :
      ∃ T ∈ AllTriples, T.2.2 ≤ pointIdeal (jetPoint5Alg (extend (s γ.val))) := by
    have hγ := γ.property
    obtain ⟨ZP, hZmem_min, hZnot_keep, hZle⟩ := hcov_nk γ.val hγ
    have hZmem : ZP ∈ Surfaces := Finset.mem_filter.mpr
      ⟨hZmem_min, hZnot_keep, γ.val, hγ, hZle⟩
    let ZPs : {x // x ∈ Surfaces} := ⟨ZP, hZmem⟩
    have hZf := Finset.mem_filter.mp ZPs.2
    obtain ⟨_, _, _, _, _, hgon, _⟩ := hg_box ZP hZf.1 hZf.2.1 hZf.2.2
    have hCyl_le : cylinder ZP ≤ pointIdeal (jetPoint5Alg (extend (s γ.val))) := by
      rw [cylinder, Ideal.map_le_iff_le_comap]; intro q hq
      change evalAlg5 (extend (s γ.val)) (oldEmbedding q) = 0
      rw [evalAlg5_oldEmbedding_5d]; exact hZle hq
    have hGγ : evalAlg5 (extend (s γ.val)) (G_of ZP) = 0 := by
      change evalAlg5 (extend (s γ.val)) (toAlg5 (toGenericField5 (flowRow4To5 (g_of ZP)))) = 0
      rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5, Koala6978.Jet4.evalGeneric5_toGenericField5,
        atJet_flowRow4To5, (hgon γ.val hγ hZle).1, Polynomial.derivative_zero, map_zero, map_zero]
    have _ : (pointIdeal (jetPoint5Alg (extend (s γ.val)))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S, hSmin, hSle⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hCyl_le ((Ideal.span_singleton_le_iff_mem _).mpr hGγ))
    have hSsep : oldEmbedding (toGeneric (separant (g_of ZP))) ∉ S := fun hm => by
      have h0 : evalAlg5 (extend (s γ.val)) (oldEmbedding (toGeneric (separant (g_of ZP)))) = 0 := hSle hm
      rw [evalAlg5_oldEmbedding_5d] at h0
      exact (hgon γ.val hγ hZle).2 (K1_13_6_1.mem_markIdeal.mp h0)
    have hSmem : S ∈ Graphs ZP := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hSmin, hSsep⟩
    have hQZγ : evalAlg5 (extend (s γ.val)) (oldEmbedding (QZ ZP hZmem)) = 0 := hQZon ZP hZmem γ.val hγ hZle
    obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hSle ((Ideal.span_singleton_le_iff_mem _).mpr hQZγ))
    have hCmem : C ∈ Curves ZPs S := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, γ.val, hγ, hCle⟩
    exact ⟨⟨ZPs, ⟨S, C⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hSmem, hCmem⟩⟩, hCle⟩
  choose assignT hassignT_mem hassignT_le using hcover_ex
  let hitT (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) : Finset K1.K :=
    Γ.filter fun γ => ∃ hγ : γ ∈ Γ, assignT ⟨γ, hγ⟩ = T
  have hhitT_sub (T : _) : hitT T ⊆ Γ := Finset.filter_subset _ _
  have hhitT_le (T : _) {γ : K1.K} (hγ : γ ∈ hitT T) :
      T.2.2 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
    obtain ⟨_, hγΓ, hTeq⟩ := Finset.mem_filter.mp hγ
    exact hTeq ▸ hassignT_le ⟨γ, hγΓ⟩
  have hhitT_disj : ∀ T₁ T₂, T₁ ≠ T₂ → Disjoint (hitT T₁) (hitT T₂) := fun T₁ T₂ hne => by
    rw [Finset.disjoint_left]; intro γ h1 h2
    obtain ⟨_, hγ1, heq1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, heq2⟩ := Finset.mem_filter.mp h2
    exact hne (heq1.symm.trans heq2)
  have hcover_Γ : Γ ⊆ AllTriples.biUnion hitT := fun γ hγ =>
    Finset.mem_biUnion.mpr ⟨assignT ⟨γ, hγ⟩, hassignT_mem ⟨γ, hγ⟩, Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩⟩
  have hT_dim (T : _) (hT : T ∈ AllTriples) : T.2.2.IsPrime ∧ OfDim T.2.2 1 := by
    have h1 := Finset.mem_sigma.mp hT; have h2 := Finset.mem_sigma.mp h1.2
    have hZf := Finset.mem_filter.mp T.1.2; have hSf := Finset.mem_filter.mp h2.1; have hCf := Finset.mem_filter.mp h2.2
    have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hCmin := Ideal.mem_minimalPrimesFinset.mp hCf.1
    obtain ⟨_, _, hsepZ, _⟩ := hg_box T.1.1 hZf.1 hZf.2.1 hZf.2.2
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    obtain ⟨hZdim, hcZ, _⟩ := hAlg T.1.1 hZmin
    have hSdim : OfDim T.2.1 2 := K1_13_6_2_4_5.dim_after_proper_cut hcZ.isPrime hZdim (flowRow4To5_not_mem_cylinder_5d hsepZ) hSmin
    have hcomap := comap_graph_eq_5d hZmin.isPrime rfl hZdim hsepZ hSmin hSf.2
    have hQZnotS : oldEmbedding (QZ T.1.1 T.1.2) ∉ T.2.1 := fun hm => by
      have hm' : QZ T.1.1 T.1.2 ∈ T.2.1.comap oldEmbedding := hm; rw [hcomap] at hm'; exact hQZnot T.1.1 T.1.2 hm'
    exact ⟨hCmin.isPrime, K1_13_6_2_4_5.dim_after_proper_cut hSmin.isPrime hSdim hQZnotS hCmin⟩
  have hZero_of_not_van (T : _) (hT : T ∈ AllTriples) (c3_out c4_cut : BJHCap)
      (Qcut : Row 4) (l : ℕ)
      (hQcut_all : ∀ m ∈ (oldEmbedding (toGeneric Qcut)).support, Allowed3 c4_cut m)
      (hQord : ∀ γ ∈ hitT T, OrderAt Qcut (extend (s γ)) l)
      (hnv : ¬ VanishesTo T.2.2 (oldEmbedding (toGeneric Qcut)) l) :
      ((l - minOrd T.2.2 (oldEmbedding (toGeneric Qcut)) l : ℕ) : ℚ) * ((hitT T).card : ℚ) ≤
        mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4_cut]) T.2.2 {4} := by
    obtain ⟨hCp, hCdim⟩ := hT_dim T hT
    set α := (exists_minimal_proper_hasse_cut hnv).choose
    have hαspec := (exists_minimal_proper_hasse_cut hnv).choose_spec
    have hαlt : multiOrder α < l := hαspec.1
    have hαnot : hasseDeriv α (oldEmbedding (toGeneric Qcut)) ∉ T.2.2 := hαspec.2.1
    have hmo : minOrd T.2.2 (oldEmbedding (toGeneric Qcut)) l = multiOrder α := by
      dsimp only [minOrd]; rw [dif_neg hnv]
    have hD_all : ∀ m ∈ (hasseDeriv α (oldEmbedding (toGeneric Qcut))).support, Allowed3 c4_cut m := fun m hm =>
      allowed3_hasseDeriv hQcut_all α m hm
    let U := (hitT T).image fun γ => jetPoint5Alg (extend (s γ))
    have hUcard : U.card = (hitT T).card :=
      Finset.card_image_of_injOn ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono (hhitT_sub T))
    rw [hmo, ← hUcard]
    exact point_bound6_cut_mult_5d (caps := ![c0, c1, c2, c3_out, c4_cut]) (hcoords_of c3_out c4_cut) hCp hCdim U
      (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact hhitT_le T hγ)
      (hasseDeriv α (oldEmbedding (toGeneric Qcut))) hD_all hαnot (m := l - multiOrder α) (by omega)
      (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        exact hasseDeriv_comp_vanishesTo (vanishesTo_pointIdeal_of_orderAt_5d (hQord γ hγ)) α)
  let MainTriples := AllTriples.filter fun T => IsMain T.1 T.2.2
  let Zero1Triples := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2 ∧ isS0 T.1.1 T.1.2 = false
  let Zero3Triples := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2 ∧ isS0 T.1.1 T.1.2 = true
  have hMain_b12 (T : _) (hT : T ∈ MainTriples) (hnotB3 : ¬ IsBranch3 T.1 T.2.2) (c3_out : BJHCap) :
      ((hitT T).card : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) T.2.2 {4} := by
    have hTf := Finset.mem_filter.mp hT
    obtain ⟨hCp, hCdim⟩ := hT_dim T hTf.1
    have h1 := Finset.mem_sigma.mp hTf.1; have h2 := Finset.mem_sigma.mp h1.2
    have hZf := Finset.mem_filter.mp T.1.2; have hSf := Finset.mem_filter.mp h2.1; have hCf := Finset.mem_filter.mp h2.2
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1; have hCmin := Ideal.mem_minimalPrimesFinset.mp hCf.1
    obtain ⟨hg_p, _, _, _, _, hgon, _⟩ := hg_box T.1.1 hZf.1 hZf.2.1 hZf.2.2
    have hCyl_C : cylinder T.1.1 ≤ T.2.2 :=
      (le_sup_left.trans hSmin.1.2).trans (le_sup_left.trans hCmin.1.2)
    have hZM_of : ∀ γ ∈ hitT T, T.1.1 ≤ markIdeal (extend (s γ)) := fun γ hγ q hq => by
      have h0 : evalAlg5 (extend (s γ)) (oldEmbedding q) = 0 :=
        hhitT_le T hγ (hCyl_C (Ideal.mem_map_of_mem oldEmbedding hq))
      rwa [evalAlg5_oldEmbedding_5d] at h0
    let U := (hitT T).image fun γ => jetPoint5Alg (extend (s γ))
    have hUcard : U.card = (hitT T).card :=
      Finset.card_image_of_injOn ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono (hhitT_sub T))
    rw [← hUcard]
    by_cases hen : enextPoly (g_of T.1.1) ∈ T.2.2
    · have hex : ∃ v ≤ 2 * wCurve T.1 T.2.2 - 1,
          toGeneric (K1_13_6_1.tangentCut (g_of T.1.1) (Qrow T.1.1 T.1.2) v) ∉ T.2.2.comap oldEmbedding := by
        by_contra hall; push Not at hall
        exact hnotB3 ⟨hTf.2, hen, hall⟩
      obtain ⟨v, hvle, hvnot⟩ := hex
      have hE_all := tangentCut_allowed3_c4E hp_g hpt_g hg_p
        (hQrow_b T.1.1 T.1.2) (hQrow_j T.1.1 T.1.2) le_rfl le_rfl
        (hvle.trans (by have := hwCurve_le T.1 T.2.2; omega))
      exact point_bound6_cut_5d (caps := ![c0, c1, c2, c3_out, c4E]) (hcoords_of c3_out c4E) hCp hCdim U
        (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact hhitT_le T hγ)
        (oldEmbedding (toGeneric (K1_13_6_1.tangentCut (g_of T.1.1) (Qrow T.1.1 T.1.2) v))) hE_all hvnot
        (fun z hz => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          change evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric _)) = 0
          rw [evalAlg5_oldEmbedding_5d]
          have hZM := hZM_of γ hγ
          have hγΓ := hhitT_sub T hγ
          exact K1_13_6_1.mem_markIdeal.mpr (K1_13_6_1.tangentCut_vanishes (g_of T.1.1) (Qrow T.1.1 T.1.2)
            (extend (s γ)) v (hgon γ hγΓ hZM).1 (hQrow_on T.1.1 T.1.2 γ hγΓ hZM)))
    · exact point_bound6_cut_5d (caps := ![c0, c1, c2, c3_out, c4E]) (hcoords_of c3_out c4E) hCp hCdim U
        (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact hhitT_le T hγ)
        (enextPoly (g_of T.1.1)) (enextPoly_allowed3_next hp_g hpt_g hg_p) hen
        (fun z hz => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγΓ := hhitT_sub T hγ
          have hZM := hZM_of γ hγ
          have hdeg : (s γ).natDegree < K1_13.taylorLength :=
            (hm.degree γ hγΓ).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977, K1_13.taylorLength])
          exact evalAlg5_enextPoly_eq_zero hdeg (hgon γ hγΓ hZM).1 (hgon γ hγΓ hZM).2)
  have hMain_b3_per_S (ZP : {x // x ∈ Surfaces}) (S : Ideal GeoJets5Alg) (hS : S ∈ Graphs ZP.1)
      (c3_out : BJHCap) :
      let M3 := ((Curves ZP S).filter (fun C => IsMain ZP C)).filter (fun C => IsBranch3 ZP C)
      ((∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤
        2 * ∑ C ∈ M3, mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
    intro M3
    let M3ne := M3.filter (fun C => (hitT ⟨ZP, ⟨S, C⟩⟩).Nonempty)
    have hsum_eq : (∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card) = ∑ C ∈ M3ne, (hitT ⟨ZP, ⟨S, C⟩⟩).card := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hnot => ?_
      have hemp : ¬ (hitT ⟨ZP, ⟨S, C⟩⟩).Nonempty := fun hne => hnot (Finset.mem_filter.mpr ⟨hC, hne⟩)
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    have hdem_ex (C : M3ne) := K1_13_6_2.maximal_demand (hitT ⟨ZP, ⟨S, C.val⟩⟩) s (Finset.mem_filter.mp C.property).2
    choose dem hdem_sub hdem_pos hdem_sec hdem_type using hdem_ex
    let eM := M3ne.equivFin
    let C_pieces : K1_13_6.Pieces Γ :=
      { n := M3ne.card
        piece := fun i => hitT ⟨ZP, ⟨S, (eM.symm i).val⟩⟩
        subset := fun i => hhitT_sub _
        degree := fun i => (dem (eM.symm i)).card }
    have hC_cap : C_pieces.union.card ≤ 2 * C_pieces.total :=
      Koala6978.Jet4.Case2C.pieces_curve_capacity_integral_78 C_pieces hm.to6978
        (fun i => hdem_sec (eM.symm i)) (fun i => hdem_pos (eM.symm i))
    have hunion_eq : C_pieces.union.card = ∑ C ∈ M3ne, (hitT ⟨ZP, ⟨S, C⟩⟩).card := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M3ne.card)) C_pieces.piece := by
        intro i _ j _ hij
        refine hhitT_disj _ _ fun heq => hij ?_
        have hCeq : (eM.symm i).val = (eM.symm j).val := by
          have := congrArg (fun T => T.2.2) heq; exact this
        exact eM.symm.injective (Subtype.ext hCeq)
      rw [K1_13_6.Pieces.union, Finset.card_biUnion hdisj]
      rw [Fintype.sum_equiv eM.symm (fun i => (hitT ⟨ZP, ⟨S, (eM.symm i).val⟩⟩).card)
        (fun C : M3ne => (hitT ⟨ZP, ⟨S, C.val⟩⟩).card) (fun _ => rfl), Finset.univ_eq_attach]
      exact Finset.sum_attach M3ne (fun C => (hitT ⟨ZP, ⟨S, C⟩⟩).card)
    have htot_eq : C_pieces.total = ∑ C ∈ M3ne.attach, (dem C).card := by
      change ∑ i : Fin M3ne.card, (dem (eM.symm i)).card = _
      rw [Fintype.sum_equiv eM.symm (fun i => (dem (eM.symm i)).card)
        (fun C : M3ne => (dem C).card) (fun _ => rfl), Finset.univ_eq_attach]
    have hdem_le_deg (C : M3ne) :
        ((dem C).card : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C.val {4} := by
      have hC_M3 := (Finset.mem_filter.mp C.property).1
      have hC_cur := (Finset.mem_filter.mp (Finset.mem_filter.mp hC_M3).1).1
      have hT : (⟨ZP, ⟨S, C.val⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC_cur⟩⟩
      obtain ⟨hCp, hCdim⟩ := hT_dim _ hT
      have hZf := Finset.mem_filter.mp ZP.2
      obtain ⟨hg_p, _, _, _, _, hgon, _⟩ := hg_box ZP.1 hZf.1 hZf.2.1 hZf.2.2
      have hSmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hS).1
      have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC_cur).1
      have hCyl_C : cylinder ZP.1 ≤ C.val :=
        (le_sup_left.trans hSmin.1.2).trans (le_sup_left.trans hCmin.1.2)
      have hZM_of : ∀ γ ∈ hitT ⟨ZP, ⟨S, C.val⟩⟩, ZP.1 ≤ markIdeal (extend (s γ)) := fun γ hγ q hq => by
        have h0 : evalAlg5 (extend (s γ)) (oldEmbedding q) = 0 :=
          hhitT_le _ hγ (hCyl_C (Ideal.mem_map_of_mem oldEmbedding hq))
        rwa [evalAlg5_oldEmbedding_5d] at h0
      rcases hdem_type C with hone | ⟨x, a_val, ⟨δ, hδ, hδval⟩, hdem_eq⟩
      · rw [hone, Nat.cast_one]
        obtain ⟨γ₀, hγ₀⟩ := (Finset.mem_filter.mp C.property).2
        exact point_bound6_one_5d (hcoords_of c3_out c4E) hc4E_coords hCp hCdim
          (jetPoint5Alg (extend (s γ₀))) (hhitT_le _ hγ₀)
      · let U := (dem C).image fun γ => jetPoint5Alg (extend (s γ))
        have hUcard : U.card = (dem C).card :=
          Finset.card_image_of_injOn ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono
            ((hdem_sub C).trans (hhitT_sub _)))
        rw [← hUcard]
        have hP_all : ∀ m ∈ (bvpPoly 133442 (g_of ZP.1) 133437 x a_val).support, Allowed3 c4E m :=
          bvpPoly_allowed3_c4E hp_g hpt_g hg_p (by omega) (by omega) x a_val
        have hP_not : bvpPoly 133442 (g_of ZP.1) 133437 x a_val ∉ C.val := fun hmem => by
          have h0 : evalAlg5 (extend (s δ)) (bvpPoly 133442 (g_of ZP.1) 133437 x a_val) = 0 := hhitT_le _ hδ hmem
          have hδΓ := hhitT_sub _ hδ
          have hZM := hZM_of δ hδ
          have hdeg : (s δ).natDegree < 133442 :=
            (hm.degree δ hδΓ).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977])
          exact hδval ((evalAlg5_bvpPoly_iff hdeg (hgon δ hδΓ hZM).1 (hgon δ hδΓ hZM).2 x a_val).mp h0)
        exact point_bound6_cut_5d (caps := ![c0, c1, c2, c3_out, c4E]) (hcoords_of c3_out c4E) hCp hCdim U
          (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact hhitT_le _ (hdem_sub C hγ))
          (bvpPoly 133442 (g_of ZP.1) 133437 x a_val) hP_all hP_not
          (fun z hz => by
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            have hγH := hdem_sub C hγ
            have hγΓ := hhitT_sub _ hγH
            have hZM := hZM_of γ hγH
            have hdeg : (s γ).natDegree < 133442 :=
              (hm.degree γ hγΓ).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977])
            have hval : (s γ).eval x = a_val := by
              have hγ' : γ ∈ (hitT ⟨ZP, ⟨S, C.val⟩⟩).filter (fun γ => (s γ).eval x = a_val) := by rwa [← hdem_eq]
              exact (Finset.mem_filter.mp hγ').2
            change evalAlg5 (extend (s γ)) (bvpPoly 133442 (g_of ZP.1) 133437 x a_val) = 0
            exact (evalAlg5_bvpPoly_iff hdeg (hgon γ hγΓ hZM).1 (hgon γ hγΓ hZM).2 x a_val).mpr hval)
    have hle_nat : (∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card) ≤ 2 * ∑ C ∈ M3ne.attach, (dem C).card := by
      rw [hsum_eq, ← hunion_eq, ← htot_eq]; exact hC_cap
    calc ((∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ)
        ≤ 2 * ∑ C ∈ M3ne.attach, ((dem C).card : ℚ) := by
            have hq : ((∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤
                ((2 * ∑ C ∈ M3ne.attach, (dem C).card : ℕ) : ℚ) := Nat.cast_le.mpr hle_nat
            simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using hq
      _ ≤ 2 * ∑ C ∈ M3ne.attach, mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C.val {4} :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ => hdem_le_deg C) (by norm_num)
      _ = 2 * ∑ C ∈ M3ne, mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
            rw [Finset.sum_attach M3ne (fun C => mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4})]
      _ ≤ 2 * ∑ C ∈ M3, mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_) (by norm_num)
            have hC_cur := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
            have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
              Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC_cur⟩⟩
            exact mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le)
  have hMain_per_S (ZP : {x // x ∈ Surfaces}) (S : Ideal GeoJets5Alg) (hS : S ∈ Graphs ZP.1)
      (c3_out : BJHCap) (a w_const : ℕ)
      (hw_eq : ∀ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C), wCurve ZP C = w_const) :
      ((a * w_const : ℕ) : ℚ) * ((∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤
        ∑ C ∈ Curves ZP S, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
    let M := (Curves ZP S).filter (fun C => IsMain ZP C)
    let M12 := M.filter (fun C => ¬ IsBranch3 ZP C)
    let M3 := M.filter (fun C => IsBranch3 ZP C)
    have hsplit_hit : (∑ C ∈ M, (hitT ⟨ZP, ⟨S, C⟩⟩).card) =
        (∑ C ∈ M12, (hitT ⟨ZP, ⟨S, C⟩⟩).card) + (∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card) := by
      have := (Finset.sum_filter_add_sum_filter_not M (fun C => IsBranch3 ZP C)
        (fun C => (hitT ⟨ZP, ⟨S, C⟩⟩).card)).symm
      rw [add_comm] at this; exact this
    have hsplit_rhs :
        (∑ C ∈ M, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4}) =
        (∑ C ∈ M12, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4}) +
        (∑ C ∈ M3, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4}) := by
      have := (Finset.sum_filter_add_sum_filter_not M (fun C => IsBranch3 ZP C)
        (fun C => ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4})).symm
      rw [add_comm] at this; exact this
    have h12_le :
        ((a * w_const : ℕ) : ℚ) * ((∑ C ∈ M12, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤
        ∑ C ∈ M12, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      have hCf := Finset.mem_filter.mp hC
      have hCm := Finset.mem_filter.mp hCf.1
      have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ MainTriples :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCm.1⟩⟩, hCm.2⟩
      have heff : effW ZP C = w_const := by simp only [effW, if_neg hCf.2, hw_eq C hCf.1]
      rw [heff]
      exact mul_le_mul_of_nonneg_left (hMain_b12 _ hT hCf.2 c3_out) (Nat.cast_nonneg _)
    have h3_le :
        ((a * w_const : ℕ) : ℚ) * ((∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤
        ∑ C ∈ M3, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
      have hb3 := hMain_b3_per_S ZP S hS c3_out
      calc ((a * w_const : ℕ) : ℚ) * ((∑ C ∈ M3, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ)
          ≤ ((a * w_const : ℕ) : ℚ) * (2 * ∑ C ∈ M3, mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4}) :=
            mul_le_mul_of_nonneg_left hb3 (Nat.cast_nonneg _)
        _ = ∑ C ∈ M3, ((a * (2 * w_const) : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
        _ = ∑ C ∈ M3, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
            refine Finset.sum_congr rfl fun C hC => ?_
            have hCf := Finset.mem_filter.mp hC
            have heff : effW ZP C = 2 * w_const := by simp only [effW, if_pos hCf.2, hw_eq C hCf.1]
            rw [heff]
    have hM_le :
        ∑ C ∈ M, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} ≤
        ∑ C ∈ Curves ZP S, ((a * effW ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4E]) C {4} := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_
      have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
      exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
    change ((a * w_const : ℕ) : ℚ) * ((∑ C ∈ M, (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤ _
    rw [hsplit_hit, Nat.cast_add, mul_add]
    exact (add_le_add h12_le h3_le).trans (hsplit_rhs.symm ▸ hM_le)
  let mainSumOf (ZP : {x // x ∈ Surfaces}) : ℕ :=
    ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card
  let Φ (c3 : BJHCap) (ZP : {x // x ∈ Surfaces}) : ℚ :=
    mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4E]) (cylinder ZP.1) {2, 3, 4}
  have hMain_eq : (∑ T ∈ MainTriples, (hitT T).card) = ∑ ZP ∈ Surfaces.attach, mainSumOf ZP := by
    unfold MainTriples AllTriples mainSumOf
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ZP _ => ?_; rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_; conv_rhs => rw [Finset.sum_filter]
  have hS0_per (ZP : {x // x ∈ Surfaces}) (ht0 : isS0 ZP.1 ZP.2 = true) (c3_out : BJHCap) (a : ℕ) (ha : 1 ≤ a)
      (hscale : a * c3_nk.1 ≤ c3_out.1 ∧ a * c3_nk.2.1 ≤ c3_out.2.1 ∧ a * c3_nk.2.2 ≤ c3_out.2.2) :
      ((a * l₁ * lZ : ℕ) : ℚ) * (mainSumOf ZP : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) * Φ c3_out ZP := by
    have hc3eq : c3Of ZP = c3_nk := by dsimp only [c3Of]; rw [if_pos ht0]
    rcases hZcases ZP.1 ZP.2 with ⟨_, hw0, _⟩ | ⟨h2, _⟩
    · have hfib := hfiber_pow_bound c3_out c4E ZP a ha (hc3eq.symm ▸ hscale); dsimp only at hfib
      have hle : ((a * lZ : ℕ) : ℚ) * (mainSumOf ZP : ℚ) ≤ Φ c3_out ZP := by
        unfold mainSumOf; rw [Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun S hS => hMain_per_S ZP S hS c3_out a lZ fun C hC => ?_).trans hfib
        have hvZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) lZ := by
          rcases (Finset.mem_filter.mp hC).2 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd (ht0.symm.trans h) (by decide)
        simp only [wCurve, ht0, ↓reduceIte, hvZ]
      rw [hw0, show ((a * l₁ * lZ : ℕ) : ℚ) * (mainSumOf ZP : ℚ) = (l₁ : ℚ) * (((a * lZ : ℕ) : ℚ) * (mainSumOf ZP : ℚ)) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    · exact absurd (ht0.symm.trans h2) (by decide)
  have hS2_per (ZP : {x // x ∈ Surfaces}) (ht2 : isS0 ZP.1 ZP.2 = false) (hl2 : 2 ≤ l₁) (c3_out : BJHCap) (b : ℕ) (hb : 1 ≤ b)
      (hscale : b * c1.1 ≤ c3_out.1 ∧ b * c1.2.1 ≤ c3_out.2.1 ∧ b * c1.2.2 ≤ c3_out.2.2) :
      ((b * (l₁ - 1) : ℕ) : ℚ) * (mainSumOf ZP : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) * Φ c3_out ZP := by
    have hc3eq : c3Of ZP = c1 := by dsimp only [c3Of]; rw [if_neg (by rw [ht2]; decide)]
    rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨_, _, hwlt, _, _⟩
    · exact absurd (ht2.symm.trans h0) (by decide)
    · have hfib := hfiber_pow_bound c3_out c4E ZP b hb (hc3eq.symm ▸ hscale); dsimp only at hfib
      have hle : ((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) * (mainSumOf ZP : ℚ) ≤ Φ c3_out ZP := by
        unfold mainSumOf; rw [Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun S hS => hMain_per_S ZP S hS c3_out b (l₁ - wZ ZP.1 ZP.2) fun C hC => ?_).trans hfib
        have hv1 : VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ := by
          rcases (Finset.mem_filter.mp hC).2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd (ht2.symm.trans h) (by decide)
          · exact h
        simp only [wCurve, ht2, Bool.false_eq_true, ↓reduceIte, hv1]
      have hw1 : 1 ≤ wZ ZP.1 ZP.2 := hwZ1 ZP.1 ZP.2
      have hw_ge : l₁ - 1 ≤ wZ ZP.1 ZP.2 * (l₁ - wZ ZP.1 ZP.2) := by
        have h1 : (wZ ZP.1 ZP.2 - 1) * (l₁ - wZ ZP.1 ZP.2 - 1) ≥ 0 := Nat.zero_le _
        zify [hw1, show wZ ZP.1 ZP.2 ≤ l₁ by omega, show 1 ≤ l₁ - wZ ZP.1 ZP.2 by omega, show 1 ≤ l₁ by omega] at h1 ⊢
        nlinarith
      have hmul_le : ((b * (l₁ - 1) : ℕ) : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) * ((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) := by
        have : b * (l₁ - 1) ≤ wZ ZP.1 ZP.2 * (b * (l₁ - wZ ZP.1 ZP.2)) := by
          rw [show wZ ZP.1 ZP.2 * (b * (l₁ - wZ ZP.1 ZP.2)) = b * (wZ ZP.1 ZP.2 * (l₁ - wZ ZP.1 ZP.2)) by ring]
          exact Nat.mul_le_mul_left b hw_ge
        exact_mod_cast this
      calc ((b * (l₁ - 1) : ℕ) : ℚ) * (mainSumOf ZP : ℚ)
          ≤ (wZ ZP.1 ZP.2 : ℚ) * ((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) * (mainSumOf ZP : ℚ) :=
            mul_le_mul_of_nonneg_right hmul_le (Nat.cast_nonneg _)
        _ = (wZ ZP.1 ZP.2 : ℚ) * (((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) * (mainSumOf ZP : ℚ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  have henx_finish (c3 : BJHCap) (d S : ℕ) (hd : 0 < d)
      (hQ : (d : ℚ) * (S : ℚ) ≤ (bjhMix ![c0, c1, c2, c3, c4E] : ℚ) / 13824) :
      S ≤ enxTerm c0 c1 c2 c3 c4E d := by
    have hdiv : (S : ℚ) ≤ (bjhMix ![c0, c1, c2, c3, c4E] : ℚ) / ((13824 * d : ℕ) : ℚ) := by
      rw [show ((13824 * d : ℕ) : ℚ) = 13824 * (d : ℚ) by push_cast; ring, ← div_div]
      exact (le_div_iff₀' (Nat.cast_pos.mpr hd)).mpr hQ
    have hq_nat : (S : ℚ) ≤ (enxTerm c0 c1 c2 c3 c4E d : ℚ) := by
      unfold enxTerm; rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
    exact_mod_cast hq_nat
  have hMain_bound :
      (∑ T ∈ MainTriples, (hitT T).card) ≤
        if noS2 then enxTerm c0 c1 c2 c3_nk c4E (l₁ * lZ) else mainSharedCostEnx c0 c1 c2 c3_nk c4E l₁ lZ := by
    rw [hMain_eq]
    by_cases hns : noS2 = true
    · simp only [hns, ↓reduceIte]
      have hvan_all := hnoS2 hns
      have htotQ : ((l₁ * lZ : ℕ) : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3_nk, c4E] : ℚ) / 13824 := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hBKK_sum c3_nk c4E hc3_ch hch_c4E Surfaces.attach)
        rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨_, hns_f, _⟩
        · simpa only [one_mul] using hS0_per ZP ht0 c3_nk 1 le_rfl ⟨by omega, by omega, by omega⟩
        · exact absurd (hns.symm.trans hns_f) (by decide)
      exact henx_finish c3_nk (l₁ * lZ) _ (Nat.mul_pos (by omega) (by omega)) htotQ
    · simp only [hns, ↓reduceIte]
      by_cases hl1_le : l₁ ≤ 1
      · have htotQ : ((l₁ * lZ : ℕ) : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            (bjhMix ![c0, c1, c2, c3_nk, c4E] : ℚ) / 13824 := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hBKK_sum c3_nk c4E hc3_ch hch_c4E Surfaces.attach)
          rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨_, _, hwlt, _⟩
          · simpa only [one_mul] using hS0_per ZP ht0 c3_nk 1 le_rfl ⟨by omega, by omega, by omega⟩
          · have := hwZ1 ZP.1 ZP.2; omega
        have hms : mainSharedCostEnx c0 c1 c2 c3_nk c4E l₁ lZ = enxTerm c0 c1 c2 c3_nk c4E (l₁ * lZ) := by
          unfold mainSharedCostEnx; rw [if_pos hl1_le]
        rw [hms]; exact henx_finish c3_nk (l₁ * lZ) _ (Nat.mul_pos (by omega) (by omega)) htotQ
      · have hl2 : 2 ≤ l₁ := by omega
        by_cases hc3_eq : c3_nk = c1
        · set d_min := min (l₁ * lZ) (l₁ - 1)
          have htotQ : (d_min : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
              (bjhMix ![c0, c1, c2, c1, c4E] : ℚ) / 13824 := by
            rw [Nat.cast_sum, Finset.mul_sum]
            refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hBKK_sum c1 c4E hch_c1 hch_c4E Surfaces.attach)
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht2, _⟩
            · have h0 := hS0_per ZP ht0 c1 1 le_rfl (by rw [hc3_eq]; exact ⟨by omega, by omega, by omega⟩)
              have hdle : (d_min : ℚ) ≤ ((1 * l₁ * lZ : ℕ) : ℚ) := by exact_mod_cast (by rw [one_mul]; exact min_le_left _ _ : d_min ≤ 1 * l₁ * lZ)
              nlinarith [show (0 : ℚ) ≤ (mainSumOf ZP : ℚ) from Nat.cast_nonneg _]
            · have h2 := hS2_per ZP ht2 hl2 c1 1 le_rfl ⟨by omega, by omega, by omega⟩
              have hdle : (d_min : ℚ) ≤ ((1 * (l₁ - 1) : ℕ) : ℚ) := by exact_mod_cast (by rw [one_mul]; exact min_le_right _ _ : d_min ≤ 1 * (l₁ - 1))
              nlinarith [show (0 : ℚ) ≤ (mainSumOf ZP : ℚ) from Nat.cast_nonneg _]
          have hms : mainSharedCostEnx c0 c1 c2 c3_nk c4E l₁ lZ = enxTerm c0 c1 c2 c1 c4E d_min := by
            unfold mainSharedCostEnx; rw [if_neg hl1_le, hc3_eq]; simp [d_min]
          rw [hms]; exact henx_finish c1 d_min _ (lt_min (Nat.mul_pos hl₁ hlZ) (by omega)) htotQ
        · let a := 100
          let b := max ((a * c3_nk.1 + c1.1 - 1) / c1.1) ((a * c3_nk.2.1 + c1.2.1 - 1) / c1.2.1)
          let c3s : BJHCap := (b * c1.1, b * c1.2.1, 0)
          have hb_pos : 1 ≤ b :=
            ((Nat.le_div_iff_mul_le hq₁_pos.1).mpr (by dsimp only [a, c1]; have := hc3_pos.1; have := hq₁_pos.1; omega)).trans (le_max_left _ _)
          have hch_c3s : Chamber3 c3s := ⟨by simp only [c3s]; omega, by simp only [c3s, c1]; exact Nat.mul_le_mul_left b hq₁_ch⟩
          have hsc0 : a * c3_nk.1 ≤ c3s.1 ∧ a * c3_nk.2.1 ≤ c3s.2.1 ∧ a * c3_nk.2.2 ≤ c3s.2.2 := by
            refine ⟨?_, ?_, by simp only [c3s, hc3_t0]; omega⟩
            · have h1 : a * c3_nk.1 ≤ ((a * c3_nk.1 + c1.1 - 1) / c1.1) * c1.1 := by
                have hdm := Nat.div_add_mod (a * c3_nk.1 + c1.1 - 1) c1.1
                have hml := Nat.mod_lt (a * c3_nk.1 + c1.1 - 1) hq₁_pos.1
                have hcm : ((a * c3_nk.1 + c1.1 - 1) / c1.1) * c1.1 = c1.1 * ((a * c3_nk.1 + c1.1 - 1) / c1.1) := Nat.mul_comm _ _
                dsimp only [c1] at *; have := hq₁_pos.1; omega
              exact h1.trans (Nat.mul_le_mul_right c1.1 (le_max_left _ _))
            · have h2 : a * c3_nk.2.1 ≤ ((a * c3_nk.2.1 + c1.2.1 - 1) / c1.2.1) * c1.2.1 := by
                have hdm := Nat.div_add_mod (a * c3_nk.2.1 + c1.2.1 - 1) c1.2.1
                have hml := Nat.mod_lt (a * c3_nk.2.1 + c1.2.1 - 1) hq₁_pos.2
                have hcm : ((a * c3_nk.2.1 + c1.2.1 - 1) / c1.2.1) * c1.2.1 = c1.2.1 * ((a * c3_nk.2.1 + c1.2.1 - 1) / c1.2.1) := Nat.mul_comm _ _
                dsimp only [c1] at *; have := hq₁_pos.2; omega
              exact h2.trans (Nat.mul_le_mul_right c1.2.1 (le_max_right _ _))
          have hsc2 : b * c1.1 ≤ c3s.1 ∧ b * c1.2.1 ≤ c3s.2.1 ∧ b * c1.2.2 ≤ c3s.2.2 :=
            ⟨le_rfl, le_rfl, by simp only [c3s, c1]; omega⟩
          set d_min := min (a * l₁ * lZ) (b * (l₁ - 1))
          have hd_pos : 0 < d_min := lt_min (by positivity) (Nat.mul_pos (by omega) (by omega))
          have htotQ : (d_min : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
              (bjhMix ![c0, c1, c2, c3s, c4E] : ℚ) / 13824 := by
            rw [Nat.cast_sum, Finset.mul_sum]
            refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hBKK_sum c3s c4E hch_c3s hch_c4E Surfaces.attach)
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht2, _⟩
            · have h0 := hS0_per ZP ht0 c3s a (by omega) hsc0
              have hdle : (d_min : ℚ) ≤ ((a * l₁ * lZ : ℕ) : ℚ) := by exact_mod_cast (min_le_left (a * l₁ * lZ) (b * (l₁ - 1)))
              nlinarith [show (0 : ℚ) ≤ (mainSumOf ZP : ℚ) from Nat.cast_nonneg _]
            · have h2 := hS2_per ZP ht2 hl2 c3s b hb_pos hsc2
              have hdle : (d_min : ℚ) ≤ ((b * (l₁ - 1) : ℕ) : ℚ) := by exact_mod_cast (min_le_right (a * l₁ * lZ) (b * (l₁ - 1)))
              nlinarith [show (0 : ℚ) ≤ (mainSumOf ZP : ℚ) from Nat.cast_nonneg _]
          have hms : mainSharedCostEnx c0 c1 c2 c3_nk c4E l₁ lZ = enxTerm c0 c1 c2 c3s c4E d_min := by
            unfold mainSharedCostEnx; have hne_b : (c3_nk == c1) = false := beq_false_of_ne hc3_eq
            rw [if_neg hl1_le, hne_b]; rfl
          rw [hms]; exact henx_finish c3s d_min _ hd_pos htotQ
  have hZero1_bound :
      (∑ T ∈ Zero1Triples, (hitT T).card) ≤
        if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0 := by
    by_cases hns : noS2 = true
    · simp only [hns, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hvan_all := hnoS2 hns
      have hemp : Zero1Triples = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro T _ h
        rcases hZcases T.1.1 T.1.2 with ⟨h0, _⟩ | ⟨_, hns_f, _⟩
        · exact absurd (h.2.symm.trans h0) (by decide)
        · exact absurd (hns.symm.trans hns_f) (by decide)
      simp [hemp]
    · have hns_f : noS2 = false := Bool.eq_false_iff.mpr hns
      simp only [hns_f, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      by_cases hl2 : 2 ≤ l₁
      · simp only [hl2, ↓reduceIte]
        have hsumQ : ((max 1 (l₁ - 2) : ℕ) : ℚ) * ((∑ T ∈ Zero1Triples, (hitT T).card : ℕ) : ℚ) ≤
            (bjhMix ![c0, c1, c2, c1, c1] : ℚ) / 13824 := by
          have hrew : (∑ T ∈ Zero1Triples, (hitT T).card) =
              ∑ ZP ∈ Surfaces.attach.filter (fun ZP => isS0 ZP.1 ZP.2 = false),
                ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card := by
            unfold Zero1Triples AllTriples
            rw [Finset.sum_filter, Finset.sum_sigma]
            conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ZP _ => ?_
            by_cases ht2 : isS0 ZP.1 ZP.2 = false
            · simp only [ht2, ↓reduceIte, and_true]; rw [Finset.sum_sigma]
              refine Finset.sum_congr rfl fun S _ => by conv_rhs => rw [Finset.sum_filter]
            · simp [ht2]
          rw [hrew, Nat.cast_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun ZP hZP => ?_).trans (hBKK_sum c1 c1 hch_c1 hch_c1 _)
          have ht2 : isS0 ZP.1 ZP.2 = false := (Finset.mem_filter.mp hZP).2
          have hc3eq : c3Of ZP = c1 := by dsimp only [c3Of]; rw [if_neg (by rw [ht2]; decide)]
          have hfib := hfiber_bound c1 ZP; dsimp only at hfib; rw [hc3eq] at hfib
          rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨_, _, hwlt, hZvan, _⟩
          · exact absurd (ht2.symm.trans h0) (by decide)
          · have hw1 : 1 ≤ wZ ZP.1 ZP.2 := hwZ1 ZP.1 ZP.2
            rw [Nat.cast_sum, Finset.mul_sum]
            calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                      ((max 1 (l₁ - 2) : ℕ) : ℚ) * ((hitT ⟨ZP, ⟨S, C⟩⟩).card : ℚ) := by
                    refine Finset.sum_congr rfl fun S _ => by rw [Nat.cast_sum, Finset.mul_sum]
              _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                    (wZ ZP.1 ZP.2 : ℚ) * ((effW ZP C : ℚ) *
                      (((l₁ - minOrd C (oldEmbedding (toGeneric Q₁)) l₁ : ℕ) : ℚ) * ((hitT ⟨ZP, ⟨S, C⟩⟩).card : ℚ))) := by
                    refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
                    have hCf := Finset.mem_filter.mp hC
                    have hnotB3 : ¬ IsBranch3 ZP C := fun hb => hCf.2 hb.1
                    have hnv1 : ¬ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ := fun hv => hCf.2 (Or.inr ⟨ht2, hv⟩)
                    have heff_eq : effW ZP C = max 1 (minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2) := by
                      simp only [effW, if_neg hnotB3, wCurve, ht2, Bool.false_eq_true, ↓reduceIte, hnv1]
                    have hmo : minOrd C (oldEmbedding (toGeneric Q₁)) l₁ = multiOrder (exists_minimal_proper_hasse_cut hnv1).choose := by
                      dsimp only [minOrd]; rw [dif_neg hnv1]
                    have hmlt : minOrd C (oldEmbedding (toGeneric Q₁)) l₁ < l₁ := by
                      rw [hmo]; exact (exists_minimal_proper_hasse_cut hnv1).choose_spec.1
                    have hle_comap : ZP.1 ≤ C.comap oldEmbedding := fun g hg =>
                      (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hCf.1).1).1.2)
                        ((le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hS).1).1.2)
                          (Ideal.mem_map_of_mem oldEmbedding hg))
                    have hCvan_w : VanishesTo C (oldEmbedding (toGeneric Q₁)) (wZ ZP.1 ZP.2) :=
                      vanishesTo_oldEmbedding_of_le_comap_5d hle_comap hZvan
                    have hw_le_m : wZ ZP.1 ZP.2 ≤ minOrd C (oldEmbedding (toGeneric Q₁)) l₁ := by
                      rw [hmo]; by_contra! hlt
                      exact (exists_minimal_proper_hasse_cut hnv1).choose_spec.2.1 (hCvan_w _ hlt)
                    set mC := minOrd C (oldEmbedding (toGeneric Q₁)) l₁
                    have hprod_ge : max 1 (l₁ - 2) ≤ wZ ZP.1 ZP.2 * (max 1 (mC - wZ ZP.1 ZP.2) * (l₁ - mC)) := by
                      have hab : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x + y - 1 ≤ x * y := fun x y hx hy => by
                        have h1 : x - 1 ≤ (x - 1) * y := Nat.le_mul_of_pos_right _ hy
                        have h2 : (x - 1) * y + y = x * y := by
                          rw [show (x - 1) * y + y = (x - 1 + 1) * y by ring, Nat.sub_add_cancel hx]
                        omega
                      by_cases heq : mC = wZ ZP.1 ZP.2
                      · rw [heq, Nat.sub_self, max_eq_left (Nat.zero_le 1), one_mul]
                        have hxy := hab (wZ ZP.1 ZP.2) (l₁ - wZ ZP.1 ZP.2) hw1 (by omega)
                        omega
                      · have hgt : 1 ≤ mC - wZ ZP.1 ZP.2 := by omega
                        rw [max_eq_right hgt, ← mul_assoc]
                        have hxy := hab (wZ ZP.1 ZP.2) (mC - wZ ZP.1 ZP.2) hw1 hgt
                        have hxyz := hab (wZ ZP.1 ZP.2 * (mC - wZ ZP.1 ZP.2)) (l₁ - mC) (Nat.mul_pos hw1 hgt) (by omega)
                        omega
                    rw [heff_eq, ← mul_assoc, ← mul_assoc]
                    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                    have hq : ((max 1 (l₁ - 2) : ℕ) : ℚ) ≤ ((wZ ZP.1 ZP.2 * max 1 (mC - wZ ZP.1 ZP.2) * (l₁ - mC) : ℕ) : ℚ) := by
                      exact_mod_cast (by rw [mul_assoc]; exact hprod_ge)
                    simpa only [Nat.cast_mul] using hq
              _ ≤ (wZ ZP.1 ZP.2 : ℚ) * ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                    (effW ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c1, c1]) C {4} := by
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun C hC => ?_
                    have hCf := Finset.mem_filter.mp hC
                    have hnv1 : ¬ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ := fun hv => hCf.2 (Or.inr ⟨ht2, hv⟩)
                    have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩
                    have hz := hZero_of_not_van _ hT c1 c1 Q₁ l₁ hQ₁_allowed
                      (fun γ hγ => by simpa only [hns_f, Bool.false_eq_true, ↓reduceIte] using hQ₁ord γ (hhitT_sub _ hγ)) hnv1
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
              _ ≤ (wZ ZP.1 ZP.2 : ℚ) * ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                    (effW ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c1, c1]) C {4} := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_) (Nat.cast_nonneg _)
                    have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                    exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _
                      (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
              _ ≤ (wZ ZP.1 ZP.2 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c1, c1]) (cylinder ZP.1) {2, 3, 4} :=
                    mul_le_mul_of_nonneg_left hfib (Nat.cast_nonneg _)
        have hdiv : ((∑ T ∈ Zero1Triples, (hitT T).card : ℕ) : ℚ) ≤
            (bjhMix ![c0, c1, c2, c1, c1] : ℚ) / ((13824 * max 1 (l₁ - 2) : ℕ) : ℚ) := by
          have hpos : (0 : ℚ) < ((max 1 (l₁ - 2) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
          rw [show ((13824 * max 1 (l₁ - 2) : ℕ) : ℚ) = 13824 * ((max 1 (l₁ - 2) : ℕ) : ℚ) by push_cast; ring, ← div_div]
          exact (le_div_iff₀' hpos).mpr hsumQ
        have hq_nat : ((∑ T ∈ Zero1Triples, (hitT T).card : ℕ) : ℚ) ≤
            (cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) : ℚ) := by
          rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
        exact_mod_cast hq_nat
      · simp only [hl2, ↓reduceIte]
        have hemp : Zero1Triples = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro T _ h
          rcases hZcases T.1.1 T.1.2 with ⟨h0, _⟩ | ⟨_, _, hwlt, _⟩
          · exact absurd (h.2.symm.trans h0) (by decide)
          · have := hwZ1 T.1.1 T.1.2; omega
        simp [hemp]
  have hZero3_bound :
      (∑ T ∈ Zero3Triples, (hitT T).card) ≤ cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) := by
    have hsumQ : ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ T ∈ Zero3Triples, (hitT T).card : ℕ) : ℚ) ≤
        (bjhMix ![c0, c1, c2, c3_nk, c3_nk] : ℚ) / 13824 := by
      have hrew : (∑ T ∈ Zero3Triples, (hitT T).card) =
          ∑ ZP ∈ Surfaces.attach.filter (fun ZP => isS0 ZP.1 ZP.2 = true),
            ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card := by
        unfold Zero3Triples AllTriples
        rw [Finset.sum_filter, Finset.sum_sigma]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ZP _ => ?_
        by_cases ht0 : isS0 ZP.1 ZP.2 = true
        · simp only [ht0, ↓reduceIte, and_true]; rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun S _ => by conv_rhs => rw [Finset.sum_filter]
        · simp [ht0]
      rw [hrew, Nat.cast_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun ZP hZP => ?_).trans (hBKK_sum c3_nk c3_nk hc3_ch hc3_ch _)
      have ht0 : isS0 ZP.1 ZP.2 = true := (Finset.mem_filter.mp hZP).2
      have hc3eq : c3Of ZP = c3_nk := by dsimp only [c3Of]; rw [if_pos ht0]
      rcases hZcases ZP.1 ZP.2 with ⟨_, hw0, hQb, hQj, hQord⟩ | ⟨h2, _⟩
      · have hfib := hfiber_bound c3_nk ZP; dsimp only at hfib; rw [hc3eq] at hfib
        have hQrow_all : ∀ m ∈ (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))).support, Allowed3 c3_nk m := fun m hm =>
          allowed3_mono (a := (c3_nk.1, c3_nk.2.1, 0)) (b := c3_nk) le_rfl le_rfl (Nat.zero_le _)
            (hrow_allowed _ c3_nk.1 c3_nk.2.1 hQb hQj m hm)
        have hle1 : ((max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) ≤
            mixedDegree6 (capFamily6 ![c0, c1, c2, c3_nk, c3_nk]) (cylinder ZP.1) {2, 3, 4} := by
          rw [Nat.cast_sum, Finset.mul_sum]
          calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                    ((max 1 (lZ - 1) : ℕ) : ℚ) * ((hitT ⟨ZP, ⟨S, C⟩⟩).card : ℚ) := by
                  refine Finset.sum_congr rfl fun S _ => by rw [Nat.cast_sum, Finset.mul_sum]
            _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                  (effW ZP C : ℚ) * (((lZ - minOrd C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ : ℕ) : ℚ) * ((hitT ⟨ZP, ⟨S, C⟩⟩).card : ℚ)) := by
                  refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun C hC => ?_
                  have hCf := Finset.mem_filter.mp hC
                  have hnotB3 : ¬ IsBranch3 ZP C := fun hb => hCf.2 hb.1
                  have hnvZ : ¬ VanishesTo C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ := fun hv => hCf.2 (Or.inl ⟨ht0, hv⟩)
                  have heff_eq : effW ZP C = max 1 (minOrd C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ) := by
                    simp only [effW, if_neg hnotB3, wCurve, ht0, ↓reduceIte, QZ, hnvZ]
                  have hmo : minOrd C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ = multiOrder (exists_minimal_proper_hasse_cut hnvZ).choose := by
                    dsimp only [minOrd]; rw [dif_neg hnvZ]
                  have hmlt : minOrd C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ < lZ := by
                    rw [hmo]; exact (exists_minimal_proper_hasse_cut hnvZ).choose_spec.1
                  set mC := minOrd C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ
                  have hprod_ge : max 1 (lZ - 1) ≤ max 1 mC * (lZ - mC) := by
                    by_cases hm0 : mC = 0
                    · rw [hm0, Nat.sub_zero, max_eq_left (Nat.zero_le 1), one_mul]; omega
                    · have hm1 : 1 ≤ mC := by omega
                      rw [max_eq_right hm1]
                      have h1 : mC - 1 ≤ (mC - 1) * (lZ - mC) := Nat.le_mul_of_pos_right _ (by omega)
                      have h2 : (mC - 1) * (lZ - mC) + (lZ - mC) = mC * (lZ - mC) := by
                        rw [show (mC - 1) * (lZ - mC) + (lZ - mC) = (mC - 1 + 1) * (lZ - mC) by ring, Nat.sub_add_cancel hm1]
                      omega
                  rw [heff_eq, ← mul_assoc]
                  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                  have hq : ((max 1 (lZ - 1) : ℕ) : ℚ) ≤ ((max 1 mC * (lZ - mC) : ℕ) : ℚ) := by exact_mod_cast hprod_ge
                  simpa only [Nat.cast_mul] using hq
            _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                  (effW ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_nk, c3_nk]) C {4} := by
                  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
                  have hCf := Finset.mem_filter.mp hC
                  have hnvZ : ¬ VanishesTo C (oldEmbedding (toGeneric (Qrow ZP.1 ZP.2))) lZ := fun hv => hCf.2 (Or.inl ⟨ht0, hv⟩)
                  have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                    Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩
                  have hSf := Finset.mem_filter.mp hS
                  have hQord_C : ∀ γ ∈ hitT ⟨ZP, ⟨S, C⟩⟩, OrderAt (Qrow ZP.1 ZP.2) (extend (s γ)) lZ := fun γ hγ => by
                    have hγΓ := hhitT_sub _ hγ
                    have hZM : ZP.1 ≤ markIdeal (extend (s γ)) := fun g hg => by
                      have h1' : oldEmbedding g ∈ C := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hCf.1).1).1.2)
                        ((le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hSf.1).1.2) (Ideal.mem_map_of_mem oldEmbedding hg))
                      have h0 : evalAlg5 (extend (s γ)) (oldEmbedding g) = 0 := hhitT_le _ hγ h1'
                      rwa [evalAlg5_oldEmbedding_5d] at h0
                    exact hQord γ hγΓ hZM
                  exact mul_le_mul_of_nonneg_left (hZero_of_not_van _ hT c3_nk c3_nk (Qrow ZP.1 ZP.2) lZ hQrow_all hQord_C hnvZ) (Nat.cast_nonneg _)
            _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                  (effW ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_nk, c3_nk]) C {4} := by
                  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_
                  have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                    Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                  exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
            _ ≤ _ := hfib
        rw [hw0, show ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ) =
            (l₁ : ℚ) * (((max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hitT ⟨ZP, ⟨S, C⟩⟩).card : ℕ) : ℚ)) by push_cast; ring]
        exact mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
      · exact absurd (ht0.symm.trans h2) (by decide)
    have hdiv : ((∑ T ∈ Zero3Triples, (hitT T).card : ℕ) : ℚ) ≤
        (bjhMix ![c0, c1, c2, c3_nk, c3_nk] : ℚ) / ((13824 * l₁ * max 1 (lZ - 1) : ℕ) : ℚ) := by
      have hlq : (0 : ℚ) < ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      rw [show ((13824 * l₁ * max 1 (lZ - 1) : ℕ) : ℚ) = 13824 * ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) by push_cast; ring, ← div_div]
      exact (le_div_iff₀' hlq).mpr hsumQ
    have hq_nat : ((∑ T ∈ Zero3Triples, (hitT T).card : ℕ) : ℚ) ≤
        (cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) : ℚ) := by
      rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
    exact_mod_cast hq_nat
  have hall_sub : AllTriples ⊆ MainTriples ∪ Zero1Triples ∪ Zero3Triples := fun T hT => by
    by_cases hM : IsMain T.1 T.2.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hM⟩))
    · cases ht : isS0 T.1.1 T.1.2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hM, ht⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hM, ht⟩)
  have hsum_union_le : ∀ (A B : Finset (Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)),
      ∑ T ∈ A ∪ B, (hitT T).card ≤ (∑ T ∈ A, (hitT T).card) + ∑ T ∈ B, (hitT T).card := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun T => (hitT T).card); omega
  have hcard_le : Γ.card ≤
      (∑ T ∈ MainTriples, (hitT T).card) +
      (∑ T ∈ Zero1Triples, (hitT T).card) +
      (∑ T ∈ Zero3Triples, (hitT T).card) := by
    calc Γ.card ≤ (AllTriples.biUnion hitT).card := Finset.card_le_card hcover_Γ
      _ ≤ ∑ T ∈ AllTriples, (hitT T).card := Finset.card_biUnion_le
      _ ≤ ∑ T ∈ MainTriples ∪ Zero1Triples ∪ Zero3Triples, (hitT T).card := Finset.sum_le_sum_of_subset hall_sub
      _ ≤ (∑ T ∈ MainTriples ∪ Zero1Triples, (hitT T).card) + ∑ T ∈ Zero3Triples, (hitT T).card := hsum_union_le _ _
      _ ≤ (∑ T ∈ MainTriples, (hitT T).card) + (∑ T ∈ Zero1Triples, (hitT T).card) + ∑ T ∈ Zero3Triples, (hitT T).card := by
          have := hsum_union_le MainTriples Zero1Triples; omega
  exact hcard_le.trans (Nat.add_le_add (Nat.add_le_add hMain_bound hZero1_bound) hZero3_bound)

theorem bkk_4cut_gen_5D_enext {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : Irreducible f) (ht : 0 < (shape f).t)
    {p_f p_g : Shape} (hp_g : K1_13_7_1.Chamber p_g) (hpt_g : 1 ≤ p_g.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4) (hproper₁ : ¬ f ∣ Q₁)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hq₁_b : q₁.b ≤ 35000) (hq₁_j : q₁.j ≤ 15000)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (noS2 : Bool)
    (hQ₁ord : ∀ γ ∈ Γ, OrderAt Q₁ (extend (s γ)) (if noS2 then 1 else l₁))
    (hprod_lt_p : p_f.b * q₁.b < K1.p)
    (c3_nk : BJHCap) (hc3_ch : Chamber3 c3_nk) (hc3_t0 : c3_nk.2.2 = 0)
    (hc3_pos : 1 ≤ c3_nk.1 ∧ 1 ≤ c3_nk.2.1)
    (hc3_b : c3_nk.1 ≤ 35000) (hc3_j : c3_nk.2.1 ≤ 15000)
    {lZ : ℕ} (hlZ : 1 ≤ lZ)
    (hw_cap : 2 * max l₁ lZ ≤ 1000)
    (S_keep : Finset (Ideal GeoJets))
    (hnoS2 : noS2 = true →
      ∀ (ZP : Ideal GeoJets) (hZ : ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset), ZP ∉ S_keep →
        (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
        (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime)
    (hnot_keep : ∀ γ ∈ Γ, ∀ ZP ∈ S_keep, ¬ (ZP ≤ markIdeal (extend (s γ))))
    (g_of : Ideal GeoJets → Row 4)
    (hg_box : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of ZP)) p_g ∧ toGeneric (g_of ZP) ∈ ZP ∧ toGeneric (separant (g_of ZP)) ∉ ZP ∧
      Invariant (g_of ZP) ZP ∧ toGeneric (K1_13_6.membershipTest (g_of ZP)) ∉ ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (g_of ZP) (extend (s γ)) = 0 ∧
        atJet (separant (g_of ZP)) (extend (s γ)) ≠ 0) ∧
      (∀ C4 : Ideal GeoJets, (divisorIdeal ZP (K1_13_6.membershipTest (g_of ZP))).IsMinimalPrime C4 →
        Invariant (g_of ZP) C4 → ∀ γ ∈ Γ, ¬ C4 ≤ markIdeal (extend (s γ))))
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁) →
      ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c3_nk.1 ∧ (shape Q_Z).j ≤ c3_nk.2.1 ∧ toGeneric Q_Z ∉ ZP ∧
        ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let bg' := max p_g.b (max (p_g.j + 1) 5)
    let jg' := max p_g.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bg' (jg' + 1), jg' + 1, 1)
    let c4E : BJHCap := bjhLiftedCap p_g 133669
    Γ.card ≤
      (if noS2 then enxTerm c0 c1 c2 c3_nk c4E (l₁ * lZ) else mainSharedCostEnx c0 c1 c2 c3_nk c4E l₁ lZ) +
      (if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0) +
      cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) :=
  bkk_4cut_gen_5D_enext_cov hm f hf ht hp_g hpt_g hf_box hon Q₁ hproper₁ hq₁_pos hq₁_ch hQ₁_box hq₁_b hq₁_j
    hl₁ noS2 hQ₁ord c3_nk hc3_ch hc3_t0 hc3_pos hc3_b hc3_j hlZ hw_cap S_keep
    (fun ZP hZ _ _ => by
      have hZmin := Ideal.mem_minimalPrimesFinset.mp hZ
      obtain ⟨hloc, _⟩ := cutCycle_bounds_77 hf ht hproper₁
      have hle1 := (hloc ZP hZmin).2.2
      have hle2 : ((shape f).b * (shape Q₁).b : ℕ) < K1.p :=
        (Nat.mul_le_mul hf_box.1 hQ₁_box.1).trans_lt hprod_lt_p
      exact K1_13_6_3_1_1.proof f Q₁ ZP hZmin (hle1.trans_lt (by exact_mod_cast hle2)))
    hnoS2
    (fun γ hγ => by
      have hQ₁0 : atJet Q₁ (extend (s γ)) = 0 := atJet_eq_zero_of_orderAt_5d (hQ₁ord γ hγ) (by split_ifs <;> omega)
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      have hIJ : intersectionIdeal f Q₁ ≤ markIdeal (extend (s γ)) := by
        rw [intersectionIdeal, Ideal.span_le]; intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg'
        · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
        · rw [Set.mem_singleton_iff.mp hg']; exact K1_13_6_1.mem_markIdeal.mpr hQ₁0
      obtain ⟨ZP, hZmin, hZle⟩ := Ideal.exists_minimalPrimes_le hIJ
      exact ⟨ZP, Ideal.mem_minimalPrimesFinset.mpr hZmin, fun hk => hnot_keep γ hγ ZP hk hZle, hZle⟩)
    g_of hg_box hcut_bad


end

end Koala6978.Jet4.Subcase2b5D
