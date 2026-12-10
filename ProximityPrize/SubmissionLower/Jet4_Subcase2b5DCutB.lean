import ProximityPrize.SubmissionLower.Jet4_Subcase2b5D

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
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

private theorem point_degree6_5d_b {caps : Fin 5 → BJHCap}
    (z : Fin 5 → GeoField) :
    mixedDegree6 (capFamily6 caps) (pointIdeal z) ∅ = 1 := by
  rw [Koala6978.Jet4.Case2C.mixedDegree6_empty]
  let A := Low48BentCycle.diagonalExponents (capFamily6 caps) (K1_13_6_2_4_1.positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (pointIdeal z).comap (MvPolynomial.monomialMap GeoField A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let _ := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold Low48BentCycle.mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal z).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

/-- Internal core of `bkk_4cut_bvp_5D_gen_sub`, taking `hWdim_in : ∀ W ∈ Surfaces_in, K1_13_6_3.dimension W = 2`
    instead of `0 < (shape f₀).t`, so it works for BOTH `t ≥ 1` and `t = 0` (`Row 3`) factors! -/
theorem bkk_4cut_bvp_5D_gen_sub_dim2 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f₀ f₁ : Row 4) (hf₀ : Irreducible f₀) (hproper : ¬ f₀ ∣ f₁)
    {c0 c1 c2 c3 c4b c_sep c_z : BJHCap}
    (hch0 : Chamber3 c0) (hch1 : Chamber3 c1) (hch2 : Chamber3 c2) (hch3 : Chamber3 c3)
    (hch4b : Chamber3 c4b) (hch_sep : Chamber3 c_sep) (hch_z : Chamber3 c_z)
    (hc2_coords : 4 ≤ c2.2.1 ∧ 1 ≤ c2.2.2 ∧ c2.2.1 ≤ c2.1)
    (hf₀_all : ∀ m ∈ (oldEmbedding (toGeneric f₀)).support, Allowed3 c0 m)
    (hf₁_all : ∀ m ∈ (oldEmbedding (toGeneric f₁)).support, Allowed3 c1 m)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f₀ f₁).minimalPrimesFinset)
    (hWdim_in : ∀ W ∈ Surfaces_in, K1_13_6_3.dimension W = 2)
    (Γ_W : Ideal GeoJets → Finset K1.K)
    (hΓW_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ)
    (hSurf_cov : ∀ γ ∈ Γ, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (useBvp hasSep hasZero : Bool)
    {w_min w_zero : ℕ} (hw_min : 1 ≤ w_min) (hw_zero : 1 ≤ w_zero)
    (hcut_W : ∀ W (hWin : W ∈ Surfaces_in),
      (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      ∃ (wW : ℕ) (QW : GeoJets),
        1 ≤ wW ∧
        (wW : ℕ∞) ≤ cycleLength (intersectionIdeal f₀ f₁) W
          (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
        QW ∉ W ∧
        (∀ m ∈ (oldEmbedding QW).support, Allowed3 c3 m) ∧
        (∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding QW) = 0) ∧
        (∀ C4 (hC4m : C4 ∈ (W ⊔ Ideal.span {QW}).minimalPrimesFinset),
          (∃ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ))) →
          ∃ (wC : ℕ), 1 ≤ wC ∧
            (wC : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {QW}) C4 (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime ∧
            ((w_min ≤ wW * wC ∧
              ((useBvp = true ∧ ∃ γ₀ ∈ Γ_W W, ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
               (useBvp = true ∧ ∃ gC : Row 4,
                 toGeneric gC ∈ C4 ∧ toGeneric (separant gC) ∉ C4 ∧
                 (∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 gC))).support, Allowed3 c2 m) ∧
                 (∀ x y : K1.K, ∀ m ∈ (bvpPoly 133442 gC 133437 x y).support, Allowed3 c4b m) ∧
                 (∀ m ∈ (oldEmbedding (toGeneric (separant gC))).support, Allowed3 c_sep m) ∧
                 (∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet gC (extend (s γ)) = 0) ∧
                 (hasSep = false → ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet (separant gC) (extend (s γ)) ≠ 0)) ∨
               (∃ hC : GeoJets, hC ∉ C4 ∧
                 (∀ m ∈ (oldEmbedding hC).support, Allowed3 c4b m) ∧
                 ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → hC ∈ markIdeal (extend (s γ))) ∨
               (∃ gC : Row 4,
                 toGeneric gC ∈ C4 ∧ toGeneric (separant gC) ∉ C4 ∧
                 (∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 gC))).support, Allowed3 c2 m) ∧
                 (∀ m ∈ (oldEmbedding (toGeneric (separant gC))).support, Allowed3 c_sep m) ∧
                 (∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet gC (extend (s γ)) = 0) ∧
                 (hasSep = false → ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet (separant gC) (extend (s γ)) ≠ 0) ∧
                 ∀ C5 ∈ (sectionIdeal (cylinder C4) (toAlg5 (toGenericField5 (flowRow4To5 gC)))).minimalPrimesFinset,
                   oldEmbedding (toGeneric (separant gC)) ∉ C5 →
                   (∃ γ ∈ Γ_W W, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))) →
                   ∃ E : GeoJets5Alg,
                     (∀ m ∈ E.support, Allowed3 c4b m) ∧
                     E ∉ C5 ∧
                     ∀ γ ∈ Γ_W W, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) → evalAlg5 (extend (s γ)) E = 0))) ∨
             (hasZero = true ∧ w_zero ≤ wW * wC ∧
              ∃ hC : GeoJets, hC ∉ C4 ∧
                (∀ m ∈ (oldEmbedding hC).support, Allowed3 c_z m) ∧
                ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → hC ∈ markIdeal (extend (s γ)))))) :
    Γ.card ≤
      (if useBvp then
        cdivNat (errors6977 * bjhMixFast c0 c1 c2 c3 c4b + incidenceGap6977 * bjhMixFast c0 c1 c2 c3 (4, 4, 1))
          (13824 * w_min * incidenceGap6977)
      else
        cdivNat (bjhMixFast c0 c1 c2 c3 c4b) (13824 * w_min)) +
      (if hasSep then cdivNat (bjhMixFast c0 c1 c2 c3 c_sep) (13824 * w_min) else 0) +
      (if hasZero then cdivNat (bjhMixFast c0 c1 c2 c3 c_z) (13824 * w_zero) else 0) := by
  classical
  let c4pt : BJHCap := (4, 4, 1)
  have hch_c4pt : Chamber3 c4pt := ⟨by decide, by decide⟩
  have hcoords_of (c4 : BJHCap) :
      ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 ![c0, c1, c2, c3, c4] i := fun v => by
    refine ⟨2, ?_⟩; change Allowed3 (bjhScale 6 c2) (Finsupp.single v 1)
    fin_cases v <;> simp [Allowed3, bjhScale] <;> omega
  have h0_of (caps : Fin 5 → BJHCap) (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  let J0 := sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f₀))
  let J1 := sectionIdeal J0 (oldEmbedding (toGeneric f₁))
  let Surfaces : Finset (Ideal GeoJets) :=
    Surfaces_in.filter fun W => ∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))
  have hW_ex (W : {x // x ∈ Surfaces}) :=
    hcut_W W.1 (Finset.mem_filter.mp W.2).1 (Finset.mem_filter.mp W.2).2
  choose wW QW hwW1 hwWlen hQWnot hQWall hQWon hC4_ex using hW_ex
  have hBKK_sum (c4 : BJHCap) (hc4 : Chamber3 c4) :
      (∑ W ∈ Surfaces.attach, (wW W : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder W.1) {2, 3, 4}) ≤
        (bjhMix ![c0, c1, c2, c3, c4] : ℚ) / 13824 := by
    let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
    let B := capFamily6 caps
    have hch : ∀ i, Chamber3 (caps i) := fun i => by fin_cases i; exact hch0; exact hch1; exact hch2; exact hch3; exact hc4
    obtain ⟨hreg1, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f₀ f₁ hf₀ hproper
    have hreg0 : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f₀))) := by
      apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne (K1_13_6_3_6.toGeneric_ne_zero hf₀.ne_zero)
    have hJ0dim : DimLE J0 4 := K1_13_6_2_4.dim_le_after_section hreg0 K1_13_6_2_4.ambient_dim
    have hJ1dim : DimLE J1 3 := K1_13_6_2_4.dim_le_after_section hreg1 hJ0dim
    have hcomp : ∀ W ∈ Surfaces.attach, ∃ hc : J1.IsMinimalPrime (cylinder W.1),
        (wW W : ℕ∞) ≤ LengthAt J1 (cylinder W.1) hc.isPrime := fun W _ => by
      have hWmin := Ideal.mem_minimalPrimesFinset.mp (hSurf_sub (Finset.mem_filter.mp W.2).1)
      obtain ⟨_, hc, hl⟩ := hAlg W.1 hWmin
      exact ⟨hc, (hwWlen W).trans hl⟩
    have hinj : Set.InjOn (fun W : {x // x ∈ Surfaces} => cylinder W.1) (Surfaces.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (K1_13_6_2_4.cylinder_injective h)
    have hs := cycleComparison6 B (h0_of caps) (hcoords_of c4) J1 {2, 3, 4} hJ1dim Surfaces.attach
      (fun W => cylinder W.1) wW hinj hcomp
    have hcut1 := properCut6 B (h0_of caps) J0 {2, 3, 4} 1 (by decide) hJ0dim
      (oldEmbedding (toGeneric f₁)) (fun k _ hk => pow_support_cap6_5d hf₁_all k hk) hreg1
    have hcut0 := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide) K1_13_6_2_4.ambient_dim
      (oldEmbedding (toGeneric f₀)) (fun k _ hk => pow_support_cap6_5d hf₀_all k hk) hreg0
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcut0
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact (hs.trans (hcut1.trans hcut0)).trans hab
  have hcyl_cut (W : {x // x ∈ Surfaces}) (C4 : Ideal GeoJets)
      (hC4m : (W.1 ⊔ Ideal.span {QW W}).IsMinimalPrime C4) :
      (sectionIdeal (cylinder W.1) (oldEmbedding (QW W))).IsMinimalPrime (cylinder C4) ∧
      cycleLength (W.1 ⊔ Ideal.span {QW W}) C4 hC4m.isPrime ≤
        LengthAt (sectionIdeal (cylinder W.1) (oldEmbedding (QW W))) (cylinder C4)
          ((K1_13_6_2_4_4.cylinder_minimal hC4m).isPrime) := by
    have hmap_eq : (W.1 ⊔ Ideal.span {QW W}).map oldEmbedding = sectionIdeal (cylinder W.1) (oldEmbedding (QW W)) := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
    have hcyl_mp := K1_13_6_2_4_4.cylinder_minimal hC4m
    rw [cylinder, hmap_eq] at hcyl_mp
    refine ⟨hcyl_mp, ?_⟩
    have hlen := K1_13_6_2_4_4.cylinder_length (W.1 ⊔ Ideal.span {QW W}) C4 hC4m.isPrime
    change cycleLength (W.1 ⊔ Ideal.span {QW W}) C4 hC4m.isPrime ≤
      LengthAt (sectionIdeal (cylinder W.1) (oldEmbedding (QW W))) (cylinder C4) _
    rw [← hmap_eq]; exact hlen.le
  let Curves4 (W : {x // x ∈ Surfaces}) : Finset (Ideal GeoJets) :=
    (W.1 ⊔ Ideal.span {QW W}).minimalPrimesFinset.filter fun C4 =>
      ∃ γ ∈ Γ_W W.1, C4 ≤ markIdeal (extend (s γ))
  have hC4_data (W : {x // x ∈ Surfaces}) (C4 : {x // x ∈ Curves4 W}) :=
    hC4_ex W C4.1 (Finset.mem_filter.mp C4.2).1 (Finset.mem_filter.mp C4.2).2
  choose wC hwC1 hwClen hC4_case using hC4_data
  let hit4 (W : Ideal GeoJets) (C4 : Ideal GeoJets) : Finset K1.K :=
    (Γ_W W).filter fun γ => C4 ≤ markIdeal (extend (s γ))
  -- Reusable 4D vertical-line cut helper on `(W, C4)`: ANY `hC ∉ C4` in `c4_cut` vanishing on `Γ_sub ⊆ hit4 W.1 C4.1` bounds `Γ_sub.card ≤ mixedDegree6(c4_cut)`!
  have hcut_4D_le (W : {x // x ∈ Surfaces}) (C4 : {x // x ∈ Curves4 W})
      (c4_cut : BJHCap) (Γ_sub : Finset K1.K) (hsub : Γ_sub ⊆ hit4 W.1 C4.1)
      (hC : GeoJets) (hhC_not : hC ∉ C4.1)
      (hhC_all : ∀ m ∈ (oldEmbedding hC).support, Allowed3 c4_cut m)
      (hhC_on : ∀ γ ∈ Γ_sub, hC ∈ markIdeal (extend (s γ))) :
      (Γ_sub.card : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4_cut]) (cylinder C4.1) {2, 4} := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp (hSurf_sub (Finset.mem_filter.mp W.2).1)
    have hC4min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp C4.2).1
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f₀ f₁ hf₀ hproper
    obtain ⟨hWdim, hcW, _⟩ := hAlg W.1 hWmin
    have hQWnotC : oldEmbedding (QW W) ∉ cylinder W.1 := fun hm =>
      hQWnot W (Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc W.1 ▸ hm)
    have hcC4 := (hcyl_cut W C4.1 hC4min).1
    have hC4dim : OfDim (cylinder C4.1) 2 := K1_13_6_2_4_5.dim_after_proper_cut hcW.isPrime hWdim hQWnotC hcC4
    have hhC_notC : oldEmbedding hC ∉ cylinder C4.1 := fun hm =>
      hhC_not (Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc C4.1 ▸ hm)
    let Pts4 : Finset (Ideal GeoJets) :=
      (C4.1 ⊔ Ideal.span {hC}).minimalPrimesFinset.filter fun P0 =>
        ∃ γ ∈ Γ_sub, P0 ≤ markIdeal (extend (s γ))
    have hP0_uniq (P0 : Ideal GeoJets) (hP0 : P0 ∈ Pts4) :
        ∃ γ₀ ∈ Γ_sub, ∀ γ ∈ Γ_sub, P0 ≤ markIdeal (extend (s γ)) → γ = γ₀ := by
      have hP0f := Finset.mem_filter.mp hP0
      have hP0min := Ideal.mem_minimalPrimesFinset.mp hP0f.1
      obtain ⟨γ₀, hγ₀, hP0_le⟩ := hP0f.2
      refine ⟨γ₀, hγ₀, fun γ hγ hP0_le' => ?_⟩
      have hWdim4 : K1_13_6_3.dimension W.1 = 2 := hWdim_in W.1 (Finset.mem_filter.mp W.2).1
      have hC4dim4 : K1_13_6_3.dimension C4.1 = 1 := by
        let _ : W.1.IsPrime := hWmin.isPrime
        have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one (hQWnot W) hC4min
        change K1_13_6_3.dimension C4.1 + 1 = K1_13_6_3.dimension W.1 at hd; omega
      have hP0dim4 : K1_13_6_3.dimension P0 = 0 := by
        let _ : C4.1.IsPrime := hC4min.isPrime
        have hd := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hhC_not hP0min
        change K1_13_6_3.dimension P0 + 1 = K1_13_6_3.dimension C4.1 at hd; omega
      have hP0_eq (γ' : K1.K) (hle : P0 ≤ markIdeal (extend (s γ'))) :
          P0 = markIdeal (extend (s γ')) := by
        by_contra hne
        have hlt := P0_9_6_3.dim_lt_of_prime_lt hP0min.isPrime (RingHom.ker_isPrime _) (lt_of_le_of_ne hle hne)
        omega
      have heqM : markIdeal (extend (s γ)) = markIdeal (extend (s γ₀)) :=
        (hP0_eq γ hP0_le').symm.trans (hP0_eq γ₀ hP0_le)
      have h0 : MvPolynomial.X (0 : Fin 4) - MvPolynomial.C (K1_13_6_2.actualPoint (extend (s γ₀)) 0) ∈
          markIdeal (extend (s γ)) := by
        rw [heqM]; change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ₀))) _ = 0; simp
      have hval : K1_13_6_2.actualPoint (extend (s γ)) 0 = K1_13_6_2.actualPoint (extend (s γ₀)) 0 := by
        change MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ))) _ = 0 at h0
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h0; exact h0
      have hsg : extend (s γ) = extend (s γ₀) := by
        have h1 : K1_13_6.genericCoeffs (extend (s γ)) = K1_13_6.genericCoeffs (extend (s γ₀)) := by
          simpa [K1_13_6_2.actualPoint, K1_13.jet] using hval
        exact ((algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)) h1
      have hs_eq : s γ = s γ₀ := Polynomial.map_injective K1_13.embed K1_13.embed.injective hsg
      by_contra hne
      have hWin : W.1 ∈ Surfaces_in := (Finset.mem_filter.mp W.2).1
      exact hne (hm.distinct (hΓW_sub W.1 hWin (Finset.mem_filter.mp (hsub hγ)).1)
        (hΓW_sub W.1 hWin (Finset.mem_filter.mp (hsub hγ₀)).1) hs_eq)
    have hcov_sub : Γ_sub.card ≤ Pts4.card := by
      have hmap : ∀ γ ∈ Γ_sub, ∃ P0 ∈ Pts4, P0 ≤ markIdeal (extend (s γ)) := fun γ hγ => by
        have hγ4 := Finset.mem_filter.mp (hsub hγ)
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        obtain ⟨P0, hP0min, hP0le⟩ := Ideal.exists_minimalPrimes_le
          (sup_le hγ4.2 ((Ideal.span_singleton_le_iff_mem _).mpr (hhC_on γ hγ)))
        exact ⟨P0, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hP0min, γ, hγ, hP0le⟩, hP0le⟩
      choose pOf hpOf_mem hpOf_le using hmap
      have hinj : Set.InjOn (fun γ : {x // x ∈ Γ_sub} => pOf γ.1 γ.2) (Γ_sub.attach : Set _) := fun a _ b _ heq => by
        obtain ⟨γ₀, _, huniq⟩ := hP0_uniq _ (hpOf_mem a.1 a.2)
        have heq' : pOf a.1 a.2 = pOf b.1 b.2 := heq
        have hble : pOf a.1 a.2 ≤ markIdeal (extend (s b.1)) := heq' ▸ hpOf_le b.1 b.2
        exact Subtype.ext ((huniq a.1 a.2 (hpOf_le a.1 a.2)).trans (huniq b.1 b.2 hble).symm)
      calc Γ_sub.card = Γ_sub.attach.card := (Finset.card_attach).symm
        _ = (Γ_sub.attach.image fun γ => pOf γ.1 γ.2).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Pts4.card := Finset.card_le_card fun P0 hP0 => by
            obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hP0; exact hpOf_mem γ.1 γ.2
    have hstep := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4_cut]) (h0_of _) (hcoords_of c4_cut)
      (cylinder C4.1) {2} 4 hcC4.isPrime (by decide) hC4dim
      (oldEmbedding hC) (fun k _ hk => pow_support_cap6_5d hhC_all k hk) hhC_notC
      Pts4 cylinder (fun _ => 1) (fun _ _ _ _ h => cylinder_injective_5d h)
      (fun P0 hP0 => by
        have hP0min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP0).1
        have hmap_eq : (C4.1 ⊔ Ideal.span {hC}).map oldEmbedding = sectionIdeal (cylinder C4.1) (oldEmbedding hC) := by
          rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
        have hcP0 : (sectionIdeal (cylinder C4.1) (oldEmbedding hC)).IsMinimalPrime (cylinder P0) := by
          rw [← hmap_eq]; exact K1_13_6_2_4_4.cylinder_minimal hP0min
        exact ⟨hcP0, K1_13_6_2_4.one_le_length hcP0⟩)
    have hcomm24 : (insert (4 : Fin 5) {2} : Finset (Fin 5)) = {2, 4} := by decide
    rw [hcomm24] at hstep
    simp only [Nat.cast_one, one_mul] at hstep
    have h1_le (P0 : Ideal GeoJets) (hP0 : P0 ∈ Pts4) :
        (1 : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4_cut]) (cylinder P0) {2} := by
      obtain ⟨γ₀, hγ₀, hP0_le⟩ := (Finset.mem_filter.mp hP0).2
      have hP0min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hP0).1
      have hmap_eq : (C4.1 ⊔ Ideal.span {hC}).map oldEmbedding = sectionIdeal (cylinder C4.1) (oldEmbedding hC) := by
        rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]; rfl
      have hcP0 : (sectionIdeal (cylinder C4.1) (oldEmbedding hC)).IsMinimalPrime (cylinder P0) := by
        rw [← hmap_eq]; exact K1_13_6_2_4_4.cylinder_minimal hP0min
      have hP0dim5 : OfDim (cylinder P0) 1 := K1_13_6_2_4_5.dim_after_proper_cut hcC4.isPrime hC4dim hhC_notC hcP0
      let z₀ := jetPoint5Alg (extend (s γ₀))
      let L4 : GeoJets5Alg := MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (z₀ 4)
      have hL4_not : L4 ∉ cylinder P0 := by
        intro hm
        have h0 : MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i) L4 = 0 := by
          have hcle : cylinder P0 ≤ RingHom.ker (MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i)) := by
            rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
            change MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i) (oldEmbedding g) = 0
            have hev : MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i) (oldEmbedding g) =
                evalAlg5 (extend (s γ₀)) (oldEmbedding g) := by
              change MvPolynomial.eval _ (MvPolynomial.rename Fin.castSucc g) =
                MvPolynomial.eval z₀ (MvPolynomial.rename Fin.castSucc g)
              rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
              refine congrArg (fun f => MvPolynomial.eval f g) ?_
              funext i; change (if i.castSucc = (4 : Fin 5) then z₀ 4 + 1 else z₀ i.castSucc) = z₀ i.castSucc
              rw [if_neg (show i.castSucc ≠ (4 : Fin 5) from Fin.castSucc_ne_last i)]
            rw [hev, evalAlg5_oldEmbedding_5d]; exact hP0_le hg
          exact hcle hm
        simp [L4] at h0
      have hL4_all : ∀ m ∈ L4.support, Allowed3 c2 m := fun m hm => by
        dsimp only [L4] at hm; rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1'; subst h1'; simp [Allowed3]; omega
        · rw [MvPolynomial.support_neg] at h2'
          have h2'' := MvPolynomial.support_C_subset h2'; rw [Finset.mem_singleton] at h2''; subst h2''; simp [Allowed3]
      have hcyl_pt : cylinder P0 ≤ pointIdeal z₀ := by
        rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
        change evalAlg5 (extend (s γ₀)) (oldEmbedding g) = 0; rw [evalAlg5_oldEmbedding_5d]; exact hP0_le hg
      have hb := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4_cut]) (h0_of _) (hcoords_of c4_cut)
        (cylinder P0) ∅ 2 hcP0.isPrime (by simp) (by simpa using hP0dim5) L4
        (fun k _ hk => pow_support_cap6_5d hL4_all k hk) hL4_not {z₀} pointIdeal (fun _ => 1)
        K1_13_6_2_4.pointIdeal_injective.injOn
        (fun z hz => by
          rw [Finset.mem_singleton.mp hz]
          exact K1_13_6_2_4.point_component hcP0.isPrime hP0dim5 hcyl_pt hL4_not (by simp [L4]))
      simpa [point_degree6_5d_b] using hb
    calc (Γ_sub.card : ℚ) ≤ (Pts4.card : ℚ) := by exact_mod_cast hcov_sub
      _ = ∑ _ ∈ Pts4, (1 : ℚ) := by simp
      _ ≤ ∑ P0 ∈ Pts4, mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4_cut]) (cylinder P0) {2} := Finset.sum_le_sum h1_le
      _ ≤ _ := hstep
  -- For each `(W, C4)`, split `hit4 W.1 C4.1` into `Γ_reg`, `Γ_sep`, `Γ_zero` with per-curve mixedDegree6 bounds!
  have hC4_bounds (W : {x // x ∈ Surfaces}) (C4 : {x // x ∈ Curves4 W}) :
      ∃ Γ_reg Γ_sep Γ_zero : Finset K1.K,
        hit4 W.1 C4.1 ⊆ Γ_reg ∪ Γ_sep ∪ Γ_zero ∧
        (if useBvp then
          ((w_min * incidenceGap6977 : ℕ) : ℚ) * (Γ_reg.card : ℚ) ≤
            ((wW W * wC W C4 : ℕ) : ℚ) *
              ((errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} +
               (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4})
        else
          (w_min : ℚ) * (Γ_reg.card : ℚ) ≤
            ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4}) ∧
        (hasSep = false → Γ_sep = ∅) ∧
        (hasSep = true → (w_min : ℚ) * (Γ_sep.card : ℚ) ≤
          ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c_sep]) (cylinder C4.1) {2, 4}) ∧
        (hasZero = false → Γ_zero = ∅) ∧
        (hasZero = true → (w_zero : ℚ) * (Γ_zero.card : ℚ) ≤
          ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c_z]) (cylinder C4.1) {2, 4}) := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp (hSurf_sub (Finset.mem_filter.mp W.2).1)
    have hC4min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp C4.2).1
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f₀ f₁ hf₀ hproper
    obtain ⟨hWdim, hcW, _⟩ := hAlg W.1 hWmin
    have hQWnotC : oldEmbedding (QW W) ∉ cylinder W.1 := fun hm =>
      hQWnot W (Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc W.1 ▸ hm)
    have hcC4 := (hcyl_cut W C4.1 hC4min).1
    have hC4dim : OfDim (cylinder C4.1) 2 := K1_13_6_2_4_5.dim_after_proper_cut hcW.isPrime hWdim hQWnotC hcC4
    have hnn (c4 : BJHCap) : 0 ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder C4.1) {2, 4} :=
      mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [show ({2, 4} : Finset (Fin 5)).card = 2 by decide]; exact hC4dim.le)
    rcases hC4_case W C4 with ⟨hw_prod, hmain⟩ | ⟨hhz, hw_prod_z, hC, hhC_not, hhC_all, hhC_on⟩
    · have hwQ : (w_min : ℚ) ≤ ((wW W * wC W C4 : ℕ) : ℚ) := by exact_mod_cast hw_prod
      rcases hmain with ⟨hub, γ₀, hγ₀, huniq⟩ | ⟨hub, gC, hgC_mem, hsepC_not, hGC_all, hbvp_all, hsepC_all, hgC_on, hnoSep⟩ |
        ⟨hC, hhC_not, hhC_all, hhC_on⟩ | ⟨gC, hgC_mem, hsepC_not, hGC_all, hsepC_all, hgC_on, hnoSep, hE_ex⟩
      · -- Branch 1: `useBvp = true` and `≤ 1` mark on `C4`!
        refine ⟨hit4 W.1 C4.1, ∅, ∅, by simp, ?_, fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_sep), fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_z)⟩
        rw [hub, if_pos rfl]
        have hcard1 : (hit4 W.1 C4.1).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          rw [huniq a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2,
              huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2]
        by_cases hemp : (hit4 W.1 C4.1).card = 0
        · rw [hemp, Nat.cast_zero, mul_zero]
          have := hnn c4b; have := hnn c4pt; positivity
        · have h1 : (hit4 W.1 C4.1).card = 1 := by omega
          obtain ⟨γ₁, hγ₁⟩ := Finset.card_pos.mp (by omega : 0 < (hit4 W.1 C4.1).card)
          let z₀ := jetPoint5Alg (extend (s γ₁))
          let L4 : GeoJets5Alg := MvPolynomial.X (4 : Fin 5) - MvPolynomial.C (z₀ 4)
          have hL4_not : L4 ∉ cylinder C4.1 := by
            intro hm
            have h0 : MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i) L4 = 0 := by
              have hcyl_le : cylinder C4.1 ≤ RingHom.ker (MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i)) := by
                rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
                change MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i) (oldEmbedding g) = 0
                have heq : MvPolynomial.eval (fun i : Fin 5 => if i = 4 then z₀ 4 + 1 else z₀ i) (oldEmbedding g) =
                    evalAlg5 (extend (s γ₁)) (oldEmbedding g) := by
                  change MvPolynomial.eval _ (MvPolynomial.rename Fin.castSucc g) =
                    MvPolynomial.eval z₀ (MvPolynomial.rename Fin.castSucc g)
                  rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
                  refine congrArg (fun f => MvPolynomial.eval f g) ?_
                  funext i; change (if i.castSucc = (4 : Fin 5) then z₀ 4 + 1 else z₀ i.castSucc) = z₀ i.castSucc
                  rw [if_neg (show i.castSucc ≠ (4 : Fin 5) from Fin.castSucc_ne_last i)]
                rw [heq, evalAlg5_oldEmbedding_5d]; exact (Finset.mem_filter.mp hγ₁).2 hg
              exact hcyl_le hm
            simp [L4] at h0
          have hL4_all : ∀ m ∈ L4.support, Allowed3 c2 m := fun m hm => by
            dsimp only [L4] at hm; rw [sub_eq_add_neg] at hm
            rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
            · rw [MvPolynomial.support_X, Finset.mem_singleton] at h1'; subst h1'; simp [Allowed3]; omega
            · rw [MvPolynomial.support_neg] at h2'
              have h2'' := MvPolynomial.support_C_subset h2'; rw [Finset.mem_singleton] at h2''; subst h2''; simp [Allowed3]
          have hcyl_pt : cylinder C4.1 ≤ pointIdeal z₀ := by
            rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
            change evalAlg5 (extend (s γ₁)) (oldEmbedding g) = 0
            rw [evalAlg5_oldEmbedding_5d]; exact (Finset.mem_filter.mp hγ₁).2 hg
          have _ : (pointIdeal z₀).IsPrime := RingHom.ker_isPrime _
          obtain ⟨P1, hP1min, hP1le⟩ := Ideal.exists_minimalPrimes_le
            (sup_le hcyl_pt ((Ideal.span_singleton_le_iff_mem _).mpr (by
              change MvPolynomial.eval z₀ L4 = 0; simp [L4])))
          have hP1dim : OfDim P1 1 := K1_13_6_2_4_5.dim_after_proper_cut hcC4.isPrime hC4dim hL4_not hP1min
          have hpt1 := point_bound6_one_5d (caps := ![c0, c1, c2, c3, c4pt]) (hcoords_of c4pt)
            (fun v => by fin_cases v <;> simp [Allowed3, c4pt]) hP1min.isPrime hP1dim z₀ hP1le
          have hstep := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (h0_of _) (hcoords_of c4pt)
            (cylinder C4.1) {4} 2 hcC4.isPrime (by decide) hC4dim L4
            (fun k _ hk => pow_support_cap6_5d hL4_all k hk) hL4_not {P1} id (fun _ => 1) (Set.injOn_id _)
            (fun P hP => by rw [Finset.mem_singleton.mp hP]; exact ⟨hP1min, K1_13_6_2_4.one_le_length hP1min⟩)
          simp only [Finset.sum_singleton, Nat.cast_one, one_mul, id_eq] at hstep
          have hgap_le : (incidenceGap6977 : ℚ) * ((hit4 W.1 C4.1).card : ℚ) ≤
              (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} +
              (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4} := by
            rw [h1, Nat.cast_one, mul_one]; have := hnn c4b
            nlinarith [show (0 : ℚ) ≤ (errors6977 : ℚ) from Nat.cast_nonneg _,
                       show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _]
          rw [Nat.cast_mul, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hwQ (by have := hnn c4b; have := hnn c4pt; positivity))
      · -- Branch 2: `useBvp = true` and `bvpPoly` on `gC` + `separant gC`!
        let Γ_reg := (hit4 W.1 C4.1).filter fun γ => atJet (separant gC) (extend (s γ)) ≠ 0
        let Γ_sep := (hit4 W.1 C4.1).filter fun γ => atJet (separant gC) (extend (s γ)) = 0
        refine ⟨Γ_reg, Γ_sep, ∅, fun γ hγ => by
          by_cases hs : atJet (separant gC) (extend (s γ)) = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)),
          ?_, fun hsf => Finset.filter_eq_empty_iff.mpr fun γ hγ =>
            hnoSep hsf γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2,
          fun _ => ?_, fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_z)⟩
        · rw [hub, if_pos rfl]
          let GC : GeoJets5Alg := toAlg5 (toGenericField5 (flowRow4To5 gC))
          have hGC_not : GC ∉ cylinder C4.1 := flowRow4To5_not_mem_cylinder_5d hsepC_not
          let Curves5 : Finset (Ideal GeoJets5Alg) :=
            (sectionIdeal (cylinder C4.1) GC).minimalPrimesFinset.filter fun C5 =>
              oldEmbedding (toGeneric (separant gC)) ∉ C5 ∧
              ∃ γ ∈ Γ_reg, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
          have hcov_reg : Γ_reg ⊆ Curves5.biUnion fun C5 => Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
            intro γ hγ
            have hγf := Finset.mem_filter.mp hγ
            have hγ4 := Finset.mem_filter.mp hγf.1
            have hcyl_le : cylinder C4.1 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
              rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
              change evalAlg5 (extend (s γ)) (oldEmbedding g) = 0; rw [evalAlg5_oldEmbedding_5d]; exact hγ4.2 hg
            have hpt_G : evalAlg5 (extend (s γ)) GC = 0 := by
              change evalAlg5 (extend (s γ)) (toAlg5 (toGenericField5 (flowRow4To5 gC))) = 0
              rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5, Koala6978.Jet4.evalGeneric5_toGenericField5,
                atJet_flowRow4To5, hgC_on γ hγ4.1 hγ4.2, Polynomial.derivative_zero, map_zero, map_zero]
            have _ : (pointIdeal (jetPoint5Alg (extend (s γ)))).IsPrime := RingHom.ker_isPrime _
            obtain ⟨C5, hC5min, hC5le⟩ := Ideal.exists_minimalPrimes_le
              (sup_le hcyl_le ((Ideal.span_singleton_le_iff_mem _).mpr hpt_G))
            have hsep5 : oldEmbedding (toGeneric (separant gC)) ∉ C5 := fun hm => by
              have h0 : evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric (separant gC))) = 0 := hC5le hm
              rw [evalAlg5_oldEmbedding_5d] at h0; exact hγf.2 (K1_13_6_1.mem_markIdeal.mp h0)
            exact Finset.mem_biUnion.mpr ⟨C5, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hC5min, hsep5, γ, hγ, hC5le⟩,
              Finset.mem_filter.mpr ⟨hγ, hC5le⟩⟩
          have hC5_card (C5 : Ideal GeoJets5Alg) (hC5 : C5 ∈ Curves5) :
              (incidenceGap6977 : ℚ) * ((Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))).card : ℚ) ≤
                (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) C5 {4} +
                (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) C5 {4} := by
            have hC5f := Finset.mem_filter.mp hC5
            have hC5min := Ideal.mem_minimalPrimesFinset.mp hC5f.1
            have hC5dim : OfDim C5 1 := K1_13_6_2_4_5.dim_after_proper_cut hcC4.isPrime hC4dim hGC_not hC5min
            let Δ := Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
            obtain ⟨γ₀, _, hγ₀_le⟩ := hC5f.2.2
            have hpt1 := point_bound6_one_5d (caps := ![c0, c1, c2, c3, c4pt]) (hcoords_of c4pt)
              (fun v => by fin_cases v <;> simp [Allowed3, c4pt]) hC5min.isPrime hC5dim
              (jetPoint5Alg (extend (s γ₀))) hγ₀_le
            let md_b := mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) C5 {4}
            have hmd_b_nn : 0 ≤ md_b := mixedDegree6_nonneg _ (h0_of _) C5 {4} (by rw [Finset.card_singleton]; exact hC5dim.le)
            let d_nat : ℕ := Int.toNat ⌊md_b⌋
            have hd_le_md : (d_nat : ℚ) ≤ md_b := by
              have hfl_nn : 0 ≤ ⌊md_b⌋ := Int.floor_nonneg.mpr hmd_b_nn
              have h1 : ((Int.toNat ⌊md_b⌋ : ℤ) : ℚ) = (⌊md_b⌋ : ℚ) := by rw [Int.toNat_of_nonneg hfl_nn]
              change ((Int.toNat ⌊md_b⌋ : ℕ) : ℚ) ≤ md_b
              rw [show ((Int.toNat ⌊md_b⌋ : ℕ) : ℚ) = ((Int.toNat ⌊md_b⌋ : ℤ) : ℚ) by norm_cast, h1]
              exact Int.floor_le md_b
            let persistent : Finset I := Finset.univ.filter fun i => bvpPoly 133442 gC 133437 (K1.node i) (w i) ∈ C5
            have hnc : K1_13_5.NodeCapacity w Δ s d_nat := by
              refine ⟨persistent, fun i hi γ hγ => ?_, fun i hi => ?_⟩
              · have hmem : bvpPoly 133442 gC 133437 (K1.node i) (w i) ∈ C5 := (Finset.mem_filter.mp hi).2
                have hγf := Finset.mem_filter.mp hγ
                have hγr := Finset.mem_filter.mp hγf.1
                have hγ4 := Finset.mem_filter.mp hγr.1
                have h0 : evalAlg5 (extend (s γ)) (bvpPoly 133442 gC 133437 (K1.node i) (w i)) = 0 := hγf.2 hmem
                exact (evalAlg5_bvpPoly_iff ((hm.degree γ (hΓW_sub W.1 (Finset.mem_filter.mp W.2).1 hγ4.1)).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977]))
                  (hgC_on γ hγ4.1 hγ4.2) hγr.2 (K1.node i) (w i)).mp h0
              · have hnot : bvpPoly 133442 gC 133437 (K1.node i) (w i) ∉ C5 := fun hm' =>
                  hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm'⟩)
                let U := (Δ.filter fun γ => (s γ).eval (K1.node i) = w i).image fun γ => jetPoint5Alg (extend (s γ))
                have hUcard : U.card = (Δ.filter fun γ => (s γ).eval (K1.node i) = w i).card :=
                  Finset.card_image_of_injOn ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono
                    (fun γ hγ => hΓW_sub W.1 (Finset.mem_filter.mp W.2).1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1).1))
                have hpb := point_bound6_cut_5d (caps := ![c0, c1, c2, c3, c4b]) (hcoords_of c4b) hC5min.isPrime hC5dim U
                  (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
                  (bvpPoly 133442 gC 133437 (K1.node i) (w i)) (hbvp_all _ _) hnot
                  (fun z hz => by
                    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
                    have hγf := Finset.mem_filter.mp hγ
                    have hγr := Finset.mem_filter.mp (Finset.mem_filter.mp hγf.1).1
                    have hγ4 := Finset.mem_filter.mp hγr.1
                    exact (evalAlg5_bvpPoly_iff ((hm.degree γ (hΓW_sub W.1 (Finset.mem_filter.mp W.2).1 hγ4.1)).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977]))
                      (hgC_on γ hγ4.1 hγ4.2) hγr.2 (K1.node i) (w i)).mpr hγf.2)
                rw [hUcard] at hpb
                have hle_int : ((Δ.filter fun γ => (s γ).eval (K1.node i) = w i).card : ℤ) ≤ ⌊md_b⌋ :=
                  Int.le_floor.mpr (by rw [Int.cast_natCast]; exact hpb)
                have hfl_nn : 0 ≤ ⌊md_b⌋ := Int.floor_nonneg.mpr hmd_b_nn
                omega
            have hΔ_sub : Δ ⊆ Γ := fun γ hγ => hΓW_sub W.1 (Finset.mem_filter.mp W.2).1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1
            have hcntQ : (incidenceGap6977 : ℚ) * (Δ.card : ℚ) ≤ (errors6977 : ℚ) * (d_nat : ℚ) + (incidenceGap6977 : ℚ) := by
              exact_mod_cast nodeCapacity_count_77 (hm.mono hΔ_sub) hnc
            nlinarith [show (0 : ℚ) ≤ (errors6977 : ℚ) from Nat.cast_nonneg _,
                       show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _]
          have hstep_b := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4b]) (h0_of _) (hcoords_of c4b)
            (cylinder C4.1) {4} 2 hcC4.isPrime (by decide) hC4dim GC
            (fun k _ hk => pow_support_cap6_5d hGC_all k hk) hGC_not Curves5 id (fun _ => 1)
            (Set.injOn_id _) (fun C5 hC5 => by have hC5min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC5).1; exact ⟨hC5min, K1_13_6_2_4.one_le_length hC5min⟩)
          have hstep_pt := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (h0_of _) (hcoords_of c4pt)
            (cylinder C4.1) {4} 2 hcC4.isPrime (by decide) hC4dim GC
            (fun k _ hk => pow_support_cap6_5d hGC_all k hk) hGC_not Curves5 id (fun _ => 1)
            (Set.injOn_id _) (fun C5 hC5 => by have hC5min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC5).1; exact ⟨hC5min, K1_13_6_2_4.one_le_length hC5min⟩)
          simp only [Nat.cast_one, one_mul, id_eq] at hstep_b hstep_pt
          have hcard_regQ : (incidenceGap6977 : ℚ) * (Γ_reg.card : ℚ) ≤
              ∑ C5 ∈ Curves5, (incidenceGap6977 : ℚ) * ((Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))).card : ℚ) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_card hcov_reg).trans Finset.card_biUnion_le) (Nat.cast_nonneg _)
          have hgap_le : (incidenceGap6977 : ℚ) * (Γ_reg.card : ℚ) ≤
              (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} +
              (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4} := by
            calc _ ≤ ∑ C5 ∈ Curves5, ((errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) C5 {4} +
                      (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) C5 {4}) :=
                    hcard_regQ.trans (Finset.sum_le_sum hC5_card)
              _ = (errors6977 : ℚ) * (∑ C5 ∈ Curves5, mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) C5 {4}) +
                  (incidenceGap6977 : ℚ) * (∑ C5 ∈ Curves5, mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) C5 {4}) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hstep_b (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left hstep_pt (Nat.cast_nonneg _))
          rw [Nat.cast_mul, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hwQ (by have := hnn c4b; have := hnn c4pt; positivity))
        · have hsep_le := hcut_4D_le W C4 c_sep Γ_sep (Finset.filter_subset _ _) (toGeneric (separant gC)) hsepC_not hsepC_all
            (fun γ hγ => K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2)
          exact (mul_le_mul_of_nonneg_left hsep_le (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hwQ (hnn c_sep))
      · -- Branch 3: 4D cut `hC ∉ C4` in `c4b` (works for BOTH `useBvp = true` and `useBvp = false`!)
        have hle := hcut_4D_le W C4 c4b (hit4 W.1 C4.1) (Subset.refl _) hC hhC_not hhC_all
          (fun γ hγ => hhC_on γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)
        refine ⟨hit4 W.1 C4.1, ∅, ∅, by simp, ?_, fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_sep), fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_z)⟩
        cases useBvp
        · exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hwQ (hnn c4b))
        · have hgap_le : (incidenceGap6977 : ℚ) * ((hit4 W.1 C4.1).card : ℚ) ≤
              (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} +
              (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4} := by
            have h1 := mul_le_mul_of_nonneg_left hle (show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _)
            have h2 : (incidenceGap6977 : ℚ) ≤ (errors6977 : ℚ) := by norm_num [incidenceGap6977, errors6977]
            have := hnn c4b; have := hnn c4pt; nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _]
          rw [if_pos rfl, Nat.cast_mul, mul_assoc]
          exact (mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hwQ (by have := hnn c4b; have := hnn c4pt; positivity))
      · -- Branch 4: `enextPoly gC` on `C4` (works for BOTH `useBvp = true` and `useBvp = false`!) + `separant gC`!
        let Γ_reg := (hit4 W.1 C4.1).filter fun γ => atJet (separant gC) (extend (s γ)) ≠ 0
        let Γ_sep := (hit4 W.1 C4.1).filter fun γ => atJet (separant gC) (extend (s γ)) = 0
        let GC : GeoJets5Alg := toAlg5 (toGenericField5 (flowRow4To5 gC))
        have hGC_not : GC ∉ cylinder C4.1 := flowRow4To5_not_mem_cylinder_5d hsepC_not
        let Curves5 : Finset (Ideal GeoJets5Alg) :=
          (sectionIdeal (cylinder C4.1) GC).minimalPrimesFinset.filter fun C5 =>
            oldEmbedding (toGeneric (separant gC)) ∉ C5 ∧
            ∃ γ ∈ Γ_reg, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
        have hcov_reg : Γ_reg ⊆ Curves5.biUnion fun C5 => Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
          intro γ hγ
          have hγf := Finset.mem_filter.mp hγ
          have hγ4 := Finset.mem_filter.mp hγf.1
          have hcyl_le : cylinder C4.1 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
            rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
            change evalAlg5 (extend (s γ)) (oldEmbedding g) = 0; rw [evalAlg5_oldEmbedding_5d]; exact hγ4.2 hg
          have hpt_G : evalAlg5 (extend (s γ)) GC = 0 := by
            change evalAlg5 (extend (s γ)) (toAlg5 (toGenericField5 (flowRow4To5 gC))) = 0
            rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5, Koala6978.Jet4.evalGeneric5_toGenericField5,
              atJet_flowRow4To5, hgC_on γ hγ4.1 hγ4.2, Polynomial.derivative_zero, map_zero, map_zero]
          have _ : (pointIdeal (jetPoint5Alg (extend (s γ)))).IsPrime := RingHom.ker_isPrime _
          obtain ⟨C5, hC5min, hC5le⟩ := Ideal.exists_minimalPrimes_le
            (sup_le hcyl_le ((Ideal.span_singleton_le_iff_mem _).mpr hpt_G))
          have hsep5 : oldEmbedding (toGeneric (separant gC)) ∉ C5 := fun hm => by
            have h0 : evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric (separant gC))) = 0 := hC5le hm
            rw [evalAlg5_oldEmbedding_5d] at h0; exact hγf.2 (K1_13_6_1.mem_markIdeal.mp h0)
          exact Finset.mem_biUnion.mpr ⟨C5, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hC5min, hsep5, γ, hγ, hC5le⟩,
            Finset.mem_filter.mpr ⟨hγ, hC5le⟩⟩
        have hstep_e := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4b]) (h0_of _) (hcoords_of c4b)
          (cylinder C4.1) {4} 2 hcC4.isPrime (by decide) hC4dim GC
          (fun k _ hk => pow_support_cap6_5d hGC_all k hk) hGC_not Curves5 id (fun _ => 1)
          (Set.injOn_id _) (fun C5 hC5 => by have hC5min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC5).1; exact ⟨hC5min, K1_13_6_2_4.one_le_length hC5min⟩)
        simp only [Nat.cast_one, one_mul, id_eq] at hstep_e
        have hreg_le : (Γ_reg.card : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} := by
          have hsum_c : (Γ_reg.card : ℚ) ≤ ∑ C5 ∈ Curves5, ((Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))).card : ℚ) := by
            rw [← Nat.cast_sum]; exact_mod_cast (Finset.card_le_card hcov_reg).trans Finset.card_biUnion_le
          refine hsum_c.trans ((Finset.sum_le_sum fun C5 hC5 => ?_).trans hstep_e)
          have hC5f := Finset.mem_filter.mp hC5
          have hC5min := Ideal.mem_minimalPrimesFinset.mp hC5f.1
          have hC5dim : OfDim C5 1 := K1_13_6_2_4_5.dim_after_proper_cut hcC4.isPrime hC4dim hGC_not hC5min
          let Δ := Γ_reg.filter fun γ => C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
          let pts := Δ.image fun γ => jetPoint5Alg (extend (s γ))
          have hcard : pts.card = Δ.card := Finset.card_image_of_injOn
            ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono
              (fun γ hγ => hΓW_sub W.1 (Finset.mem_filter.mp W.2).1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1))
          rw [← hcard]
          obtain ⟨γ₀, hγ₀, hγ₀_le⟩ := hC5f.2.2
          obtain ⟨E, hE_all, hE_not, hE_on⟩ := hE_ex C5 hC5f.1 hC5f.2.1 ⟨γ₀, (Finset.mem_filter.mp (Finset.mem_filter.mp hγ₀).1).1, hγ₀_le⟩
          exact point_bound6_cut_5d (caps := ![c0, c1, c2, c3, c4b]) (hcoords_of c4b) hC5min.isPrime hC5dim pts
            (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hγ).2)
            E hE_all hE_not
            (fun z hz => by
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγf := Finset.mem_filter.mp hγ
              have hγr := Finset.mem_filter.mp hγf.1
              have hγ4 := Finset.mem_filter.mp hγr.1
              exact hE_on γ hγ4.1 hγf.2)
        refine ⟨Γ_reg, Γ_sep, ∅, fun γ hγ => by
          by_cases hs : atJet (separant gC) (extend (s γ)) = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)),
          ?_, fun hsf => Finset.filter_eq_empty_iff.mpr fun γ hγ =>
            hnoSep hsf γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2,
          fun _ => ?_, fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_z)⟩
        · cases useBvp
          · exact (mul_le_mul_of_nonneg_left hreg_le (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hwQ (hnn c4b))
          · have hgap_le : (incidenceGap6977 : ℚ) * (Γ_reg.card : ℚ) ≤
                (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} +
                (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4} := by
              have h1 := mul_le_mul_of_nonneg_left hreg_le (show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _)
              have h2 : (incidenceGap6977 : ℚ) ≤ (errors6977 : ℚ) := by norm_num [incidenceGap6977, errors6977]
              have := hnn c4b; have := hnn c4pt; nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _]
            rw [if_pos rfl, Nat.cast_mul, mul_assoc]
            exact (mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg _)).trans
              (mul_le_mul_of_nonneg_right hwQ (by have := hnn c4b; have := hnn c4pt; positivity))
        · have hsep_le := hcut_4D_le W C4 c_sep Γ_sep (Finset.filter_subset _ _) (toGeneric (separant gC)) hsepC_not hsepC_all
            (fun γ hγ => K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2)
          exact (mul_le_mul_of_nonneg_left hsep_le (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hwQ (hnn c_sep))
    · -- Branch 5: `hasZero = true`, 4D cut `hC ∉ C4` in `c_z` with weight `w_zero`!
      have hle := hcut_4D_le W C4 c_z (hit4 W.1 C4.1) (Subset.refl _) hC hhC_not hhC_all
        (fun γ hγ => hhC_on γ (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)
      have hwQz : (w_zero : ℚ) ≤ ((wW W * wC W C4 : ℕ) : ℚ) := by exact_mod_cast hw_prod_z
      refine ⟨∅, ∅, hit4 W.1 C4.1, by simp, ?_, fun _ => rfl, fun _ => by simp; exact mul_nonneg (by positivity) (hnn c_sep),
        fun hf => by rw [hhz] at hf; exact absurd hf (by decide),
        fun _ => (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hwQz (hnn c_z))⟩
      cases useBvp
      · simp; exact mul_nonneg (by positivity) (hnn c4b)
      · simp; have := hnn c4b; have := hnn c4pt; positivity
  -- Assemble across all `(W, C4)`!
  choose Γ_regOf Γ_sepOf Γ_zeroOf hC4_cov hC4_reg hC4_s0 hC4_sep hC4_z0 hC4_z1 using hC4_bounds
  let AllPairs := Surfaces.attach.sigma fun W => (Curves4 W).attach
  have hcov_Γ : Γ ⊆ (AllPairs.biUnion fun p => Γ_regOf p.1 p.2) ∪
      (AllPairs.biUnion fun p => Γ_sepOf p.1 p.2) ∪ (AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2) := by
    intro γ hγ
    have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨W, hWin, hγW, hWM⟩ := hSurf_cov γ hγ
    have hWmem : W ∈ Surfaces := Finset.mem_filter.mpr ⟨hWin, γ, hγW, hWM⟩
    have hQW_M : QW ⟨W, hWmem⟩ ∈ markIdeal (extend (s γ)) := by
      have h0 := hQWon ⟨W, hWmem⟩ γ hγW hWM; rwa [evalAlg5_oldEmbedding_5d] at h0
    obtain ⟨C4, hC4min, hC4M⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hWM ((Ideal.span_singleton_le_iff_mem _).mpr hQW_M))
    have hC4mem : C4 ∈ Curves4 ⟨W, hWmem⟩ := Finset.mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hC4min, γ, hγW, hC4M⟩
    have hhit : γ ∈ hit4 W C4 := Finset.mem_filter.mpr ⟨hγW, hC4M⟩
    have hpMem : (⟨⟨W, hWmem⟩, ⟨C4, hC4mem⟩⟩ : Σ W : {x // x ∈ Surfaces}, {x // x ∈ Curves4 W}) ∈ AllPairs :=
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩
    rcases Finset.mem_union.mp (hC4_cov ⟨W, hWmem⟩ ⟨C4, hC4mem⟩ hhit) with hrs | hz
    · rcases Finset.mem_union.mp hrs with hr | hs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hpMem, hr⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hpMem, hs⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hpMem, hz⟩)
  have hfiber_W (c4 : BJHCap) (W : {x // x ∈ Surfaces}) :
      ∑ C4 ∈ (Curves4 W).attach, (wC W C4 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder C4.1) {2, 4} ≤
        mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder W.1) {2, 3, 4} := by
    have hWmin := Ideal.mem_minimalPrimesFinset.mp (hSurf_sub (Finset.mem_filter.mp W.2).1)
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f₀ f₁ hf₀ hproper
    obtain ⟨hWdim, hcW, _⟩ := hAlg W.1 hWmin
    have hQWnotC : oldEmbedding (QW W) ∉ cylinder W.1 := fun hm => hQWnot W (Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc W.1 ▸ hm)
    have hstep := divisorBound6 (capFamily6 ![c0, c1, c2, c3, c4]) (h0_of _) (hcoords_of c4)
      (cylinder W.1) {2, 4} 3 hcW.isPrime (by decide) hWdim (oldEmbedding (QW W))
      (fun k _ hk => pow_support_cap6_5d (hQWall W) k hk) hQWnotC
      (Curves4 W).attach (fun C4 => cylinder C4.1) (wC W)
      (fun a _ b _ h => Subtype.ext (cylinder_injective_5d h))
      (fun C4 _ => by
        have hC4min := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp C4.2).1
        obtain ⟨hc, hl⟩ := hcyl_cut W C4.1 hC4min
        exact ⟨hc, (hwClen W C4).trans hl⟩)
    have hins : (insert (3 : Fin 5) {2, 4} : Finset (Fin 5)) = {2, 3, 4} := by decide
    rwa [hins] at hstep
  have hSum_cap (c4 : BJHCap) (hc4 : Chamber3 c4) :
      ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
        ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder C4.1) {2, 4} ≤
        (bjhMix ![c0, c1, c2, c3, c4] : ℚ) / 13824 := by
    calc _ = ∑ W ∈ Surfaces.attach, (wW W : ℚ) * ∑ C4 ∈ (Curves4 W).attach,
              (wC W C4 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder C4.1) {2, 4} := by
            simp only [Nat.cast_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun C4 _ => by ring
      _ ≤ ∑ W ∈ Surfaces.attach, (wW W : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder W.1) {2, 3, 4} :=
            Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hfiber_W c4 W) (Nat.cast_nonneg _)
      _ ≤ _ := hBKK_sum c4 hc4
  have hReg_tot :
      (AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card ≤
        (if useBvp then
          cdivNat (errors6977 * bjhMixFast c0 c1 c2 c3 c4b + incidenceGap6977 * bjhMixFast c0 c1 c2 c3 (4, 4, 1))
            (13824 * w_min * incidenceGap6977)
        else
          cdivNat (bjhMixFast c0 c1 c2 c3 c4b) (13824 * w_min)) := by
    have hsum_le : ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
        ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach, ((Γ_regOf W C4).card : ℚ) := by
      have h1 : (AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card ≤ ∑ p ∈ AllPairs, (Γ_regOf p.1 p.2).card :=
        Finset.card_biUnion_le
      rw [Finset.sum_sigma] at h1; exact_mod_cast h1
    cases hub : useBvp
    · rw [if_neg (by decide)]
      have htotQ : (w_min : ℚ) * ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3, c4b] : ℚ) / 13824 := by
        calc _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach, (w_min : ℚ) * ((Γ_regOf W C4).card : ℚ) := by
                simp_rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
          _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} :=
                Finset.sum_le_sum fun W _ => Finset.sum_le_sum fun C4 _ => by have h := hC4_reg W C4; simpa [hub] using h
          _ ≤ _ := hSum_cap c4b hch4b
      have hdiv : ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3, c4b] : ℚ) / ((13824 * w_min : ℕ) : ℚ) := by
        rw [show ((13824 * w_min : ℕ) : ℚ) = 13824 * (w_min : ℚ) by push_cast; ring, ← div_div]
        exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega))).mpr htotQ
      have hq_nat : ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
          (cdivNat (bjhMixFast c0 c1 c2 c3 c4b) (13824 * w_min) : ℚ) := by
        rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
      exact_mod_cast hq_nat
    · rw [if_pos rfl]
      have htotQ : ((w_min * incidenceGap6977 : ℕ) : ℚ) * ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
          ((errors6977 * bjhMix ![c0, c1, c2, c3, c4b] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3, c4pt] : ℕ) : ℚ) / 13824 := by
        calc _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                  ((w_min * incidenceGap6977 : ℕ) : ℚ) * ((Γ_regOf W C4).card : ℚ) := by
                simp_rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
          _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                ((wW W * wC W C4 : ℕ) : ℚ) *
                  ((errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4} +
                   (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4}) :=
                Finset.sum_le_sum fun W _ => Finset.sum_le_sum fun C4 _ => by have h := hC4_reg W C4; simpa [hub] using h
          _ = (errors6977 : ℚ) * (∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4b]) (cylinder C4.1) {2, 4}) +
              (incidenceGap6977 : ℚ) * (∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder C4.1) {2, 4}) := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;>
                  refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun C4 _ => by ring
          _ ≤ (errors6977 : ℚ) * ((bjhMix ![c0, c1, c2, c3, c4b] : ℚ) / 13824) +
              (incidenceGap6977 : ℚ) * ((bjhMix ![c0, c1, c2, c3, c4pt] : ℚ) / 13824) :=
                add_le_add (mul_le_mul_of_nonneg_left (hSum_cap c4b hch4b) (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left (hSum_cap c4pt hch_c4pt) (Nat.cast_nonneg _))
          _ = _ := by push_cast; ring
      have hd_pos : 0 < w_min * incidenceGap6977 := Nat.mul_pos (by omega) (by norm_num [incidenceGap6977])
      have hdiv : ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
          ((errors6977 * bjhMix ![c0, c1, c2, c3, c4b] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3, c4pt] : ℕ) : ℚ) /
            ((13824 * w_min * incidenceGap6977 : ℕ) : ℚ) := by
        rw [show ((13824 * w_min * incidenceGap6977 : ℕ) : ℚ) = 13824 * ((w_min * incidenceGap6977 : ℕ) : ℚ) by push_cast; ring, ← div_div]
        exact (le_div_iff₀' (Nat.cast_pos.mpr hd_pos)).mpr htotQ
      have hq_nat : ((AllPairs.biUnion fun p => Γ_regOf p.1 p.2).card : ℚ) ≤
          (cdivNat (errors6977 * bjhMixFast c0 c1 c2 c3 c4b + incidenceGap6977 * bjhMixFast c0 c1 c2 c3 c4pt)
            (13824 * w_min * incidenceGap6977) : ℚ) := by
        rw [bjhMixFast_eq, bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
      exact_mod_cast hq_nat
  have hSep_tot :
      (AllPairs.biUnion fun p => Γ_sepOf p.1 p.2).card ≤
        (if hasSep then cdivNat (bjhMixFast c0 c1 c2 c3 c_sep) (13824 * w_min) else 0) := by
    cases hhs : hasSep
    · rw [if_neg (by decide)]
      have hemp : (AllPairs.biUnion fun p => Γ_sepOf p.1 p.2) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
          obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hγ; rw [hC4_s0 p.1 p.2 hhs] at hp; exact Finset.notMem_empty _ hp
      rw [hemp, Finset.card_empty]
    · rw [if_pos rfl]
      have hsum_le : ((AllPairs.biUnion fun p => Γ_sepOf p.1 p.2).card : ℚ) ≤
          ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach, ((Γ_sepOf W C4).card : ℚ) := by
        have h1 : (AllPairs.biUnion fun p => Γ_sepOf p.1 p.2).card ≤ ∑ p ∈ AllPairs, (Γ_sepOf p.1 p.2).card :=
          Finset.card_biUnion_le
        rw [Finset.sum_sigma] at h1; exact_mod_cast h1
      have htotQ : (w_min : ℚ) * ((AllPairs.biUnion fun p => Γ_sepOf p.1 p.2).card : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3, c_sep] : ℚ) / 13824 := by
        calc _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach, (w_min : ℚ) * ((Γ_sepOf W C4).card : ℚ) := by
                simp_rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
          _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c_sep]) (cylinder C4.1) {2, 4} :=
                Finset.sum_le_sum fun W _ => Finset.sum_le_sum fun C4 _ => hC4_sep W C4 hhs
          _ ≤ _ := hSum_cap c_sep hch_sep
      have hdiv : ((AllPairs.biUnion fun p => Γ_sepOf p.1 p.2).card : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3, c_sep] : ℚ) / ((13824 * w_min : ℕ) : ℚ) := by
        rw [show ((13824 * w_min : ℕ) : ℚ) = 13824 * (w_min : ℚ) by push_cast; ring, ← div_div]
        exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega))).mpr htotQ
      have hq_nat : ((AllPairs.biUnion fun p => Γ_sepOf p.1 p.2).card : ℚ) ≤
          (cdivNat (bjhMixFast c0 c1 c2 c3 c_sep) (13824 * w_min) : ℚ) := by
        rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
      exact_mod_cast hq_nat
  have hZero_tot :
      (AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2).card ≤
        (if hasZero then cdivNat (bjhMixFast c0 c1 c2 c3 c_z) (13824 * w_zero) else 0) := by
    cases hhz : hasZero
    · rw [if_neg (by decide)]
      have hemp : (AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
          obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hγ; rw [hC4_z0 p.1 p.2 hhz] at hp; exact Finset.notMem_empty _ hp
      rw [hemp, Finset.card_empty]
    · rw [if_pos rfl]
      have hsum_le : ((AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2).card : ℚ) ≤
          ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach, ((Γ_zeroOf W C4).card : ℚ) := by
        have h1 : (AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2).card ≤ ∑ p ∈ AllPairs, (Γ_zeroOf p.1 p.2).card :=
          Finset.card_biUnion_le
        rw [Finset.sum_sigma] at h1; exact_mod_cast h1
      have htotQ : (w_zero : ℚ) * ((AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2).card : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3, c_z] : ℚ) / 13824 := by
        calc _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach, (w_zero : ℚ) * ((Γ_zeroOf W C4).card : ℚ) := by
                simp_rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
          _ ≤ ∑ W ∈ Surfaces.attach, ∑ C4 ∈ (Curves4 W).attach,
                ((wW W * wC W C4 : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c_z]) (cylinder C4.1) {2, 4} :=
                Finset.sum_le_sum fun W _ => Finset.sum_le_sum fun C4 _ => hC4_z1 W C4 hhz
          _ ≤ _ := hSum_cap c_z hch_z
      have hdiv : ((AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2).card : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3, c_z] : ℚ) / ((13824 * w_zero : ℕ) : ℚ) := by
        rw [show ((13824 * w_zero : ℕ) : ℚ) = 13824 * (w_zero : ℚ) by push_cast; ring, ← div_div]
        exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega))).mpr htotQ
      have hq_nat : ((AllPairs.biUnion fun p => Γ_zeroOf p.1 p.2).card : ℚ) ≤
          (cdivNat (bjhMixFast c0 c1 c2 c3 c_z) (13824 * w_zero) : ℚ) := by
        rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
      exact_mod_cast hq_nat
  have h1 := (Finset.card_le_card hcov_Γ).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (AllPairs.biUnion fun p => Γ_regOf p.1 p.2) (AllPairs.biUnion fun p => Γ_sepOf p.1 p.2)
  omega

/-- Per-surface subset generalization of `bkk_4cut_bvp_5D_gen`: each surface `W ∈ Surfaces_in`
    only needs to handle its assigned mark subset `Γ_W W ⊆ Γ` (allowing overlapping surfaces `W₁ ∩ W₂`
    to carry distinct auxiliary cut conditions such as `atJet (g_sep W) = 0`). -/
theorem bkk_4cut_bvp_5D_gen_sub {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f₀ f₁ : Row 4) (hf₀ : Irreducible f₀) (ht₀ : 0 < (shape f₀).t) (hproper : ¬ f₀ ∣ f₁)
    {c0 c1 c2 c3 c4b c_sep c_z : BJHCap}
    (hch0 : Chamber3 c0) (hch1 : Chamber3 c1) (hch2 : Chamber3 c2) (hch3 : Chamber3 c3)
    (hch4b : Chamber3 c4b) (hch_sep : Chamber3 c_sep) (hch_z : Chamber3 c_z)
    (hc2_coords : 4 ≤ c2.2.1 ∧ 1 ≤ c2.2.2 ∧ c2.2.1 ≤ c2.1)
    (hf₀_all : ∀ m ∈ (oldEmbedding (toGeneric f₀)).support, Allowed3 c0 m)
    (hf₁_all : ∀ m ∈ (oldEmbedding (toGeneric f₁)).support, Allowed3 c1 m)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f₀ f₁).minimalPrimesFinset)
    (Γ_W : Ideal GeoJets → Finset K1.K)
    (hΓW_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ)
    (hSurf_cov : ∀ γ ∈ Γ, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (useBvp hasSep hasZero : Bool)
    {w_min w_zero : ℕ} (hw_min : 1 ≤ w_min) (hw_zero : 1 ≤ w_zero)
    (hcut_W : ∀ W (hWin : W ∈ Surfaces_in),
      (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      ∃ (wW : ℕ) (QW : GeoJets),
        1 ≤ wW ∧
        (wW : ℕ∞) ≤ cycleLength (intersectionIdeal f₀ f₁) W
          (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
        QW ∉ W ∧
        (∀ m ∈ (oldEmbedding QW).support, Allowed3 c3 m) ∧
        (∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding QW) = 0) ∧
        (∀ C4 (hC4m : C4 ∈ (W ⊔ Ideal.span {QW}).minimalPrimesFinset),
          (∃ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ))) →
          ∃ (wC : ℕ), 1 ≤ wC ∧
            (wC : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {QW}) C4 (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime ∧
            ((w_min ≤ wW * wC ∧
              ((useBvp = true ∧ ∃ γ₀ ∈ Γ_W W, ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
               (useBvp = true ∧ ∃ gC : Row 4,
                 toGeneric gC ∈ C4 ∧ toGeneric (separant gC) ∉ C4 ∧
                 (∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 gC))).support, Allowed3 c2 m) ∧
                 (∀ x y : K1.K, ∀ m ∈ (bvpPoly 133442 gC 133437 x y).support, Allowed3 c4b m) ∧
                 (∀ m ∈ (oldEmbedding (toGeneric (separant gC))).support, Allowed3 c_sep m) ∧
                 (∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet gC (extend (s γ)) = 0) ∧
                 (hasSep = false → ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet (separant gC) (extend (s γ)) ≠ 0)) ∨
               (∃ hC : GeoJets, hC ∉ C4 ∧
                 (∀ m ∈ (oldEmbedding hC).support, Allowed3 c4b m) ∧
                 ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → hC ∈ markIdeal (extend (s γ))) ∨
               (∃ gC : Row 4,
                 toGeneric gC ∈ C4 ∧ toGeneric (separant gC) ∉ C4 ∧
                 (∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 gC))).support, Allowed3 c2 m) ∧
                 (∀ m ∈ (oldEmbedding (toGeneric (separant gC))).support, Allowed3 c_sep m) ∧
                 (∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet gC (extend (s γ)) = 0) ∧
                 (hasSep = false → ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → atJet (separant gC) (extend (s γ)) ≠ 0) ∧
                 ∀ C5 ∈ (sectionIdeal (cylinder C4) (toAlg5 (toGenericField5 (flowRow4To5 gC)))).minimalPrimesFinset,
                   oldEmbedding (toGeneric (separant gC)) ∉ C5 →
                   (∃ γ ∈ Γ_W W, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))) →
                   ∃ E : GeoJets5Alg,
                     (∀ m ∈ E.support, Allowed3 c4b m) ∧
                     E ∉ C5 ∧
                     ∀ γ ∈ Γ_W W, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) → evalAlg5 (extend (s γ)) E = 0))) ∨
             (hasZero = true ∧ w_zero ≤ wW * wC ∧
              ∃ hC : GeoJets, hC ∉ C4 ∧
                (∀ m ∈ (oldEmbedding hC).support, Allowed3 c_z m) ∧
                ∀ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) → hC ∈ markIdeal (extend (s γ)))))) :
    Γ.card ≤
      (if useBvp then
        cdivNat (errors6977 * bjhMixFast c0 c1 c2 c3 c4b + incidenceGap6977 * bjhMixFast c0 c1 c2 c3 (4, 4, 1))
          (13824 * w_min * incidenceGap6977)
      else
        cdivNat (bjhMixFast c0 c1 c2 c3 c4b) (13824 * w_min)) +
      (if hasSep then cdivNat (bjhMixFast c0 c1 c2 c3 c_sep) (13824 * w_min) else 0) +
      (if hasZero then cdivNat (bjhMixFast c0 c1 c2 c3 c_z) (13824 * w_zero) else 0) :=
  bkk_4cut_bvp_5D_gen_sub_dim2 hm f₀ f₁ hf₀ hproper hch0 hch1 hch2 hch3 hch4b hch_sep hch_z
    hc2_coords hf₀_all hf₁_all Surfaces_in hSurf_sub
    (fun W hWin => ((cutCycle_bounds_77 hf₀ ht₀ hproper).1 W (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin))).1)
    Γ_W hΓW_sub hSurf_cov useBvp hasSep hasZero hw_min hw_zero hcut_W

/-- **Unified 5D `bvpPoly` / `enextPoly` / 4D-Cut 4-Cut (`bkk_4cut_bvp_5D_gen`):**
    Handles ALL singular, `y_3`-cylinder, unified `m_W`, and `NonInv` 5D BKK 4-cuts!
    - `useBvp = true`: main term uses `(errors6977 * mix(c4b) + incidenceGap6977 * mix(4,4,1)) / (13824 * w_min * incidenceGap6977)` (supports `≤ 1` mark, `bvpPoly`, 4D cut in `c4b`, AND `enextPoly` in `c4b`!).
    - `useBvp = false`: main term uses `mix(c4b) / (13824 * w_min)` (supports 4D cut in `c4b` AND `enextPoly` in `c4b`!).
    - `hasZero = true`: adds optional zero-order 4D cut branch on `C4` in `c_z` with weight `w_zero`! -/
theorem bkk_4cut_bvp_5D_gen {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f₀ f₁ : Row 4) (hf₀ : Irreducible f₀) (ht₀ : 0 < (shape f₀).t) (hproper : ¬ f₀ ∣ f₁)
    {c0 c1 c2 c3 c4b c_sep c_z : BJHCap}
    (hch0 : Chamber3 c0) (hch1 : Chamber3 c1) (hch2 : Chamber3 c2) (hch3 : Chamber3 c3)
    (hch4b : Chamber3 c4b) (hch_sep : Chamber3 c_sep) (hch_z : Chamber3 c_z)
    (hc2_coords : 4 ≤ c2.2.1 ∧ 1 ≤ c2.2.2 ∧ c2.2.1 ≤ c2.1)
    (hf₀_all : ∀ m ∈ (oldEmbedding (toGeneric f₀)).support, Allowed3 c0 m)
    (hf₁_all : ∀ m ∈ (oldEmbedding (toGeneric f₁)).support, Allowed3 c1 m)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal f₀ f₁).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ, ∃ W ∈ Surfaces_in, W ≤ markIdeal (extend (s γ)))
    (useBvp hasSep hasZero : Bool)
    {w_min w_zero : ℕ} (hw_min : 1 ≤ w_min) (hw_zero : 1 ≤ w_zero)
    (hcut_W : ∀ W (hWin : W ∈ Surfaces_in),
      (∃ γ ∈ Γ, W ≤ markIdeal (extend (s γ))) →
      ∃ (wW : ℕ) (QW : GeoJets),
        1 ≤ wW ∧
        (wW : ℕ∞) ≤ cycleLength (intersectionIdeal f₀ f₁) W
          (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
        QW ∉ W ∧
        (∀ m ∈ (oldEmbedding QW).support, Allowed3 c3 m) ∧
        (∀ γ ∈ Γ, W ≤ markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding QW) = 0) ∧
        (∀ C4 (hC4m : C4 ∈ (W ⊔ Ideal.span {QW}).minimalPrimesFinset),
          (∃ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ))) →
          ∃ (wC : ℕ), 1 ≤ wC ∧
            (wC : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {QW}) C4 (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime ∧
            ((w_min ≤ wW * wC ∧
              ((useBvp = true ∧ ∃ γ₀ ∈ Γ, ∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → γ = γ₀) ∨
               (useBvp = true ∧ ∃ gC : Row 4,
                 toGeneric gC ∈ C4 ∧ toGeneric (separant gC) ∉ C4 ∧
                 (∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 gC))).support, Allowed3 c2 m) ∧
                 (∀ x y : K1.K, ∀ m ∈ (bvpPoly 133442 gC 133437 x y).support, Allowed3 c4b m) ∧
                 (∀ m ∈ (oldEmbedding (toGeneric (separant gC))).support, Allowed3 c_sep m) ∧
                 (∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → atJet gC (extend (s γ)) = 0) ∧
                 (hasSep = false → ∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → atJet (separant gC) (extend (s γ)) ≠ 0)) ∨
               (∃ hC : GeoJets, hC ∉ C4 ∧
                 (∀ m ∈ (oldEmbedding hC).support, Allowed3 c4b m) ∧
                 ∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → hC ∈ markIdeal (extend (s γ))) ∨
               (∃ gC : Row 4,
                 toGeneric gC ∈ C4 ∧ toGeneric (separant gC) ∉ C4 ∧
                 (∀ m ∈ (toAlg5 (toGenericField5 (flowRow4To5 gC))).support, Allowed3 c2 m) ∧
                 (∀ m ∈ (oldEmbedding (toGeneric (separant gC))).support, Allowed3 c_sep m) ∧
                 (∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → atJet gC (extend (s γ)) = 0) ∧
                 (hasSep = false → ∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → atJet (separant gC) (extend (s γ)) ≠ 0) ∧
                 ∀ C5 ∈ (sectionIdeal (cylinder C4) (toAlg5 (toGenericField5 (flowRow4To5 gC)))).minimalPrimesFinset,
                   oldEmbedding (toGeneric (separant gC)) ∉ C5 →
                   (∃ γ ∈ Γ, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ)))) →
                   ∃ E : GeoJets5Alg,
                     (∀ m ∈ E.support, Allowed3 c4b m) ∧
                     E ∉ C5 ∧
                     ∀ γ ∈ Γ, C5 ≤ pointIdeal (jetPoint5Alg (extend (s γ))) → evalAlg5 (extend (s γ)) E = 0))) ∨
             (hasZero = true ∧ w_zero ≤ wW * wC ∧
              ∃ hC : GeoJets, hC ∉ C4 ∧
                (∀ m ∈ (oldEmbedding hC).support, Allowed3 c_z m) ∧
                ∀ γ ∈ Γ, C4 ≤ markIdeal (extend (s γ)) → hC ∈ markIdeal (extend (s γ)))))) :
    Γ.card ≤
      (if useBvp then
        cdivNat (errors6977 * bjhMixFast c0 c1 c2 c3 c4b + incidenceGap6977 * bjhMixFast c0 c1 c2 c3 (4, 4, 1))
          (13824 * w_min * incidenceGap6977)
      else
        cdivNat (bjhMixFast c0 c1 c2 c3 c4b) (13824 * w_min)) +
      (if hasSep then cdivNat (bjhMixFast c0 c1 c2 c3 c_sep) (13824 * w_min) else 0) +
      (if hasZero then cdivNat (bjhMixFast c0 c1 c2 c3 c_z) (13824 * w_zero) else 0) :=
  bkk_4cut_bvp_5D_gen_sub hm f₀ f₁ hf₀ ht₀ hproper hch0 hch1 hch2 hch3 hch4b hch_sep hch_z
    hc2_coords hf₀_all hf₁_all Surfaces_in hSurf_sub (fun _ => Γ) (fun _ _ => Subset.refl _)
    (fun γ hγ => by obtain ⟨W, hWin, hWM⟩ := hSurf_cov γ hγ; exact ⟨W, hWin, hγ, hWM⟩)
    useBvp hasSep hasZero hw_min hw_zero hcut_W

end

end Koala6978.Jet4.Subcase2b5D
