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

/-- **Unconditional Generalized 5D `bvpPoly` 4-Cut (`bkk_4cut_gen_5D_bvp`):**
    100% unconditional (`ZERO henext_not`, `ZERO Invariant` required on non-`includeInv` surfaces!)
    5D BKK 4-cut for ANY irreducible `f : Row 4`, proper `Q₁`, per-`ZP` `g_of ZP`, and `(c3_nk, lZ)`! -/
private theorem bkk_4cut_gen_5D_bvp_core {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4)
    {p_f p_g : Shape} (hp_g : K1_13_7_1.Chamber p_g) (hpt_g : 1 ≤ p_g.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (includeInv hasS0 noS2 : Bool)
    (hpair : (Irreducible f ∧ 0 < (shape f).t ∧ ¬ f ∣ Q₁) ∨
      (noS2 = true ∧ Irreducible Q₁ ∧ 0 < (shape Q₁).t ∧ ¬ Q₁ ∣ f ∧ f ≠ 0))
    (hQ₁ord : ∀ γ ∈ Γ, OrderAt Q₁ (extend (s γ)) (if noS2 then 1 else l₁))
    (hprod_lt_p : includeInv = true → p_f.b * q₁.b < K1.p)
    (c3_nk : BJHCap) (hc3_ch : Chamber3 c3_nk) (hc3_t0 : c3_nk.2.2 = 0)
    (hc3_pos : 1 ≤ c3_nk.1 ∧ 1 ≤ c3_nk.2.1)
    {lZ : ℕ} (hlZ : 1 ≤ lZ)
    (S_keep : Finset (Ideal GeoJets))
    (hinv_spec : includeInv = true → c3_nk = (q₁.b, q₁.j, 0) ∧ p_g = p_f ∧ (l₁ = 1 → lZ = 1))
    (hnoS2 : noS2 = true → (includeInv = true → lZ = 1) ∧
      ∀ (ZP : Ideal GeoJets) (hZ : ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset), ZP ∉ S_keep →
        (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
        (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime)
    (hcov_nk : ∀ γ ∈ Γ, ∃ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep ∧ ZP ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_box : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of ZP)) p_g ∧ toGeneric (g_of ZP) ∈ ZP ∧ toGeneric (separant (g_of ZP)) ∉ ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (g_of ZP) (extend (s γ)) = 0 ∧
        atJet (separant (g_of ZP)) (extend (s γ)) ≠ 0))
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁) →
      (hasS0 = true ∧ ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c3_nk.1 ∧ (shape Q_Z).j ≤ c3_nk.2.1 ∧ toGeneric Q_Z ∉ ZP ∧
        ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) ∨
      (includeInv = true ∧ g_of ZP = f ∧ ¬ Invariant f ZP)) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let bg' := max p_g.b (max (p_g.j + 1) 5)
    let jg' := max p_g.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bg' (jg' + 1), jg' + 1, 1)
    let c3p : BJHCap := (max (bf' - 1) 4, max (jf' - 2) 4, 0)
    let c4B : BJHCap := bjhLiftedCap p_g 133437
    Γ.card ≤
      (if noS2 then bvpTerm c0 c1 c2 c3_nk c4B (l₁ * lZ) else mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ) +
      (if includeInv then bvpTerm c0 c1 c2 c3p c4B 1 else 0) +
      (if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0) +
      (if hasS0 then cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) else 0) := by
  classical
  dsimp only
  let bf' := max p_f.b (max (p_f.j + 1) 5)
  let jf' := max p_f.j 4
  let bg' := max p_g.b (max (p_g.j + 1) 5)
  let jg' := max p_g.j 4
  let db := max bg' (jg' + 1)
  let dj := jg' + 1
  let c0 : BJHCap := (bf', jf', 0)
  let c1 : BJHCap := (q₁.b, q₁.j, 0)
  let c2 : BJHCap := (db, dj, 1)
  let c3p : BJHCap := (max (bf' - 1) 4, max (jf' - 2) 4, 0)
  let c4B : BJHCap := bjhLiftedCap p_g 133437
  let c4pt : BJHCap := (4, 4, 1)
  have hc2_pos : 0 < c2.1 ∧ 0 < c2.2.1 ∧ 0 < c2.2.2 :=
    ⟨by simp only [c2, db, bg']; omega, by simp only [c2, dj, jg']; omega, by simp only [c2]; omega⟩
  have hch_c0 : Chamber3 c0 := ⟨by simp only [c0]; omega, by simp only [c0, bf', jf']; omega⟩
  have hch_c1 : Chamber3 c1 := ⟨by simp only [c1]; omega, hq₁_ch⟩
  have hch_c2 : Chamber3 c2 := ⟨by simp only [c2, dj, jg']; omega, by simp only [c2, db, dj, bg', jg']; omega⟩
  have hch_c3p : Chamber3 c3p := ⟨by simp only [c3p]; omega, by simp only [c3p, bf', jf']; omega⟩
  have hch_c4B : Chamber3 c4B := by
    unfold c4B bjhLiftedCap Chamber3; dsimp only
    have hmin : min (min (1 + 133437) ((2 + 133437 * p_g.t) / 2)) ((4 + 133437 * (p_g.j - 2)) / 4) ≤
        (4 + 133437 * (p_g.j - 2)) / 4 := min_le_right _ _
    exact ⟨by omega, le_max_right _ _⟩
  have hch_c4pt : Chamber3 c4pt := ⟨by decide, by decide⟩
  have hcoords_of (c3 c4 : BJHCap) :
      ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 ![c0, c1, c2, c3, c4] i := fun v => by
    refine ⟨2, ?_⟩; change Allowed3 (bjhScale 6 c2) (Finsupp.single v 1)
    fin_cases v <;> simp [Allowed3, bjhScale, c2, db, dj, bg', jg'] <;> omega
  have h0_of (caps : Fin 5 → BJHCap) (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hrow_allowed (P : Row 4) (B J : ℕ) (hPb : (shape P).b ≤ B) (hPj : (shape P).j ≤ J) :
      ∀ m ∈ (oldEmbedding (toGeneric P)).support, Allowed3 (B, J, 0) m := fun m hm => by
    rw [← Koala6978.Jet4.Descent.toAlg5_toGenericField5_liftRow4To5] at hm
    have hm' : m ∈ (liftRow4To5 P).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
      change (MvPolynomial.map (algebraMap GenericField GeoField)
        (MvPolynomial.map Koala6978.Jet4.polyToGeneric (liftRow4To5 P))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    have hboxP : InBox (shape P) ⟨B, J, (shape P).t⟩ := ⟨hPb, hPj, le_rfl⟩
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
    exact allowed3Row5_mono (a := (bg', jg' + 1, 1)) (b := (db, dj, 1))
      (le_max_left _ _) le_rfl le_rfl (allowed3Row5_flowRow4To5 hg') m hm'
  let J0 := sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))
  let J1 := sectionIdeal J0 (oldEmbedding (toGeneric Q₁))
  let Surfaces : Finset (Ideal GeoJets) :=
    (intersectionIdeal f Q₁).minimalPrimesFinset.filter fun ZP =>
      ZP ∉ S_keep ∧ ∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))
  have hinter_comm : intersectionIdeal f Q₁ = intersectionIdeal Q₁ f := by
    unfold intersectionIdeal; rw [Set.pair_comm]
  have hJ1_comm : sectionIdeal (sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric Q₁))) (oldEmbedding (toGeneric f)) = J1 := by
    dsimp only [J1, J0]; unfold sectionIdeal; simp only [bot_sup_eq]; exact sup_comm _ _
  have hrel_pair : IsRelPrime (toGeneric f) (toGeneric Q₁) := by
    rcases hpair with ⟨hf, _, hprop⟩ | ⟨_, hQ₁, _, hprop, _⟩
    · exact K1_13_7_1.proper_generic f Q₁ hf hprop
    · exact (K1_13_7_1.proper_generic Q₁ f hQ₁ hprop).symm
  have hloc_bound (ZP : Ideal GeoJets) (hZmin : (intersectionIdeal f Q₁).IsMinimalPrime ZP) :
      cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime ≤ (((shape f).b * (shape Q₁).b : ℕ) : ℕ∞) := by
    rcases hpair with ⟨hf, ht, hprop⟩ | ⟨_, hQ₁, hQ₁t, hprop, _⟩
    · exact ((cutCycle_bounds_77 hf ht hprop).1 ZP hZmin).2.2
    · have hZmin' : (intersectionIdeal Q₁ f).IsMinimalPrime ZP := hinter_comm ▸ hZmin
      have h1 := ((cutCycle_bounds_77 hQ₁ hQ₁t hprop).1 ZP hZmin').2.2
      rw [Nat.mul_comm] at h1
      simpa only [← hinter_comm] using h1
  have hAlg_pair (ZP : Ideal GeoJets) (hZmin : (intersectionIdeal f Q₁).IsMinimalPrime ZP) :
      OfDim (cylinder ZP) 3 ∧ J1.IsMinimalPrime (cylinder ZP) ∧
        cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime ≤
          LengthAt J1 (cylinder ZP) (by
            rcases hpair with ⟨hf, _, hprop⟩ | ⟨_, hQ₁, _, hprop, _⟩
            · exact ((P0_9_6_2_3.cylinder_comparison f Q₁ hf hprop).2 ZP hZmin).2.1.isPrime
            · have h2 := ((P0_9_6_2_3.cylinder_comparison Q₁ f hQ₁ hprop).2 ZP (hinter_comm ▸ hZmin)).2.1
              rw [hJ1_comm] at h2; exact h2.isPrime) := by
    rcases hpair with ⟨hf, _, hprop⟩ | ⟨_, hQ₁, _, hprop, _⟩
    · obtain ⟨hdim, hc, hlen⟩ := (P0_9_6_2_3.cylinder_comparison f Q₁ hf hprop).2 ZP hZmin
      exact ⟨hdim, hc, hlen⟩
    · obtain ⟨hdim, hc, hlen⟩ := (P0_9_6_2_3.cylinder_comparison Q₁ f hQ₁ hprop).2 ZP (hinter_comm ▸ hZmin)
      refine ⟨hdim, hJ1_comm ▸ hc, ?_⟩
      simpa only [← hinter_comm, hJ1_comm] using hlen
  have hZ_cut (ZP : Ideal GeoJets) (hZ : ZP ∈ Surfaces) :
      ∃ (tag : Fin 3) (wZ : ℕ) (QZ : GeoJets),
        1 ≤ wZ ∧
        (wZ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP
          (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hZ).1).isPrime ∧
        QZ ∉ ZP ∧
        (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding QZ) = 0) ∧
        ((tag = 0 ∧ hasS0 = true ∧ wZ = l₁ ∧ ∃ Qrow : Row 4, QZ = toGeneric Qrow ∧
            (shape Qrow).b ≤ c3_nk.1 ∧ (shape Qrow).j ≤ c3_nk.2.1 ∧
            ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Qrow (extend (s γ)) lZ) ∨
         (tag = 1 ∧ includeInv = true ∧ l₁ ≤ wZ ∧
            ∀ m ∈ (oldEmbedding QZ).support, Allowed3 (bjhAdd c1 (bjhScale wZ c3p)) m) ∨
         (tag = 2 ∧ noS2 = false ∧ wZ < l₁ ∧ VanishesTo ZP (toGeneric Q₁) wZ ∧
            (∀ m ∈ (oldEmbedding QZ).support, Allowed3 c1 m) ∧
            ∃ α : Fin 4 →₀ ℕ, α.sum (fun _ c => c) = wZ ∧ QZ = hasseDeriv α (toGeneric Q₁))) := by
    have hZf := Finset.mem_filter.mp hZ
    have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    by_cases hv : noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁
    · have hlen_ge : (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime := by
        rcases hv with hns | hvan
        · exact (hnoS2 hns).2 ZP hZf.1 hZf.2.1 hZf.2.2
        · rcases hpair with ⟨hf, _, hprop⟩ | ⟨hns, _⟩
          · exact cycleLength_intersection_ge_of_vanishesTo hf hprop hZmin hvan
          · exact (hnoS2 hns).2 ZP hZf.1 hZf.2.1 hZf.2.2
      rcases hcut_bad ZP hZf.1 hZf.2.1 hZf.2.2 hv with ⟨hs0, Qrow, hQb, hQj, hQZnot, hQord⟩ | ⟨hinc, hgeq, hnoninv⟩
      · refine ⟨0, l₁, toGeneric Qrow, hl₁, hlen_ge, hQZnot, ?_,
          Or.inl ⟨rfl, hs0, rfl, Qrow, rfl, hQb, hQj, hQord⟩⟩
        intro γ hγ hZM; rw [evalAlg5_oldEmbedding_5d]
        exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hZM) (by omega))
      · have hlen_lt : cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime < (K1.p : ℕ∞) := by
          have h1 := hloc_bound ZP hZmin
          have h2 : (shape f).b * (shape Q₁).b < K1.p := (Nat.mul_le_mul hf_box.1 hQ₁_box.1).trans_lt (hprod_lt_p hinc)
          exact lt_of_le_of_lt h1 (by exact_mod_cast h2)
        have hlen_ne_top : cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime ≠ ⊤ := ne_top_of_lt hlen_lt
        set v := (cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime).toNat
        have hv_eq : cycleLength (intersectionIdeal f Q₁) ZP hZmin.isPrime = (v : ℕ∞) :=
          (ENat.natCast_toNat hlen_ne_top).symm
        have hv_lt_p : v < K1.p := by have : (v : ℕ∞) < (K1.p : ℕ∞) := hv_eq ▸ hlen_lt; exact_mod_cast this
        have hl₁_le_v : l₁ ≤ v := by
          rw [hv_eq] at hlen_ge; exact_mod_cast hlen_ge
        have hsepZ : toGeneric (separant f) ∉ ZP := by
          have := (hg_box ZP hZf.1 hZf.2.1 hZf.2.2).2.2.1; rwa [hgeq] at this
        have htan_not : toGeneric (K1_13_6_1.tangentCut f Q₁ v) ∉ ZP :=
          P0_9_6_1.chart_cut hZmin hrel_pair hsepZ hnoninv (by omega) hv_lt_p hv_eq
        have htan_on : ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) →
            evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric (K1_13_6_1.tangentCut f Q₁ v))) = 0 := by
          intro γ hγ _; rw [evalAlg5_oldEmbedding_5d]
          exact K1_13_6_1.mem_markIdeal.mpr
            (K1_13_6_1.tangentCut_vanishes f Q₁ (extend (s γ)) v (hon γ hγ)
              (atJet_eq_zero_of_orderAt_5d (hQ₁ord γ hγ) (by split_ifs <;> omega)))
        have htbj := tangentCut_bj_le (bf := bf') (jf := jf') (bq := q₁.b) (jq := q₁.j)
          (hf_box.1.trans (le_max_left _ _)) (hf_box.2.1.trans (le_max_left _ _))
          hQ₁_box.1 hQ₁_box.2.1 (by simp only [bf']; omega) (by simp only [jf']; omega) v
        have htan_all : ∀ m ∈ (oldEmbedding (toGeneric (K1_13_6_1.tangentCut f Q₁ v))).support,
            Allowed3 (bjhAdd c1 (bjhScale v c3p)) m := fun m hm => by
          have h1 := hrow_allowed (K1_13_6_1.tangentCut f Q₁ v) (q₁.b + v * (bf' - 1)) (q₁.j + v * (jf' - 2)) htbj.1 htbj.2 m hm
          exact allowed3_mono (by simp only [bjhAdd, bjhScale, c1, c3p]; exact Nat.add_le_add_left (Nat.mul_le_mul_left v (le_max_left _ _)) _)
            (by simp only [bjhAdd, bjhScale, c1, c3p]; exact Nat.add_le_add_left (Nat.mul_le_mul_left v (le_max_left _ _)) _)
            (by simp [bjhAdd, bjhScale, c1, c3p]) h1
        exact ⟨1, v, toGeneric (K1_13_6_1.tangentCut f Q₁ v), by omega, le_of_eq hv_eq.symm,
          htan_not, htan_on, Or.inr (Or.inl ⟨rfl, hinc, hl₁_le_v, htan_all⟩)⟩
    · push Not at hv
      have hns_f : noS2 = false := Bool.eq_false_iff.mpr hv.1
      obtain ⟨hf, _, hprop⟩ : Irreducible f ∧ 0 < (shape f).t ∧ ¬ f ∣ Q₁ := by
        rcases hpair with h | ⟨hns, _⟩
        · exact h
        · exact absurd (hns.symm.trans hns_f) (by decide)
      obtain ⟨α, hαlt, hαnot, hαvan, _⟩ := exists_minimal_proper_hasse_cut hv.2
      set rZ := α.sum fun _ c => c
      have hrZ1 : 1 ≤ rZ := by
        by_contra! h0
        have hα0 : α = 0 := by
          ext i; by_cases hi : i ∈ α.support
          · have hle : α i ≤ rZ := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
            change α i = 0; omega
          · exact Finsupp.notMem_support_iff.mp hi
        subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero] at hαnot
        exact hαnot (hZmin.1.2 (Ideal.subset_span (by simp)))
      have hQZ_all : ∀ m ∈ (oldEmbedding (hasseDeriv α (toGeneric Q₁))).support, Allowed3 c1 m := fun m hm => by
        rw [oldEmbedding_hasseDeriv_5d] at hm; exact allowed3_hasseDeriv hQ₁_allowed _ m hm
      have hQZ_on (γ : K1.K) (hγ : γ ∈ Γ) (_ : ZP ≤ markIdeal (extend (s γ))) :
          evalAlg5 (extend (s γ)) (oldEmbedding (hasseDeriv α (toGeneric Q₁))) = 0 := by
        rw [evalAlg5_oldEmbedding_5d]
        change K1_13_6.evalGeneric (extend (s γ)) (hasseDeriv α (MvPolynomial.map K1_13_6.genericCoeffs Q₁)) = 0
        rw [← hasseDeriv_map K1_13_6.genericCoeffs α Q₁]
        have hord := orderAt_hasseDeriv (by simpa only [hns_f, Bool.false_eq_true, ↓reduceIte] using hQ₁ord γ hγ) α
        have hpos : 0 < l₁ - multiOrder α := by change 0 < l₁ - α.sum (fun _ c => c); exact Nat.sub_pos_of_lt hαlt
        exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d hord hpos)
      exact ⟨2, rZ, hasseDeriv α (toGeneric Q₁), hrZ1,
        cycleLength_intersection_ge_of_vanishesTo hf hprop hZmin hαvan, hαnot, hQZ_on,
        Or.inr (Or.inr ⟨rfl, hns_f, hαlt, hαvan, hQZ_all, α, rfl, rfl⟩)⟩
  choose tag wZ QZ hwZ1 hwZlen hQZnot hQZon hZcases using hZ_cut
  have hBKK_sum (c3 c4 : BJHCap) (hc3 : Chamber3 c3) (hc4 : Chamber3 c4)
      (Ssub : Finset {x // x ∈ Surfaces}) :
      (∑ ZP ∈ Ssub, (wZ ZP.1 ZP.2 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) (cylinder ZP.1) {2, 3, 4}) ≤
        (bjhMix ![c0, c1, c2, c3, c4] : ℚ) / 13824 := by
    let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
    let B := capFamily6 caps
    have hch : ∀ i, Chamber3 (caps i) := fun i => by fin_cases i; exact hch_c0; exact hch_c1; exact hch_c2; exact hc3; exact hc4
    have hcomp : ∀ ZP ∈ Ssub, ∃ hc : J1.IsMinimalPrime (cylinder ZP.1),
        (wZ ZP.1 ZP.2 : ℕ∞) ≤ LengthAt J1 (cylinder ZP.1) hc.isPrime := fun ZP _ => by
      have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp ZP.2).1
      obtain ⟨_, hc, hl⟩ := hAlg_pair ZP.1 hZmin
      exact ⟨hc, (hwZlen ZP.1 ZP.2).trans hl⟩
    have hinj : Set.InjOn (fun ZP : {x // x ∈ Surfaces} => cylinder ZP.1) (Ssub : Set _) :=
      fun a _ b _ h => Subtype.ext (cylinder_injective_5d h)
    have hJ1_le : mixedDegree6 B J1 {2, 3, 4} ≤ mixedDegree6 B ⊥ Finset.univ ∧ DimLE J1 3 := by
      rcases hpair with ⟨hf, _, hprop⟩ | ⟨_, hQ₁, _, hprop, _⟩
      · obtain ⟨hregQ, _⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hprop
        have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))) := by
          apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
          rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
          exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
        have hJ0dim : DimLE J0 4 := K1_13_6_2_4.dim_le_after_section hregf K1_13_6_2_4.ambient_dim
        have hJ1dim : DimLE J1 3 := K1_13_6_2_4.dim_le_after_section hregQ hJ0dim
        have hcutQ := properCut6 B (h0_of caps) J0 {2, 3, 4} 1 (by decide) hJ0dim
          (oldEmbedding (toGeneric Q₁)) (fun k _ hk => pow_support_cap6_5d hQ₁_allowed k hk) hregQ
        have hcutf := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide) K1_13_6_2_4.ambient_dim
          (oldEmbedding (toGeneric f)) (fun k _ hk => pow_support_cap6_5d hf_allowed k hk) hregf
        have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
        rw [hall] at hcutf
        exact ⟨hcutQ.trans hcutf, hJ1dim⟩
      · obtain ⟨hregfQ, _⟩ := P0_9_6_2_3.cylinder_comparison Q₁ f hQ₁ hprop
        let J0' := sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric Q₁))
        have hregQ₁ : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric Q₁))) := by
          apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
          rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
          exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne (K1_13_6_3_6.toGeneric_ne_zero hQ₁.ne_zero)
        have hJ0'dim : DimLE J0' 4 := K1_13_6_2_4.dim_le_after_section hregQ₁ K1_13_6_2_4.ambient_dim
        have hJ1dim : DimLE J1 3 := hJ1_comm ▸ K1_13_6_2_4.dim_le_after_section hregfQ hJ0'dim
        have hcutf := properCut6 B (h0_of caps) J0' {2, 3, 4} 0 (by decide) hJ0'dim
          (oldEmbedding (toGeneric f)) (fun k _ hk => pow_support_cap6_5d hf_allowed k hk) hregfQ
        have hcutQ := properCut6 B (h0_of caps) ⊥ {0, 2, 3, 4} 1 (by decide) K1_13_6_2_4.ambient_dim
          (oldEmbedding (toGeneric Q₁)) (fun k _ hk => pow_support_cap6_5d hQ₁_allowed k hk) hregQ₁
        have hall : (insert (1 : Fin 5) {0, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
        rw [hall] at hcutQ; rw [hJ1_comm] at hcutf
        exact ⟨hcutf.trans hcutQ, hJ1dim⟩
    have hs := cycleComparison6 B (h0_of caps) (hcoords_of c3 c4) J1 {2, 3, 4} hJ1_le.2 Ssub
      (fun ZP => cylinder ZP.1) (fun ZP => wZ ZP.1 ZP.2) hinj hcomp
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact (hs.trans hJ1_le.1).trans hab
  let c3Of (ZP : {x // x ∈ Surfaces}) : BJHCap :=
    if tag ZP.1 ZP.2 = 0 then c3_nk
    else if tag ZP.1 ZP.2 = 1 then bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p)
    else c1
  have hQZ_all_c3Of (ZP : {x // x ∈ Surfaces}) :
      ∀ m ∈ (oldEmbedding (QZ ZP.1 ZP.2)).support, Allowed3 (c3Of ZP) m := by
    dsimp only [c3Of]
    rcases hZcases ZP.1 ZP.2 with ⟨ht0, _, _, Qrow, hQeq, hQb, hQj, _⟩ | ⟨ht1, _, _, hall⟩ | ⟨ht2, _, _, _, hall, _⟩
    · rw [if_pos ht0, hQeq]
      exact fun m hm => allowed3_mono (a := (c3_nk.1, c3_nk.2.1, 0)) (b := c3_nk) le_rfl le_rfl (Nat.zero_le _)
        (hrow_allowed Qrow c3_nk.1 c3_nk.2.1 hQb hQj m hm)
    · rw [if_neg (by rw [ht1]; decide), if_pos ht1]; exact hall
    · rw [if_neg (by rw [ht2]; decide), if_neg (by rw [ht2]; decide)]; exact hall
  let G_of (ZP : Ideal GeoJets) : GeoJets5Alg := toAlg5 (toGenericField5 (flowRow4To5 (g_of ZP)))
  let Graphs (ZP : Ideal GeoJets) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal (cylinder ZP) (G_of ZP)).minimalPrimesFinset.filter fun S =>
      oldEmbedding (toGeneric (separant (g_of ZP))) ∉ S
  let Curves (ZP : {x // x ∈ Surfaces}) (S : Ideal GeoJets5Alg) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal S (oldEmbedding (QZ ZP.1 ZP.2))).minimalPrimesFinset.filter fun C =>
      ∃ γ ∈ Γ, C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  let IsMain (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : Prop :=
    (tag ZP.1 ZP.2 = 0 ∧ VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) lZ) ∨
    tag ZP.1 ZP.2 = 1 ∨
    (tag ZP.1 ZP.2 = 2 ∧ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁)
  let minOrd (C : Ideal GeoJets5Alg) (P : GeoJets5Alg) (l : ℕ) : ℕ :=
    if h : VanishesTo C P l then l else multiOrder (exists_minimal_proper_hasse_cut h).choose
  let wCurve (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : ℕ :=
    if tag ZP.1 ZP.2 = 0 then
      if VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) lZ then lZ
      else max 1 (minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ)
    else if tag ZP.1 ZP.2 = 1 then 1
    else
      if VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ then l₁ - wZ ZP.1 ZP.2
      else max 1 (minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2)
  have hfiber_pow_bound (c3_out c4 : BJHCap) (ZP : {x // x ∈ Surfaces}) (a : ℕ) (ha : 1 ≤ a)
      (hscale : a * (c3Of ZP).1 ≤ c3_out.1 ∧ a * (c3Of ZP).2.1 ≤ c3_out.2.1 ∧ a * (c3Of ZP).2.2 ≤ c3_out.2.2) :
      let B := capFamily6 ![c0, c1, c2, c3_out, c4]
      ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S, ((a * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 B C {4} ≤
        mixedDegree6 B (cylinder ZP.1) {2, 3, 4} := by
    intro B
    have hZf := Finset.mem_filter.mp ZP.2
    have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    obtain ⟨hg_p, _, hsepZ, _⟩ := hg_box ZP.1 hZf.1 hZf.2.1 hZf.2.2
    obtain ⟨hZdim, hcZ, _⟩ := hAlg_pair ZP.1 hZmin
    have hGnot : G_of ZP.1 ∉ cylinder ZP.1 := flowRow4To5_not_mem_cylinder_5d hsepZ
    have hGstep := divisorBound6 B (h0_of _) (hcoords_of c3_out c4) (cylinder ZP.1) {3, 4} 2
      hcZ.isPrime (by decide) hZdim (G_of ZP.1) (fun k _ hk => pow_support_cap6_5d (hG_allowed_of _ hg_p) k hk) hGnot
      (Graphs ZP.1) id (fun _ => 1) (Set.injOn_id _) (fun S hS => by
        have hSmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hS).1
        exact ⟨hSmin, K1_13_6_2_4.one_le_length hSmin⟩)
    simp only [Nat.cast_one, one_mul, id_eq] at hGstep
    refine (Finset.sum_le_sum fun S hS => ?_).trans hGstep
    have hSf := Finset.mem_filter.mp hS
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hSdim : OfDim S 2 := K1_13_6_2_4_5.dim_after_proper_cut hcZ.isPrime hZdim hGnot hSmin
    have hcomap := comap_graph_eq_5d hZmin.isPrime rfl hZdim hsepZ hSmin hSf.2
    have hQZnotS : oldEmbedding (QZ ZP.1 ZP.2) ∉ S := fun hm => by
      have hm' : QZ ZP.1 ZP.2 ∈ S.comap oldEmbedding := hm; rw [hcomap] at hm'; exact hQZnot ZP.1 ZP.2 hm'
    have hQZpow_notS : (oldEmbedding (QZ ZP.1 ZP.2)) ^ a ∉ S := fun hm =>
      hQZnotS (hSmin.isPrime.mem_of_pow_mem a hm)
    exact divisorBound6 B (h0_of _) (hcoords_of c3_out c4) S {4} 3 hSmin.isPrime (by decide) hSdim
      ((oldEmbedding (QZ ZP.1 ZP.2)) ^ a)
      (fun k _ hk => pow_support_scale_cap6_5d (hQZ_all_c3Of ZP) hscale k hk) hQZpow_notS
      (Curves ZP S) id (fun C => a * wCurve ZP C) (Set.injOn_id _) (fun C hC => by
        have hCmin0 := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
        have hCmin : (sectionIdeal S ((oldEmbedding (QZ ZP.1 ZP.2)) ^ a)).IsMinimalPrime C :=
          (pow_mem_minimalPrimes_iff_5d ha).mpr hCmin0
        refine ⟨hCmin, ?_⟩
        unfold wCurve; have _ : S.IsPrime := hSmin.isPrime; have _ : C.IsPrime := hCmin.isPrime
        have hvan1_D : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) 1 := by
          intro α hα
          have hα0 : α = 0 := by
            ext i; by_cases hi : i ∈ α.support
            · have hle : α i ≤ α.sum fun _ c => c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
              change α i = 0; omega
            · exact Finsupp.notMem_support_iff.mp hi
          subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
          exact hCmin0.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        split_ifs with ht0 hvanZ ht1 hvan1
        · exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvanZ)
        · have hmo : minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ =
              multiOrder (exists_minimal_proper_hasse_cut hvanZ).choose := by
            dsimp only [minOrd]; rw [dif_neg hvanZ]
          have hvan_m : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) (max 1 (minOrd C (oldEmbedding (QZ ZP.1 ZP.2)) lZ)) := by
            rw [hmo]
            by_cases hm1 : 1 ≤ multiOrder (exists_minimal_proper_hasse_cut hvanZ).choose
            · rw [max_eq_right hm1]; exact (exists_minimal_proper_hasse_cut hvanZ).choose_spec.2.2.1
            · rw [max_eq_left (by omega)]; exact hvan1_D
          exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvan_m)
        · rw [Nat.mul_one]
          exact principalCut_cycleLength_ge hQZpow_notS hCmin (by simpa only [Nat.mul_one] using mem_maximalIdeal_pow_pow_5d (a := a) hvan1_D)
        · rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, _, α, hαsum, hQeq⟩
          · exact (ht0 h0).elim
          · exact (ht1 h1).elim
          · have hvanQZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) (l₁ - wZ ZP.1 ZP.2) := by
              rw [hQeq, oldEmbedding_hasseDeriv_5d]
              have hsum_eq : (α.mapDomain Fin.castSucc).sum (fun _ c => c) = wZ ZP.1 ZP.2 := by
                rw [← hαsum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
              rw [← hsum_eq]; exact hasseDeriv_comp_vanishesTo hvan1 _
            exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvanQZ)
        · rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, _, α, hαsum, hQeq⟩
          · exact (ht0 h0).elim
          · exact (ht1 h1).elim
          · have hmo : minOrd C (oldEmbedding (toGeneric Q₁)) l₁ =
                multiOrder (exists_minimal_proper_hasse_cut hvan1).choose := by
              dsimp only [minOrd]; rw [dif_neg hvan1]
            have hvan_m : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2))
                (max 1 (minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2)) := by
              rw [hmo]
              by_cases hm1 : 1 ≤ multiOrder (exists_minimal_proper_hasse_cut hvan1).choose - wZ ZP.1 ZP.2
              · rw [max_eq_right hm1, hQeq, oldEmbedding_hasseDeriv_5d]
                have hsum_eq : (α.mapDomain Fin.castSucc).sum (fun _ c => c) = wZ ZP.1 ZP.2 := by
                  rw [← hαsum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
                rw [← hsum_eq]
                exact hasseDeriv_comp_vanishesTo (exists_minimal_proper_hasse_cut hvan1).choose_spec.2.2.1 _
              · rw [max_eq_left (by omega)]; exact hvan1_D
            exact principalCut_cycleLength_ge hQZpow_notS hCmin (mem_maximalIdeal_pow_pow_5d hvan_m))
  have hfiber_bound (c4 : BJHCap) (ZP : {x // x ∈ Surfaces}) :
      let B := capFamily6 ![c0, c1, c2, c3Of ZP, c4]
      ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S, (wCurve ZP C : ℚ) * mixedDegree6 B C {4} ≤
        mixedDegree6 B (cylinder ZP.1) {2, 3, 4} := by
    have h := hfiber_pow_bound (c3Of ZP) c4 ZP 1 le_rfl ⟨by omega, by omega, by omega⟩
    simpa only [one_mul] using h
  let hit (C : Ideal GeoJets5Alg) : Finset K1.K :=
    Γ.filter fun γ => C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  let AllTriples := Surfaces.attach.sigma fun ZP => (Graphs ZP.1).sigma fun S => Curves ZP S
  let MainTriples := AllTriples.filter fun T => IsMain T.1 T.2.2
  let Zero1Triples := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2 ∧ tag T.1.1 T.1.2 = 2
  let Zero3Triples := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2 ∧ tag T.1.1 T.1.2 = 0
  have hcover_Γ : Γ ⊆ AllTriples.biUnion fun T => hit T.2.2 := by
    intro γ hγ
    obtain ⟨ZP, hZmem_min, hZnot_keep, hZM⟩ := hcov_nk γ hγ
    have hZmem : ZP ∈ Surfaces := Finset.mem_filter.mpr
      ⟨hZmem_min, hZnot_keep, γ, hγ, hZM⟩
    have hZf := Finset.mem_filter.mp hZmem
    obtain ⟨_, _, _, hgon⟩ := hg_box ZP hZf.1 hZf.2.1 hZf.2.2
    have hcyl_le : cylinder ZP ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
      rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
      change evalAlg5 (extend (s γ)) (oldEmbedding g) = 0; rw [evalAlg5_oldEmbedding_5d]; exact hZM hg
    have hpt_G : evalAlg5 (extend (s γ)) (G_of ZP) = 0 := by
      change evalAlg5 (extend (s γ)) (toAlg5 (toGenericField5 (flowRow4To5 (g_of ZP)))) = 0
      rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5, Koala6978.Jet4.evalGeneric5_toGenericField5,
        atJet_flowRow4To5, (hgon γ hγ hZM).1, Polynomial.derivative_zero, map_zero, map_zero]
    have _ : (pointIdeal (jetPoint5Alg (extend (s γ)))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S, hSmin, hSM⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hcyl_le ((Ideal.span_singleton_le_iff_mem _).mpr hpt_G))
    have hsepS : oldEmbedding (toGeneric (separant (g_of ZP))) ∉ S := fun hm => by
      have h0 : evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric (separant (g_of ZP)))) = 0 := hSM hm
      rw [evalAlg5_oldEmbedding_5d] at h0; exact (hgon γ hγ hZM).2 (K1_13_6_1.mem_markIdeal.mp h0)
    have hSmem : S ∈ Graphs ZP := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hSmin, hsepS⟩
    obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hSM ((Ideal.span_singleton_le_iff_mem _).mpr (hQZon ZP hZmem γ hγ hZM)))
    have hCmem : C ∈ Curves ⟨ZP, hZmem⟩ S := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, γ, hγ, hCM⟩
    exact Finset.mem_biUnion.mpr ⟨⟨⟨ZP, hZmem⟩, ⟨S, C⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hSmem, hCmem⟩⟩,
      Finset.mem_filter.mpr ⟨hγ, hCM⟩⟩
  have hT_dim (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ AllTriples) : T.2.2.IsPrime ∧ OfDim T.2.2 1 := by
    have h1 := Finset.mem_sigma.mp hT; have h2 := Finset.mem_sigma.mp h1.2
    have hSf := Finset.mem_filter.mp h2.1
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp h2.2).1
    have hZf := Finset.mem_filter.mp T.1.2
    have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    obtain ⟨_, _, hsepZ, _⟩ := hg_box T.1.1 hZf.1 hZf.2.1 hZf.2.2
    obtain ⟨hZdim, hcZ, _⟩ := hAlg_pair T.1.1 hZmin
    have hGnot : G_of T.1.1 ∉ cylinder T.1.1 := flowRow4To5_not_mem_cylinder_5d hsepZ
    have hSdim : OfDim T.2.1 2 := K1_13_6_2_4_5.dim_after_proper_cut hcZ.isPrime hZdim hGnot hSmin
    have hcomap := comap_graph_eq_5d hZmin.isPrime rfl hZdim hsepZ hSmin hSf.2
    have hQZnot : oldEmbedding (QZ T.1.1 T.1.2) ∉ T.2.1 := fun hm => by
      have hm' : QZ T.1.1 T.1.2 ∈ T.2.1.comap oldEmbedding := hm; rw [hcomap] at hm'; exact hQZnot T.1.1 T.1.2 hm'
    exact ⟨hCmin.isPrime, K1_13_6_2_4_5.dim_after_proper_cut hSmin.isPrime hSdim hQZnot hCmin⟩
  have hZero_of_not_van (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ AllTriples) (c3_out c4 : BJHCap) (Qrow : Row 4) (l : ℕ)
      (hQall : ∀ m ∈ (oldEmbedding (toGeneric Qrow)).support, Allowed3 c4 m)
      (hQord : ∀ γ ∈ hit T.2.2, OrderAt Qrow (extend (s γ)) l)
      (hnotvan : ¬ VanishesTo T.2.2 (oldEmbedding (toGeneric Qrow)) l) :
      ((l - minOrd T.2.2 (oldEmbedding (toGeneric Qrow)) l : ℕ) : ℚ) * ((hit T.2.2).card : ℚ) ≤
        mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4]) T.2.2 {4} := by
    obtain ⟨hCp, hCdim⟩ := hT_dim T hT
    set α := (exists_minimal_proper_hasse_cut hnotvan).choose
    have hα_spec := (exists_minimal_proper_hasse_cut hnotvan).choose_spec
    have hαlt : multiOrder α < l := hα_spec.1
    have hαnot : hasseDeriv α (oldEmbedding (toGeneric Qrow)) ∉ T.2.2 := hα_spec.2.1
    have hmo : minOrd T.2.2 (oldEmbedding (toGeneric Qrow)) l = multiOrder α := by
      dsimp only [minOrd]; rw [dif_neg hnotvan]
    rw [hmo]
    let pts := (hit T.2.2).image fun γ => jetPoint5Alg (extend (s γ))
    have hcard : pts.card = (hit T.2.2).card := Finset.card_image_of_injOn
      ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono (Finset.filter_subset _ _))
    rw [← hcard]
    refine point_bound6_cut_mult_5d (hcoords_of c3_out c4) hCp hCdim pts (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hγ).2)
      (hasseDeriv α (oldEmbedding (toGeneric Qrow))) (allowed3_hasseDeriv hQall α) hαnot (by omega)
      (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        exact hasseDeriv_comp_vanishesTo (vanishesTo_pointIdeal_of_orderAt_5d (hQord γ hγ)) α)
  have hMain_bvp (T : _) (hT : T ∈ MainTriples) (c3_out : BJHCap) :
      (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
        (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) T.2.2 {4} +
        (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) T.2.2 {4} := by
    have hTf := Finset.mem_filter.mp hT
    obtain ⟨hCp, hCdim⟩ := hT_dim T hTf.1
    have h1 := Finset.mem_sigma.mp hTf.1; have h2 := Finset.mem_sigma.mp h1.2
    have hZf := Finset.mem_filter.mp T.1.2; have hSf := Finset.mem_filter.mp h2.1; have hCf := Finset.mem_filter.mp h2.2
    obtain ⟨hg_p, _, _, hgon⟩ := hg_box T.1.1 hZf.1 hZf.2.1 hZf.2.2
    let Δ := hit T.2.2
    obtain ⟨γ₀, hγ₀, hγ₀_le⟩ := hCf.2
    have hpt1 := point_bound6_one_5d (caps := ![c0, c1, c2, c3_out, c4pt]) (hcoords_of c3_out c4pt)
      (fun v => by fin_cases v <;> simp [Allowed3, c4pt]) hCp hCdim (jetPoint5Alg (extend (s γ₀))) hγ₀_le
    let md_b := mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) T.2.2 {4}
    have hmd_b_nn : 0 ≤ md_b := mixedDegree6_nonneg _ (h0_of _) T.2.2 {4} (by rw [Finset.card_singleton]; exact hCdim.le)
    let d_nat : ℕ := Int.toNat ⌊md_b⌋
    have hd_le_md : (d_nat : ℚ) ≤ md_b := by
      have hfl_nn : 0 ≤ ⌊md_b⌋ := Int.floor_nonneg.mpr hmd_b_nn
      have h1' : ((Int.toNat ⌊md_b⌋ : ℤ) : ℚ) = (⌊md_b⌋ : ℚ) := by rw [Int.toNat_of_nonneg hfl_nn]
      change ((Int.toNat ⌊md_b⌋ : ℕ) : ℚ) ≤ md_b
      rw [show ((Int.toNat ⌊md_b⌋ : ℕ) : ℚ) = ((Int.toNat ⌊md_b⌋ : ℤ) : ℚ) by norm_cast, h1']
      exact Int.floor_le md_b
    have hZM_of (γ : K1.K) (hγ : γ ∈ Δ) : T.1.1 ≤ markIdeal (extend (s γ)) := fun q hq => by
      have h1' : oldEmbedding q ∈ T.2.2 := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hCf.1).1.2)
        ((le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hSf.1).1.2) (Ideal.mem_map_of_mem oldEmbedding hq))
      have h0 : evalAlg5 (extend (s γ)) (oldEmbedding q) = 0 := (Finset.mem_filter.mp hγ).2 h1'
      rwa [evalAlg5_oldEmbedding_5d] at h0
    let persistent : Finset I := Finset.univ.filter fun i => bvpPoly 133442 (g_of T.1.1) 133437 (K1.node i) (w i) ∈ T.2.2
    have hnc : K1_13_5.NodeCapacity w Δ s d_nat := by
      refine ⟨persistent, fun i hi γ hγ => ?_, fun i hi => ?_⟩
      · have hmem : bvpPoly 133442 (g_of T.1.1) 133437 (K1.node i) (w i) ∈ T.2.2 := (Finset.mem_filter.mp hi).2
        have hγf := Finset.mem_filter.mp hγ
        have h0 : evalAlg5 (extend (s γ)) (bvpPoly 133442 (g_of T.1.1) 133437 (K1.node i) (w i)) = 0 := hγf.2 hmem
        exact (evalAlg5_bvpPoly_iff ((hm.degree γ hγf.1).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977]))
          (hgon γ hγf.1 (hZM_of γ hγ)).1 (hgon γ hγf.1 (hZM_of γ hγ)).2 (K1.node i) (w i)).mp h0
      · have hnot : bvpPoly 133442 (g_of T.1.1) 133437 (K1.node i) (w i) ∉ T.2.2 := fun hm' =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm'⟩)
        let U := (Δ.filter fun γ => (s γ).eval (K1.node i) = w i).image fun γ => jetPoint5Alg (extend (s γ))
        have hUcard : U.card = (Δ.filter fun γ => (s γ).eval (K1.node i) = w i).card :=
          Finset.card_image_of_injOn ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono
            (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))
        have hpb := point_bound6_cut_5d (caps := ![c0, c1, c2, c3_out, c4B]) (hcoords_of c3_out c4B) hCp hCdim U
          (fun z hz => by obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
          (bvpPoly 133442 (g_of T.1.1) 133437 (K1.node i) (w i)) (bvpPoly_allowed3 hp_g hpt_g hg_p (by omega) _ _) hnot
          (fun z hz => by
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            have hγf := Finset.mem_filter.mp hγ
            have hγΔ := hγf.1
            have hγΓ := (Finset.mem_filter.mp hγΔ).1
            exact (evalAlg5_bvpPoly_iff ((hm.degree γ hγΓ).trans_lt (by norm_num [Koala6978.Jet4.Descent.bankDegree6977]))
              (hgon γ hγΓ (hZM_of γ hγΔ)).1 (hgon γ hγΓ (hZM_of γ hγΔ)).2 (K1.node i) (w i)).mpr hγf.2)
        rw [hUcard] at hpb
        have hle_int : ((Δ.filter fun γ => (s γ).eval (K1.node i) = w i).card : ℤ) ≤ ⌊md_b⌋ :=
          Int.le_floor.mpr (by rw [Int.cast_natCast]; exact hpb)
        have hfl_nn : 0 ≤ ⌊md_b⌋ := Int.floor_nonneg.mpr hmd_b_nn
        omega
    have hcntQ : (incidenceGap6977 : ℚ) * (Δ.card : ℚ) ≤ (errors6977 : ℚ) * (d_nat : ℚ) + (incidenceGap6977 : ℚ) := by
      exact_mod_cast nodeCapacity_count_77 (hm.mono (Finset.filter_subset _ _)) hnc
    nlinarith [show (0 : ℚ) ≤ (errors6977 : ℚ) from Nat.cast_nonneg _,
               show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) from Nat.cast_nonneg _]
  let mainSumOf (ZP : {x // x ∈ Surfaces}) : ℕ :=
    ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C), (hit C).card
  let Φ (c3 : BJHCap) (ZP : {x // x ∈ Surfaces}) : ℚ :=
    (errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4B]) (cylinder ZP.1) {2, 3, 4} +
    (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder ZP.1) {2, 3, 4}
  have hΦ_nn (c3 : BJHCap) (ZP : {x // x ∈ Surfaces}) : 0 ≤ Φ c3 ZP := by
    have hZf := Finset.mem_filter.mp ZP.2; have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    have h1 := mixedDegree6_nonneg (capFamily6 ![c0, c1, c2, c3, c4B]) (h0_of _) _ _ (by rw [show ({2, 3, 4} : Finset (Fin 5)).card = 3 by decide]; exact (hAlg_pair ZP.1 hZmin).1.le)
    have h2 := mixedDegree6_nonneg (capFamily6 ![c0, c1, c2, c3, c4pt]) (h0_of _) _ _ (by rw [show ({2, 3, 4} : Finset (Fin 5)).card = 3 by decide]; exact (hAlg_pair ZP.1 hZmin).1.le)
    dsimp only [Φ]; positivity
  have hΦ_BKK (c3 : BJHCap) (hc3 : Chamber3 c3) :
      ∑ ZP ∈ Surfaces.attach, (wZ ZP.1 ZP.2 : ℚ) * Φ c3 ZP ≤
        ((errors6977 * bjhMix ![c0, c1, c2, c3, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3, c4pt] : ℕ) : ℚ) / 13824 := by
    have hrew : ∑ ZP ∈ Surfaces.attach, (wZ ZP.1 ZP.2 : ℚ) * Φ c3 ZP =
        (errors6977 : ℚ) * (∑ ZP ∈ Surfaces.attach, (wZ ZP.1 ZP.2 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4B]) (cylinder ZP.1) {2, 3, 4}) +
        (incidenceGap6977 : ℚ) * (∑ ZP ∈ Surfaces.attach, (wZ ZP.1 ZP.2 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4pt]) (cylinder ZP.1) {2, 3, 4}) := by
      dsimp only [Φ]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have h1 := hBKK_sum c3 c4B hc3 hch_c4B Surfaces.attach
    have h2 := hBKK_sum c3 c4pt hc3 hch_c4pt Surfaces.attach
    calc _ ≤ (errors6977 : ℚ) * ((bjhMix ![c0, c1, c2, c3, c4B] : ℚ) / 13824) +
              (incidenceGap6977 : ℚ) * ((bjhMix ![c0, c1, c2, c3, c4pt] : ℚ) / 13824) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      _ = _ := by simp only [Nat.cast_add, Nat.cast_mul]; ring
  have hMain_eq : (∑ T ∈ MainTriples, (hit T.2.2).card) = ∑ ZP ∈ Surfaces.attach, mainSumOf ZP := by
    unfold MainTriples AllTriples mainSumOf
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ZP _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    conv_rhs => rw [Finset.sum_filter]
  have hS0_per (ZP : {x // x ∈ Surfaces}) (ht0 : tag ZP.1 ZP.2 = 0) (c3_out : BJHCap) (a : ℕ) (ha : 1 ≤ a)
      (hscale : a * c3_nk.1 ≤ c3_out.1 ∧ a * c3_nk.2.1 ≤ c3_out.2.1 ∧ a * c3_nk.2.2 ≤ c3_out.2.2) :
      ((a * l₁ * lZ : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) ≤
        (wZ ZP.1 ZP.2 : ℚ) * Φ c3_out ZP := by
    have hc3eq : c3Of ZP = c3_nk := by dsimp only [c3Of]; rw [if_pos ht0]
    rcases hZcases ZP.1 ZP.2 with ⟨_, _, hw0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · have hfibB := hfiber_pow_bound c3_out c4B ZP a ha (hc3eq.symm ▸ hscale); dsimp only at hfibB
      have hfibP := hfiber_pow_bound c3_out c4pt ZP a ha (hc3eq.symm ▸ hscale); dsimp only at hfibP
      have hle : ((a * lZ : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) ≤ Φ c3_out ZP := by
        unfold mainSumOf; rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
        calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                  ((a * wCurve ZP C : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * ((hit C).card : ℚ)) := by
              refine Finset.sum_congr rfl fun S _ => ?_; rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun C hC => ?_
              have hM := (Finset.mem_filter.mp hC).2
              have hvZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) lZ := by
                rcases hM with ⟨_, h⟩ | h | ⟨h, _⟩
                · exact h
                · exact absurd (ht0.symm.trans h) (by decide)
                · exact absurd (ht0.symm.trans h) (by decide)
              simp only [wCurve, ht0, ↓reduceIte, hvZ]
          _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                ((a * wCurve ZP C : ℕ) : ℚ) *
                  ((errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) C {4} +
                   (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) C {4}) := by
              refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
              have hCf := Finset.mem_filter.mp hC
              have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ MainTriples :=
                Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩, hCf.2⟩
              exact mul_le_mul_of_nonneg_left (hMain_bvp _ hT c3_out) (Nat.cast_nonneg _)
          _ = (errors6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                ((a * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) C {4}) +
              (incidenceGap6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                ((a * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) C {4}) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (errors6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                ((a * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) C {4}) +
              (incidenceGap6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                ((a * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) C {4}) := by
              refine add_le_add ?_ ?_ <;> refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_) (Nat.cast_nonneg _)
              · have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                  Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
              · have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                  Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
          _ ≤ Φ c3_out ZP := add_le_add (mul_le_mul_of_nonneg_left hfibB (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hfibP (Nat.cast_nonneg _))
      rw [hw0, show ((a * l₁ * lZ : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) =
        (l₁ : ℚ) * (((a * lZ : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ))) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    · exact absurd (ht0.symm.trans h1) (by decide)
    · exact absurd (ht0.symm.trans h2) (by decide)
  have hS2_per (ZP : {x // x ∈ Surfaces}) (ht2 : tag ZP.1 ZP.2 = 2) (hl2 : 2 ≤ l₁) (c3_out : BJHCap) (b : ℕ) (hb : 1 ≤ b)
      (hscale : b * c1.1 ≤ c3_out.1 ∧ b * c1.2.1 ≤ c3_out.2.1 ∧ b * c1.2.2 ≤ c3_out.2.2) :
      ((b * (l₁ - 1) : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) ≤
        (wZ ZP.1 ZP.2 : ℚ) * Φ c3_out ZP := by
    have hc3eq : c3Of ZP = c1 := by dsimp only [c3Of]; rw [if_neg (by rw [ht2]; decide), if_neg (by rw [ht2]; decide)]
    rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hwlt, _, _⟩
    · exact absurd (ht2.symm.trans h0) (by decide)
    · exact absurd (ht2.symm.trans h1) (by decide)
    · have hfibB := hfiber_pow_bound c3_out c4B ZP b hb (hc3eq.symm ▸ hscale); dsimp only at hfibB
      have hfibP := hfiber_pow_bound c3_out c4pt ZP b hb (hc3eq.symm ▸ hscale); dsimp only at hfibP
      have hle : ((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) ≤ Φ c3_out ZP := by
        unfold mainSumOf; rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
        calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                  ((b * wCurve ZP C : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * ((hit C).card : ℚ)) := by
              refine Finset.sum_congr rfl fun S _ => ?_; rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun C hC => ?_
              have hM := (Finset.mem_filter.mp hC).2
              have hv1 : VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ := by
                rcases hM with ⟨h, _⟩ | h | ⟨_, h⟩
                · exact absurd (ht2.symm.trans h) (by decide)
                · exact absurd (ht2.symm.trans h) (by decide)
                · exact h
              simp only [wCurve, ht2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hv1]
          _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                ((b * wCurve ZP C : ℕ) : ℚ) *
                  ((errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) C {4} +
                   (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) C {4}) := by
              refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
              have hCf := Finset.mem_filter.mp hC
              have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ MainTriples :=
                Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩, hCf.2⟩
              exact mul_le_mul_of_nonneg_left (hMain_bvp _ hT c3_out) (Nat.cast_nonneg _)
          _ = (errors6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                ((b * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) C {4}) +
              (incidenceGap6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                ((b * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) C {4}) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (errors6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                ((b * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4B]) C {4}) +
              (incidenceGap6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                ((b * wCurve ZP C : ℕ) : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_out, c4pt]) C {4}) := by
              refine add_le_add ?_ ?_ <;> refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_) (Nat.cast_nonneg _)
              · have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                  Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
              · have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                  Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
          _ ≤ Φ c3_out ZP := add_le_add (mul_le_mul_of_nonneg_left hfibB (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hfibP (Nat.cast_nonneg _))
      have hw_ge : l₁ - 1 ≤ wZ ZP.1 ZP.2 * (l₁ - wZ ZP.1 ZP.2) := by
        have hw1 := hwZ1 ZP.1 ZP.2; set x := wZ ZP.1 ZP.2; set y := l₁ - x
        have hy1 : 1 ≤ y := by omega
        have h1 : x - 1 ≤ (x - 1) * y := Nat.le_mul_of_pos_right _ hy1
        have h2 : (x - 1) * y + y = x * y := by rw [show (x - 1) * y + y = (x - 1 + 1) * y by ring, Nat.sub_add_cancel hw1]
        omega
      have hmul_le : ((b * (l₁ - 1) : ℕ) : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) * ((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) := by
        have : b * (l₁ - 1) ≤ wZ ZP.1 ZP.2 * (b * (l₁ - wZ ZP.1 ZP.2)) := by
          rw [show wZ ZP.1 ZP.2 * (b * (l₁ - wZ ZP.1 ZP.2)) = b * (wZ ZP.1 ZP.2 * (l₁ - wZ ZP.1 ZP.2)) by ring]
          exact Nat.mul_le_mul_left b hw_ge
        exact_mod_cast this
      calc ((b * (l₁ - 1) : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ))
          ≤ (wZ ZP.1 ZP.2 : ℚ) * ((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) :=
            mul_le_mul_of_nonneg_right hmul_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = (wZ ZP.1 ZP.2 : ℚ) * (((b * (l₁ - wZ ZP.1 ZP.2) : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  -- Helper: from `d * gap * S ≤ (ERR*mix(c3, c4B) + GAP*mix(c3, c4pt)) / 13824`, conclude `S ≤ bvpTerm c0 c1 c2 c3 c4B d`!
  have hbvp_finish (c3 : BJHCap) (d S : ℕ) (hd : 0 < d)
      (hQ : (d : ℚ) * ((incidenceGap6977 : ℚ) * (S : ℚ)) ≤
        ((errors6977 * bjhMix ![c0, c1, c2, c3, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3, c4pt] : ℕ) : ℚ) / 13824) :
      S ≤ bvpTerm c0 c1 c2 c3 c4B d := by
    have hdg : 0 < d * incidenceGap6977 := Nat.mul_pos hd (by norm_num [incidenceGap6977])
    have hdiv : (S : ℚ) ≤
        ((errors6977 * bjhMix ![c0, c1, c2, c3, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3, c4pt] : ℕ) : ℚ) /
          ((13824 * d * incidenceGap6977 : ℕ) : ℚ) := by
      rw [show ((13824 * d * incidenceGap6977 : ℕ) : ℚ) = 13824 * ((d * incidenceGap6977 : ℕ) : ℚ) by push_cast; ring, ← div_div]
      refine (le_div_iff₀' (Nat.cast_pos.mpr hdg)).mpr ?_
      simpa only [Nat.cast_mul, mul_assoc] using hQ
    have hq_nat : (S : ℚ) ≤ (bvpTerm c0 c1 c2 c3 c4B d : ℚ) := by
      unfold bvpTerm; rw [bjhMixFast_eq, bjhMixFast_eq]
      exact hdiv.trans (div_le_cdivNat_q (by positivity))
    exact_mod_cast hq_nat
  have hS1_per (ZP : {x // x ∈ Surfaces}) (ht1 : tag ZP.1 ZP.2 = 1) :
      (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) ≤ Φ c1 ZP + (wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP := by
    have hc3eq : c3Of ZP = bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p) := by
      dsimp only [c3Of]; rw [if_neg (by rw [ht1]; decide), if_pos ht1]
    have hfibB := hfiber_bound c4B ZP; dsimp only at hfibB; rw [hc3eq] at hfibB
    have hfibP := hfiber_bound c4pt ZP; dsimp only at hfibP; rw [hc3eq] at hfibP
    have hle1 : (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) ≤ Φ (bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p)) ZP := by
      unfold mainSumOf; rw [Nat.cast_sum, Finset.mul_sum]
      calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
                (wCurve ZP C : ℚ) * ((incidenceGap6977 : ℚ) * ((hit C).card : ℚ)) := by
            refine Finset.sum_congr rfl fun S _ => ?_; rw [Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun C _ => by simp only [wCurve, ht1, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, Nat.cast_one, one_mul]
        _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
              (wCurve ZP C : ℚ) *
                ((errors6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p), c4B]) C {4} +
                 (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p), c4pt]) C {4}) := by
            refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
            have hCf := Finset.mem_filter.mp hC
            have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ MainTriples :=
              Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩, hCf.2⟩
            exact mul_le_mul_of_nonneg_left (hMain_bvp _ hT _) (Nat.cast_nonneg _)
        _ = (errors6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
              (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p), c4B]) C {4}) +
            (incidenceGap6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => IsMain ZP C),
              (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p), c4pt]) C {4}) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (errors6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
              (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p), c4B]) C {4}) +
            (incidenceGap6977 : ℚ) * (∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
              (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, bjhAdd c1 (bjhScale (wZ ZP.1 ZP.2) c3p), c4pt]) C {4}) := by
            refine add_le_add ?_ ?_ <;> refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_) (Nat.cast_nonneg _)
            · have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
              exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
            · have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
              exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _ (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hfibB (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hfibP (Nat.cast_nonneg _))
    have hZf := Finset.mem_filter.mp ZP.2; have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
    obtain ⟨hZdim, hcZ, _⟩ := hAlg_pair ZP.1 hZmin
    have haddB := mixedDegree6_add_scale_slot3 ![c0, c1, c2, c1, c4B]
      (fun i => by fin_cases i; exact hch_c0; exact hch_c1; exact hch_c2; exact hch_c1; exact hch_c4B)
      hc2_pos c1 c3p hch_c1 hch_c3p (wZ ZP.1 ZP.2) (hwZ1 ZP.1 ZP.2) (cylinder ZP.1) hZdim.le
    have haddP := mixedDegree6_add_scale_slot3 ![c0, c1, c2, c1, c4pt]
      (fun i => by fin_cases i; exact hch_c0; exact hch_c1; exact hch_c2; exact hch_c1; exact hch_c4pt)
      hc2_pos c1 c3p hch_c1 hch_c3p (wZ ZP.1 ZP.2) (hwZ1 ZP.1 ZP.2) (cylinder ZP.1) hZdim.le
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at haddB haddP
    refine hle1.trans (le_of_eq ?_)
    dsimp only [Φ]; rw [haddB, haddP]; ring
  have hMain_bound_std :
      (∑ T ∈ MainTriples, (hit T.2.2).card) ≤
        mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ +
        (if includeInv then bvpTerm c0 c1 c2 c3p c4B 1 else 0) := by
    rw [hMain_eq]
    by_cases hinc : includeInv = true
    · obtain ⟨hc3_eq, _⟩ := hinv_spec hinc
      have hc3_c1 : c3_nk = c1 := hc3_eq
      simp only [hinc, ↓reduceIte]
      by_cases hl2 : 2 ≤ l₁
      · set d_min := min (l₁ * lZ) (l₁ - 1)
        have hd_pos : 0 < d_min := lt_min (Nat.mul_pos hl₁ hlZ) (by omega)
        have hd_le_l1 : d_min ≤ l₁ := (min_le_right _ _).trans (by omega)
        have htotQ : (d_min : ℚ) * ((incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ)) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) / 13824 +
            (d_min : ℚ) * (((errors6977 * bjhMix ![c0, c1, c2, c3p, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3p, c4pt] : ℕ) : ℚ) / 13824) := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          have hpt (ZP : {x // x ∈ Surfaces}) (_ : ZP ∈ Surfaces.attach) :
              (d_min : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) ≤
                (wZ ZP.1 ZP.2 : ℚ) * Φ c1 ZP + (d_min : ℚ) * ((wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP) := by
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht1, _, hlv, _⟩ | ⟨ht2, _⟩
            · have h0 := hS0_per ZP ht0 c1 1 le_rfl (by rw [hc3_c1]; exact ⟨by omega, by omega, by omega⟩)
              have hdle : (d_min : ℚ) ≤ ((1 * l₁ * lZ : ℕ) : ℚ) := by exact_mod_cast (by rw [one_mul]; exact min_le_left _ _ : d_min ≤ 1 * l₁ * lZ)
              have hnn2 : 0 ≤ (d_min : ℚ) * ((wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hΦ_nn c3p ZP))
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            · have h1 := hS1_per ZP ht1
              have hdw : (d_min : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) := by exact_mod_cast (hd_le_l1.trans hlv)
              have hnn1 := hΦ_nn c1 ZP
              nlinarith [show (0 : ℚ) ≤ (d_min : ℚ) from Nat.cast_nonneg _]
            · have h2 := hS2_per ZP ht2 hl2 c1 1 le_rfl ⟨by omega, by omega, by omega⟩
              have hdle : (d_min : ℚ) ≤ ((1 * (l₁ - 1) : ℕ) : ℚ) := by exact_mod_cast (by rw [one_mul]; exact min_le_right _ _ : d_min ≤ 1 * (l₁ - 1))
              have hnn2 : 0 ≤ (d_min : ℚ) * ((wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hΦ_nn c3p ZP))
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have hsum := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib] at hsum
          have hfac : (∑ x ∈ Surfaces.attach, (d_min : ℚ) * ((wZ x.1 x.2 : ℚ) * Φ c3p x)) =
              (d_min : ℚ) * ∑ x ∈ Surfaces.attach, (wZ x.1 x.2 : ℚ) * Φ c3p x := (Finset.mul_sum ..).symm
          rw [hfac] at hsum
          have hb1 := hΦ_BKK c1 hch_c1
          have hbp := hΦ_BKK c3p hch_c3p
          exact hsum.trans (add_le_add hb1 (mul_le_mul_of_nonneg_left hbp (Nat.cast_nonneg _)))
        have hdq : (0 : ℚ) < (d_min : ℚ) := Nat.cast_pos.mpr hd_pos
        have hgq : (0 : ℚ) < (incidenceGap6977 : ℚ) := by norm_num [incidenceGap6977]
        have hdiv : ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) /
              ((13824 * d_min * incidenceGap6977 : ℕ) : ℚ) +
            ((errors6977 * bjhMix ![c0, c1, c2, c3p, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3p, c4pt] : ℕ) : ℚ) /
              ((13824 * 1 * incidenceGap6977 : ℕ) : ℚ) := by
          have h1 := (le_div_iff₀' (mul_pos hdq hgq)).mpr (by simpa only [mul_assoc] using htotQ)
          rw [add_div] at h1
          refine h1.trans (le_of_eq ?_)
          have hne_d : (d_min : ℚ) ≠ 0 := hdq.ne'; have hne_g : (incidenceGap6977 : ℚ) ≠ 0 := hgq.ne'
          push_cast; field_simp [hne_d, hne_g]
        have hq_nat : ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((bvpTerm c0 c1 c2 c1 c4B d_min + bvpTerm c0 c1 c2 c3p c4B 1 : ℕ) : ℚ) := by
          rw [Nat.cast_add]; unfold bvpTerm; rw [bjhMixFast_eq, bjhMixFast_eq, bjhMixFast_eq, bjhMixFast_eq]
          exact hdiv.trans (add_le_add (div_le_cdivNat_q (by positivity)) (div_le_cdivNat_q (by positivity)))
        have hnat : (∑ ZP ∈ Surfaces.attach, mainSumOf ZP) ≤ bvpTerm c0 c1 c2 c1 c4B d_min + bvpTerm c0 c1 c2 c3p c4B 1 := by
          exact_mod_cast hq_nat
        have hms : mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ = bvpTerm c0 c1 c2 c1 c4B d_min := by
          unfold mainSharedCostBvp; rw [if_neg (by omega), hc3_c1]; simp [d_min]
        rwa [hms]
      · have hl1_eq : l₁ = 1 := by omega
        have htotQ : (incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) / 13824 +
            ((errors6977 * bjhMix ![c0, c1, c2, c3p, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3p, c4pt] : ℕ) : ℚ) / 13824 := by
          rw [Nat.cast_sum, Finset.mul_sum]
          have hpt (ZP : {x // x ∈ Surfaces}) (_ : ZP ∈ Surfaces.attach) :
              (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) * Φ c1 ZP + (wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP := by
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht1, _, _, _⟩ | ⟨_, _, hwlt, _⟩
            · have h0 := hS0_per ZP ht0 c1 1 le_rfl (by rw [hc3_c1]; exact ⟨by omega, by omega, by omega⟩)
              have hge1 : (1 : ℚ) ≤ ((1 * l₁ * lZ : ℕ) : ℚ) := by exact_mod_cast (by nlinarith : 1 ≤ 1 * l₁ * lZ)
              have hnn2 : 0 ≤ (wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP := mul_nonneg (Nat.cast_nonneg _) (hΦ_nn c3p ZP)
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            · have h1 := hS1_per ZP ht1
              have hw1 : (1 : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) := by exact_mod_cast (hwZ1 ZP.1 ZP.2)
              have hnn1 := hΦ_nn c1 ZP
              nlinarith
            · have := hwZ1 ZP.1 ZP.2; omega
          have hsum := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib] at hsum
          exact hsum.trans (add_le_add (hΦ_BKK c1 hch_c1) (hΦ_BKK c3p hch_c3p))
        have hlZ_eq : lZ = 1 := (hinv_spec hinc).2.2 hl1_eq
        have hms : mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ = bvpTerm c0 c1 c2 c1 c4B 1 := by
          unfold mainSharedCostBvp; rw [if_pos (by omega), hc3_c1, hl1_eq, hlZ_eq]
        rw [hms]
        have hgq : (0 : ℚ) < (incidenceGap6977 : ℚ) := by norm_num [incidenceGap6977]
        have hdiv : ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) /
              ((13824 * 1 * incidenceGap6977 : ℕ) : ℚ) +
            ((errors6977 * bjhMix ![c0, c1, c2, c3p, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3p, c4pt] : ℕ) : ℚ) /
              ((13824 * 1 * incidenceGap6977 : ℕ) : ℚ) := by
          have h1 := (le_div_iff₀' hgq).mpr htotQ
          rw [add_div] at h1
          refine h1.trans (le_of_eq ?_)
          have hne_g : (incidenceGap6977 : ℚ) ≠ 0 := hgq.ne'
          push_cast; field_simp [hne_g]
        have hq_nat : ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((bvpTerm c0 c1 c2 c1 c4B 1 + bvpTerm c0 c1 c2 c3p c4B 1 : ℕ) : ℚ) := by
          rw [Nat.cast_add]; unfold bvpTerm; rw [bjhMixFast_eq, bjhMixFast_eq, bjhMixFast_eq, bjhMixFast_eq]
          exact hdiv.trans (add_le_add (div_le_cdivNat_q (by positivity)) (div_le_cdivNat_q (by positivity)))
        exact_mod_cast hq_nat
    · simp only [hinc, ↓reduceIte, add_zero]
      have hno1 (ZP : {x // x ∈ Surfaces}) : tag ZP.1 ZP.2 ≠ 1 := fun ht1 => by
        rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨_, hinc', _⟩ | ⟨h2, _⟩
        · exact absurd (ht1.symm.trans h0) (by decide)
        · exact hinc hinc'
        · exact absurd (ht1.symm.trans h2) (by decide)
      by_cases hl1_le : l₁ ≤ 1
      · have hno2 (ZP : {x // x ∈ Surfaces}) : tag ZP.1 ZP.2 ≠ 2 := fun ht2 => by
          rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hwlt, _⟩
          · exact absurd (ht2.symm.trans h0) (by decide)
          · exact absurd (ht2.symm.trans h1) (by decide)
          · have := hwZ1 ZP.1 ZP.2; omega
        have htotQ : ((l₁ * lZ : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ)) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c3_nk, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3_nk, c4pt] : ℕ) : ℚ) / 13824 := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hΦ_BKK c3_nk hc3_ch)
          have ht0 : tag ZP.1 ZP.2 = 0 := by
            rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
            · exact h0
            · exact (hno1 ZP h1).elim
            · exact (hno2 ZP h2).elim
          simpa only [one_mul] using hS0_per ZP ht0 c3_nk 1 le_rfl ⟨by omega, by omega, by omega⟩
        have hms : mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ = bvpTerm c0 c1 c2 c3_nk c4B (l₁ * lZ) := by
          unfold mainSharedCostBvp; rw [if_pos hl1_le]
        rw [hms]; exact hbvp_finish c3_nk (l₁ * lZ) _ (Nat.mul_pos (by omega) (by omega)) htotQ
      · have hl2 : 2 ≤ l₁ := by omega
        by_cases hc3_eq : c3_nk = c1
        · set d_min := min (l₁ * lZ) (l₁ - 1)
          have htotQ : (d_min : ℚ) * ((incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ)) ≤
              ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) / 13824 := by
            rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
            refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hΦ_BKK c1 hch_c1)
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht1, _⟩ | ⟨ht2, _⟩
            · have h0 := hS0_per ZP ht0 c1 1 le_rfl (by rw [hc3_eq]; exact ⟨by omega, by omega, by omega⟩)
              have hdle : (d_min : ℚ) ≤ ((1 * l₁ * lZ : ℕ) : ℚ) := by exact_mod_cast (by rw [one_mul]; exact min_le_left _ _ : d_min ≤ 1 * l₁ * lZ)
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            · exact (hno1 ZP ht1).elim
            · have h2 := hS2_per ZP ht2 hl2 c1 1 le_rfl ⟨by omega, by omega, by omega⟩
              have hdle : (d_min : ℚ) ≤ ((1 * (l₁ - 1) : ℕ) : ℚ) := by exact_mod_cast (by rw [one_mul]; exact min_le_right _ _ : d_min ≤ 1 * (l₁ - 1))
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have hms : mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ = bvpTerm c0 c1 c2 c1 c4B d_min := by
            unfold mainSharedCostBvp; rw [if_neg hl1_le, hc3_eq]; simp [d_min]
          rw [hms]; exact hbvp_finish c1 d_min _ (lt_min (Nat.mul_pos hl₁ hlZ) (by omega)) htotQ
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
          have htotQ : (d_min : ℚ) * ((incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ)) ≤
              ((errors6977 * bjhMix ![c0, c1, c2, c3s, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3s, c4pt] : ℕ) : ℚ) / 13824 := by
            rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
            refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hΦ_BKK c3s hch_c3s)
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht1, _⟩ | ⟨ht2, _⟩
            · have h0 := hS0_per ZP ht0 c3s a (by omega) hsc0
              have hdle : (d_min : ℚ) ≤ ((a * l₁ * lZ : ℕ) : ℚ) := by exact_mod_cast (min_le_left (a * l₁ * lZ) (b * (l₁ - 1)))
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            · exact (hno1 ZP ht1).elim
            · have h2 := hS2_per ZP ht2 hl2 c3s b hb_pos hsc2
              have hdle : (d_min : ℚ) ≤ ((b * (l₁ - 1) : ℕ) : ℚ) := by exact_mod_cast (min_le_right (a * l₁ * lZ) (b * (l₁ - 1)))
              nlinarith [show (0 : ℚ) ≤ (incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ) from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have hms : mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ = bvpTerm c0 c1 c2 c3s c4B d_min := by
            unfold mainSharedCostBvp; have hne_b : (c3_nk == c1) = false := beq_false_of_ne hc3_eq
            rw [if_neg hl1_le, hne_b]; rfl
          rw [hms]; exact hbvp_finish c3s d_min _ hd_pos htotQ
  have hMain_bound :
      (∑ T ∈ MainTriples, (hit T.2.2).card) ≤
        (if noS2 then bvpTerm c0 c1 c2 c3_nk c4B (l₁ * lZ) else mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ) +
        (if includeInv then bvpTerm c0 c1 c2 c3p c4B 1 else 0) := by
    by_cases hns : noS2 = true
    · obtain ⟨hlZ_inc, hvan_all⟩ := hnoS2 hns
      simp only [hns, ↓reduceIte]
      rw [hMain_eq]
      by_cases hinc : includeInv = true
      · simp only [hinc, ↓reduceIte]
        have hlZ1 : lZ = 1 := hlZ_inc hinc
        have hc3_c1 : c3_nk = c1 := (hinv_spec hinc).1
        rw [hlZ1, mul_one, hc3_c1]
        have htotQ : (l₁ : ℚ) * ((incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ)) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) / 13824 +
            (l₁ : ℚ) * (((errors6977 * bjhMix ![c0, c1, c2, c3p, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3p, c4pt] : ℕ) : ℚ) / 13824) := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          have hpt (ZP : {x // x ∈ Surfaces}) (_ : ZP ∈ Surfaces.attach) :
              (l₁ : ℚ) * ((incidenceGap6977 : ℚ) * (mainSumOf ZP : ℚ)) ≤
                (wZ ZP.1 ZP.2 : ℚ) * Φ c1 ZP + (l₁ : ℚ) * ((wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP) := by
            rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨ht1, _, hlv, _⟩ | ⟨_, hns_f, _⟩
            · have h0 := hS0_per ZP ht0 c1 1 le_rfl (by rw [hc3_c1]; exact ⟨by omega, by omega, by omega⟩)
              rw [hlZ1, one_mul, mul_one] at h0
              have hnn2 : 0 ≤ (l₁ : ℚ) * ((wZ ZP.1 ZP.2 : ℚ) * Φ c3p ZP) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hΦ_nn c3p ZP))
              linarith
            · have h1 := hS1_per ZP ht1
              have hdw : (l₁ : ℚ) ≤ (wZ ZP.1 ZP.2 : ℚ) := by exact_mod_cast hlv
              have hnn1 := hΦ_nn c1 ZP
              nlinarith [show (0 : ℚ) ≤ (l₁ : ℚ) from Nat.cast_nonneg _]
            · exact absurd (hns.symm.trans hns_f) (by decide)
          have hsum := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib] at hsum
          have hfac : (∑ x ∈ Surfaces.attach, (l₁ : ℚ) * ((wZ x.1 x.2 : ℚ) * Φ c3p x)) =
              (l₁ : ℚ) * ∑ x ∈ Surfaces.attach, (wZ x.1 x.2 : ℚ) * Φ c3p x := (Finset.mul_sum ..).symm
          rw [hfac] at hsum
          have hb1 := hΦ_BKK c1 hch_c1; have hbp := hΦ_BKK c3p hch_c3p
          exact hsum.trans (add_le_add hb1 (mul_le_mul_of_nonneg_left hbp (Nat.cast_nonneg _)))
        have hlq : (0 : ℚ) < (l₁ : ℚ) := Nat.cast_pos.mpr (by omega)
        have hgq : (0 : ℚ) < (incidenceGap6977 : ℚ) := by norm_num [incidenceGap6977]
        have hdiv : ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c1, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c1, c4pt] : ℕ) : ℚ) /
              ((13824 * l₁ * incidenceGap6977 : ℕ) : ℚ) +
            ((errors6977 * bjhMix ![c0, c1, c2, c3p, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3p, c4pt] : ℕ) : ℚ) /
              ((13824 * 1 * incidenceGap6977 : ℕ) : ℚ) := by
          have h1 := (le_div_iff₀' (mul_pos hlq hgq)).mpr (by simpa only [mul_assoc] using htotQ)
          rw [add_div] at h1
          refine h1.trans (le_of_eq ?_)
          have hne_l : (l₁ : ℚ) ≠ 0 := hlq.ne'; have hne_g : (incidenceGap6977 : ℚ) ≠ 0 := hgq.ne'
          push_cast; field_simp [hne_l, hne_g]
        have hq_nat : ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ) ≤
            ((bvpTerm c0 c1 c2 c1 c4B l₁ + bvpTerm c0 c1 c2 c3p c4B 1 : ℕ) : ℚ) := by
          rw [Nat.cast_add]; unfold bvpTerm; rw [bjhMixFast_eq, bjhMixFast_eq, bjhMixFast_eq, bjhMixFast_eq]
          exact hdiv.trans (add_le_add (div_le_cdivNat_q (by positivity)) (div_le_cdivNat_q (by positivity)))
        exact_mod_cast hq_nat
      · simp only [hinc, ↓reduceIte, add_zero]
        have htotQ : ((l₁ * lZ : ℕ) : ℚ) * ((incidenceGap6977 : ℚ) * ((∑ ZP ∈ Surfaces.attach, mainSumOf ZP : ℕ) : ℚ)) ≤
            ((errors6977 * bjhMix ![c0, c1, c2, c3_nk, c4B] + incidenceGap6977 * bjhMix ![c0, c1, c2, c3_nk, c4pt] : ℕ) : ℚ) / 13824 := by
          rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun ZP _ => ?_).trans (hΦ_BKK c3_nk hc3_ch)
          rcases hZcases ZP.1 ZP.2 with ⟨ht0, _⟩ | ⟨_, hinc', _⟩ | ⟨_, hns_f, _⟩
          · simpa only [one_mul] using hS0_per ZP ht0 c3_nk 1 le_rfl ⟨by omega, by omega, by omega⟩
          · exact (hinc hinc').elim
          · exact absurd (hns.symm.trans hns_f) (by decide)
        exact hbvp_finish c3_nk (l₁ * lZ) _ (Nat.mul_pos (by omega) (by omega)) htotQ
    · simp only [hns, ↓reduceIte]; exact hMain_bound_std
  -- Zero1 bound (`tag = 2`, `¬ VanishesTo C Q₁ l₁`): `c3 = c1`, `c4 = c1`, `wZ * wCurve * (l₁ - mC) ≥ max 1 (l₁ - 2)`!
  have hZero1_bound_std :
      (∑ T ∈ Zero1Triples, (hit T.2.2).card) ≤
        if 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0 := by
    by_cases hl2 : 2 ≤ l₁
    · simp only [hl2, ↓reduceIte]
      have hsumQ : ((max 1 (l₁ - 2) : ℕ) : ℚ) * ((∑ T ∈ Zero1Triples, (hit T.2.2).card : ℕ) : ℚ) ≤
          (bjhMix ![c0, c1, c2, c1, c1] : ℚ) / 13824 := by
        have hrew : (∑ T ∈ Zero1Triples, (hit T.2.2).card) =
            ∑ ZP ∈ Surfaces.attach.filter (fun ZP => tag ZP.1 ZP.2 = 2),
              ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hit C).card := by
          unfold Zero1Triples AllTriples
          rw [Finset.sum_filter, Finset.sum_sigma]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ZP _ => ?_
          by_cases ht2 : tag ZP.1 ZP.2 = 2
          · simp only [ht2, ↓reduceIte, and_true]; rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun S _ => by conv_rhs => rw [Finset.sum_filter]
          · simp [ht2]
        rw [hrew, Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun ZP hZP => ?_).trans (hBKK_sum c1 c1 hch_c1 hch_c1 _)
        have ht2 : tag ZP.1 ZP.2 = 2 := (Finset.mem_filter.mp hZP).2
        have hc3eq : c3Of ZP = c1 := by
          dsimp only [c3Of]; rw [if_neg (by rw [ht2]; decide), if_neg (by rw [ht2]; decide)]
        have hfib := hfiber_bound c1 ZP; dsimp only at hfib; rw [hc3eq] at hfib
        rcases hZcases ZP.1 ZP.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hns_f, hwlt, hZvan, _⟩
        · exact absurd (ht2.symm.trans h0) (by decide)
        · exact absurd (ht2.symm.trans h1) (by decide)
        · have hw1 : 1 ≤ wZ ZP.1 ZP.2 := hwZ1 ZP.1 ZP.2
          rw [Nat.cast_sum, Finset.mul_sum]
          calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                    ((max 1 (l₁ - 2) : ℕ) : ℚ) * ((hit C).card : ℚ) := by
                  refine Finset.sum_congr rfl fun S _ => by rw [Nat.cast_sum, Finset.mul_sum]
            _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                  (wZ ZP.1 ZP.2 : ℚ) * ((wCurve ZP C : ℚ) *
                    (((l₁ - minOrd C (oldEmbedding (toGeneric Q₁)) l₁ : ℕ) : ℚ) * ((hit C).card : ℚ))) := by
                  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
                  have hCf := Finset.mem_filter.mp hC
                  have hnv1 : ¬ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ := fun hv => hCf.2 (Or.inr (Or.inr ⟨ht2, hv⟩))
                  have hwC_eq : wCurve ZP C = max 1 (minOrd C (oldEmbedding (toGeneric Q₁)) l₁ - wZ ZP.1 ZP.2) := by
                    simp only [wCurve, ht2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hnv1]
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
                  rw [hwC_eq, ← mul_assoc, ← mul_assoc]
                  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                  have hq : ((max 1 (l₁ - 2) : ℕ) : ℚ) ≤ ((wZ ZP.1 ZP.2 * max 1 (mC - wZ ZP.1 ZP.2) * (l₁ - mC) : ℕ) : ℚ) := by
                    exact_mod_cast (by rw [mul_assoc]; exact hprod_ge)
                  simpa only [Nat.cast_mul] using hq
            _ ≤ (wZ ZP.1 ZP.2 : ℚ) * ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                  (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c1, c1]) C {4} := by
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S hS => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun C hC => ?_
                  have hCf := Finset.mem_filter.mp hC
                  have hnv1 : ¬ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ := fun hv => hCf.2 (Or.inr (Or.inr ⟨ht2, hv⟩))
                  have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                    Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩
                  have hz := hZero_of_not_van _ hT c1 c1 Q₁ l₁ hQ₁_allowed
                    (fun γ hγ => by simpa only [hns_f, Bool.false_eq_true, ↓reduceIte] using hQ₁ord γ (Finset.mem_filter.mp hγ).1) hnv1
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            _ ≤ (wZ ZP.1 ZP.2 : ℚ) * ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                  (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c1, c1]) C {4} := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_) (Nat.cast_nonneg _)
                  have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                    Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                  exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _
                    (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
            _ ≤ (wZ ZP.1 ZP.2 : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c1, c1]) (cylinder ZP.1) {2, 3, 4} :=
                  mul_le_mul_of_nonneg_left hfib (Nat.cast_nonneg _)
      have hdiv : ((∑ T ∈ Zero1Triples, (hit T.2.2).card : ℕ) : ℚ) ≤
          (bjhMix ![c0, c1, c2, c1, c1] : ℚ) / ((13824 * max 1 (l₁ - 2) : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((max 1 (l₁ - 2) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        rw [show ((13824 * max 1 (l₁ - 2) : ℕ) : ℚ) = 13824 * ((max 1 (l₁ - 2) : ℕ) : ℚ) by push_cast; ring, ← div_div]
        exact (le_div_iff₀' hpos).mpr hsumQ
      have hq_nat : ((∑ T ∈ Zero1Triples, (hit T.2.2).card : ℕ) : ℚ) ≤
          (cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) : ℚ) := by
        rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
      exact_mod_cast hq_nat
    · simp only [hl2, ↓reduceIte]
      have hemp : Zero1Triples = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro T _ h
        rcases hZcases T.1.1 T.1.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, hwlt, _⟩
        · exact absurd (h.2.symm.trans h0) (by decide)
        · exact absurd (h.2.symm.trans h1) (by decide)
        · have := hwZ1 T.1.1 T.1.2; omega
      simp [hemp]
  have hZero1_bound :
      (∑ T ∈ Zero1Triples, (hit T.2.2).card) ≤
        if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0 := by
    by_cases hns : noS2 = true
    · obtain ⟨_, hvan_all⟩ := hnoS2 hns
      simp only [hns, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hemp : Zero1Triples = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro T _ h
        rcases hZcases T.1.1 T.1.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hns_f, _⟩
        · exact absurd (h.2.symm.trans h0) (by decide)
        · exact absurd (h.2.symm.trans h1) (by decide)
        · exact absurd (hns.symm.trans hns_f) (by decide)
      simp [hemp]
    · have hns_f : noS2 = false := Bool.eq_false_iff.mpr hns
      simp only [hns_f, Bool.not_false, Bool.true_and, decide_eq_true_eq]
      exact hZero1_bound_std
  -- Zero3 bound (`tag = 0`, `¬ VanishesTo C Q_Z lZ`): `wZ = l₁`, `wCurve * (lZ - mC) ≥ max 1 (lZ - 1)`!
  have hZero3_bound :
      (∑ T ∈ Zero3Triples, (hit T.2.2).card) ≤
        if hasS0 then cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) else 0 := by
    by_cases hs0 : hasS0 = true
    · simp only [hs0, ↓reduceIte]
      have hsumQ : ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ T ∈ Zero3Triples, (hit T.2.2).card : ℕ) : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3_nk, c3_nk] : ℚ) / 13824 := by
        have hrew : (∑ T ∈ Zero3Triples, (hit T.2.2).card) =
            ∑ ZP ∈ Surfaces.attach.filter (fun ZP => tag ZP.1 ZP.2 = 0),
              ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hit C).card := by
          unfold Zero3Triples AllTriples
          rw [Finset.sum_filter, Finset.sum_sigma]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ZP _ => ?_
          by_cases ht0 : tag ZP.1 ZP.2 = 0
          · simp only [ht0, ↓reduceIte, and_true]; rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun S _ => by conv_rhs => rw [Finset.sum_filter]
          · simp [ht0]
        rw [hrew, Nat.cast_sum, Finset.mul_sum]
        refine (Finset.sum_le_sum fun ZP hZP => ?_).trans (hBKK_sum c3_nk c3_nk hc3_ch hc3_ch _)
        have ht0 : tag ZP.1 ZP.2 = 0 := (Finset.mem_filter.mp hZP).2
        have hc3eq : c3Of ZP = c3_nk := by dsimp only [c3Of]; rw [if_pos ht0]
        rcases hZcases ZP.1 ZP.2 with ⟨_, _, hw0, Qrow, hQeq, hQb, hQj, hQord⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · have hfib := hfiber_bound c3_nk ZP; dsimp only at hfib; rw [hc3eq] at hfib
          have hQrow_all : ∀ m ∈ (oldEmbedding (toGeneric Qrow)).support, Allowed3 c3_nk m := fun m hm =>
            allowed3_mono (a := (c3_nk.1, c3_nk.2.1, 0)) (b := c3_nk) le_rfl le_rfl (Nat.zero_le _)
              (hrow_allowed Qrow c3_nk.1 c3_nk.2.1 hQb hQj m hm)
          have hle1 : ((max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hit C).card : ℕ) : ℚ) ≤
              mixedDegree6 (capFamily6 ![c0, c1, c2, c3_nk, c3_nk]) (cylinder ZP.1) {2, 3, 4} := by
            rw [Nat.cast_sum, Finset.mul_sum]
            calc _ = ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                      ((max 1 (lZ - 1) : ℕ) : ℚ) * ((hit C).card : ℚ) := by
                    refine Finset.sum_congr rfl fun S _ => by rw [Nat.cast_sum, Finset.mul_sum]
              _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                    (wCurve ZP C : ℚ) * (((lZ - minOrd C (oldEmbedding (toGeneric Qrow)) lZ : ℕ) : ℚ) * ((hit C).card : ℚ)) := by
                    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun C hC => ?_
                    have hCf := Finset.mem_filter.mp hC
                    have hnvZ : ¬ VanishesTo C (oldEmbedding (toGeneric Qrow)) lZ := fun hv => hCf.2 (Or.inl ⟨ht0, hQeq.symm ▸ hv⟩)
                    have hwC_eq : wCurve ZP C = max 1 (minOrd C (oldEmbedding (toGeneric Qrow)) lZ) := by
                      simp only [wCurve, ht0, ↓reduceIte, hQeq, hnvZ]
                    have hmo : minOrd C (oldEmbedding (toGeneric Qrow)) lZ = multiOrder (exists_minimal_proper_hasse_cut hnvZ).choose := by
                      dsimp only [minOrd]; rw [dif_neg hnvZ]
                    have hmlt : minOrd C (oldEmbedding (toGeneric Qrow)) lZ < lZ := by
                      rw [hmo]; exact (exists_minimal_proper_hasse_cut hnvZ).choose_spec.1
                    set mC := minOrd C (oldEmbedding (toGeneric Qrow)) lZ
                    have hprod_ge : max 1 (lZ - 1) ≤ max 1 mC * (lZ - mC) := by
                      by_cases hm0 : mC = 0
                      · rw [hm0, Nat.sub_zero, max_eq_left (Nat.zero_le 1), one_mul]; omega
                      · have hm1 : 1 ≤ mC := by omega
                        rw [max_eq_right hm1]
                        have h1 : mC - 1 ≤ (mC - 1) * (lZ - mC) := Nat.le_mul_of_pos_right _ (by omega)
                        have h2 : (mC - 1) * (lZ - mC) + (lZ - mC) = mC * (lZ - mC) := by
                          rw [show (mC - 1) * (lZ - mC) + (lZ - mC) = (mC - 1 + 1) * (lZ - mC) by ring, Nat.sub_add_cancel hm1]
                        omega
                    rw [hwC_eq, ← mul_assoc]
                    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                    have hq : ((max 1 (lZ - 1) : ℕ) : ℚ) ≤ ((max 1 mC * (lZ - mC) : ℕ) : ℚ) := by exact_mod_cast hprod_ge
                    simpa only [Nat.cast_mul] using hq
              _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C),
                    (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_nk, c3_nk]) C {4} := by
                    refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun C hC => ?_
                    have hCf := Finset.mem_filter.mp hC
                    have hnvZ : ¬ VanishesTo C (oldEmbedding (toGeneric Qrow)) lZ := fun hv =>
                      hCf.2 (Or.inl ⟨ht0, hQeq.symm ▸ hv⟩)
                    have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hCf.1⟩⟩
                    have hSf := Finset.mem_filter.mp hS
                    have hQord_C : ∀ γ ∈ hit C, OrderAt Qrow (extend (s γ)) lZ := fun γ hγ => by
                      have hγf := Finset.mem_filter.mp hγ
                      have hZM : ZP.1 ≤ markIdeal (extend (s γ)) := fun g hg => by
                        have h1' : oldEmbedding g ∈ C := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hCf.1).1).1.2)
                          ((le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hSf.1).1.2) (Ideal.mem_map_of_mem oldEmbedding hg))
                        have h0 : evalAlg5 (extend (s γ)) (oldEmbedding g) = 0 := hγf.2 h1'
                        rwa [evalAlg5_oldEmbedding_5d] at h0
                      exact hQord γ hγf.1 hZM
                    have hz := hZero_of_not_van _ hT c3_nk c3_nk Qrow lZ hQrow_all hQord_C hnvZ
                    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
              _ ≤ ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
                    (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3_nk, c3_nk]) C {4} := by
                    refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun C hC _ => ?_
                    have hT : (⟨ZP, ⟨S, C⟩⟩ : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) ∈ AllTriples :=
                      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hS, hC⟩⟩
                    exact mul_nonneg (Nat.cast_nonneg _) (mixedDegree6_nonneg _ (h0_of _) _ _
                      (by rw [Finset.card_singleton]; exact (hT_dim _ hT).2.le))
              _ ≤ _ := hfib
          rw [hw0, show ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hit C).card : ℕ) : ℚ) =
              (l₁ : ℚ) * (((max 1 (lZ - 1) : ℕ) : ℚ) * ((∑ S ∈ Graphs ZP.1, ∑ C ∈ (Curves ZP S).filter (fun C => ¬ IsMain ZP C), (hit C).card : ℕ) : ℚ)) by push_cast; ring]
          exact mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
        · exact absurd (ht0.symm.trans h1) (by decide)
        · exact absurd (ht0.symm.trans h2) (by decide)
      have hdiv : ((∑ T ∈ Zero3Triples, (hit T.2.2).card : ℕ) : ℚ) ≤
          (bjhMix ![c0, c1, c2, c3_nk, c3_nk] : ℚ) / ((13824 * l₁ * max 1 (lZ - 1) : ℕ) : ℚ) := by
        have hlq : (0 : ℚ) < ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
        rw [show ((13824 * l₁ * max 1 (lZ - 1) : ℕ) : ℚ) = 13824 * ((l₁ * max 1 (lZ - 1) : ℕ) : ℚ) by push_cast; ring, ← div_div]
        exact (le_div_iff₀' hlq).mpr hsumQ
      have hq_nat : ((∑ T ∈ Zero3Triples, (hit T.2.2).card : ℕ) : ℚ) ≤
          (cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) : ℚ) := by
        rw [bjhMixFast_eq]; exact hdiv.trans (div_le_cdivNat_q (by positivity))
      exact_mod_cast hq_nat
    · simp only [hs0, ↓reduceIte]
      have hemp : Zero3Triples = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro T _ h
        rcases hZcases T.1.1 T.1.2 with ⟨_, hs0', _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hs0 hs0'
        · exact absurd (h.2.symm.trans h1) (by decide)
        · exact absurd (h.2.symm.trans h2) (by decide)
      simp [hemp]
  -- Final assembly: `AllTriples ⊆ MainTriples ∪ Zero1Triples ∪ Zero3Triples`!
  have hall_sub : AllTriples ⊆ MainTriples ∪ Zero1Triples ∪ Zero3Triples := fun T hT => by
    by_cases hM : IsMain T.1 T.2.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hM⟩))
    · rcases hZcases T.1.1 T.1.2 with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hM, ht⟩)
      · exfalso; exact hM (Or.inr (Or.inl ht))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hM, ht⟩))
  have hsum_union_le : ∀ (A B : Finset (Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)),
      ∑ T ∈ A ∪ B, (hit T.2.2).card ≤ (∑ T ∈ A, (hit T.2.2).card) + ∑ T ∈ B, (hit T.2.2).card := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun T => (hit T.2.2).card); omega
  have hcard_le : Γ.card ≤
      (∑ T ∈ MainTriples, (hit T.2.2).card) +
      (∑ T ∈ Zero1Triples, (hit T.2.2).card) +
      (∑ T ∈ Zero3Triples, (hit T.2.2).card) := by
    calc Γ.card ≤ (AllTriples.biUnion fun T => hit T.2.2).card := Finset.card_le_card hcover_Γ
      _ ≤ ∑ T ∈ AllTriples, (hit T.2.2).card := Finset.card_biUnion_le
      _ ≤ ∑ T ∈ MainTriples ∪ Zero1Triples ∪ Zero3Triples, (hit T.2.2).card :=
          Finset.sum_le_sum_of_subset hall_sub
      _ ≤ (∑ T ∈ MainTriples ∪ Zero1Triples, (hit T.2.2).card) + ∑ T ∈ Zero3Triples, (hit T.2.2).card :=
          hsum_union_le _ _
      _ ≤ (∑ T ∈ MainTriples, (hit T.2.2).card) + (∑ T ∈ Zero1Triples, (hit T.2.2).card) +
          ∑ T ∈ Zero3Triples, (hit T.2.2).card := by
          have := hsum_union_le MainTriples Zero1Triples; omega
  exact hcard_le.trans (Nat.add_le_add (Nat.add_le_add hMain_bound hZero1_bound) hZero3_bound)

/-- **Unconditional Generalized 5D `bvpPoly` 4-Cut (`bkk_4cut_gen_5D_bvp`):**
    100% unconditional 5D BKK 4-cut for ANY irreducible `f : Row 4`, proper `Q₁`, per-`ZP` `g_of ZP`, and `(c3_nk, lZ)`! -/
theorem bkk_4cut_gen_5D_bvp {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : Irreducible f) (ht : 0 < (shape f).t)
    {p_f p_g : Shape} (hp_g : K1_13_7_1.Chamber p_g) (hpt_g : 1 ≤ p_g.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4) (hproper₁ : ¬ f ∣ Q₁)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (includeInv hasS0 noS2 : Bool)
    (hQ₁ord : ∀ γ ∈ Γ, OrderAt Q₁ (extend (s γ)) (if noS2 then 1 else l₁))
    (hprod_lt_p : p_f.b * q₁.b < K1.p)
    (c3_nk : BJHCap) (hc3_ch : Chamber3 c3_nk) (hc3_t0 : c3_nk.2.2 = 0)
    (hc3_pos : 1 ≤ c3_nk.1 ∧ 1 ≤ c3_nk.2.1)
    {lZ : ℕ} (hlZ : 1 ≤ lZ)
    (S_keep : Finset (Ideal GeoJets))
    (hinv_spec : includeInv = true → c3_nk = (q₁.b, q₁.j, 0) ∧ p_g = p_f ∧ (l₁ = 1 → lZ = 1))
    (hnoS2 : noS2 = true → (includeInv = true → lZ = 1) ∧
      ∀ (ZP : Ideal GeoJets) (hZ : ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset), ZP ∉ S_keep →
        (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
        (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime)
    (hnot_keep : ∀ γ ∈ Γ, ∀ ZP ∈ S_keep, ¬ (ZP ≤ markIdeal (extend (s γ))))
    (g_of : Ideal GeoJets → Row 4)
    (hg_box : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of ZP)) p_g ∧ toGeneric (g_of ZP) ∈ ZP ∧ toGeneric (separant (g_of ZP)) ∉ ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (g_of ZP) (extend (s γ)) = 0 ∧
        atJet (separant (g_of ZP)) (extend (s γ)) ≠ 0))
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁) →
      (hasS0 = true ∧ ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c3_nk.1 ∧ (shape Q_Z).j ≤ c3_nk.2.1 ∧ toGeneric Q_Z ∉ ZP ∧
        ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) ∨
      (includeInv = true ∧ g_of ZP = f ∧ ¬ Invariant f ZP)) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let bg' := max p_g.b (max (p_g.j + 1) 5)
    let jg' := max p_g.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bg' (jg' + 1), jg' + 1, 1)
    let c3p : BJHCap := (max (bf' - 1) 4, max (jf' - 2) 4, 0)
    let c4B : BJHCap := bjhLiftedCap p_g 133437
    Γ.card ≤
      (if noS2 then bvpTerm c0 c1 c2 c3_nk c4B (l₁ * lZ) else mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ) +
      (if includeInv then bvpTerm c0 c1 c2 c3p c4B 1 else 0) +
      (if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0) +
      (if hasS0 then cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) else 0) :=
  bkk_4cut_gen_5D_bvp_core hm f hp_g hpt_g hf_box hon Q₁ hq₁_pos hq₁_ch hQ₁_box hl₁
    includeInv hasS0 noS2 (Or.inl ⟨hf, ht, hproper₁⟩) hQ₁ord (fun _ => hprod_lt_p) c3_nk hc3_ch hc3_t0 hc3_pos hlZ
    S_keep hinv_spec hnoS2
    (fun γ hγ => by
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      have hpt_J : intersectionIdeal f Q₁ ≤ markIdeal (extend (s γ)) := by
        rw [intersectionIdeal, Ideal.span_le]; intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg'
        · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
        · rw [Set.mem_singleton_iff.mp hg']
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQ₁ord γ hγ) (by split_ifs <;> omega))
      obtain ⟨ZP, hZmin, hZM⟩ := Ideal.exists_minimalPrimes_le hpt_J
      exact ⟨ZP, Ideal.mem_minimalPrimesFinset.mpr hZmin, fun hk => hnot_keep γ hγ ZP hk hZM, hZM⟩)
    g_of hg_box hcut_bad

/-- **Existential-Cover Generalized 5D `bvpPoly` 4-Cut (`bkk_4cut_gen_5D_bvp_cov`):**
    Same as `bkk_4cut_gen_5D_bvp`, but takes existential `hcov_nk` instead of universal `hnot_keep`! -/
theorem bkk_4cut_gen_5D_bvp_cov {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : Irreducible f) (ht : 0 < (shape f).t)
    {p_f p_g : Shape} (hp_g : K1_13_7_1.Chamber p_g) (hpt_g : 1 ≤ p_g.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4) (hproper₁ : ¬ f ∣ Q₁)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (includeInv hasS0 noS2 : Bool)
    (hQ₁ord : ∀ γ ∈ Γ, OrderAt Q₁ (extend (s γ)) (if noS2 then 1 else l₁))
    (hprod_lt_p : includeInv = true → p_f.b * q₁.b < K1.p)
    (c3_nk : BJHCap) (hc3_ch : Chamber3 c3_nk) (hc3_t0 : c3_nk.2.2 = 0)
    (hc3_pos : 1 ≤ c3_nk.1 ∧ 1 ≤ c3_nk.2.1)
    {lZ : ℕ} (hlZ : 1 ≤ lZ)
    (S_keep : Finset (Ideal GeoJets))
    (hinv_spec : includeInv = true → c3_nk = (q₁.b, q₁.j, 0) ∧ p_g = p_f ∧ (l₁ = 1 → lZ = 1))
    (hnoS2 : noS2 = true → (includeInv = true → lZ = 1) ∧
      ∀ (ZP : Ideal GeoJets) (hZ : ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset), ZP ∉ S_keep →
        (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
        (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime)
    (hcov_nk : ∀ γ ∈ Γ, ∃ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep ∧ ZP ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_box : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of ZP)) p_g ∧ toGeneric (g_of ZP) ∈ ZP ∧ toGeneric (separant (g_of ZP)) ∉ ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (g_of ZP) (extend (s γ)) = 0 ∧
        atJet (separant (g_of ZP)) (extend (s γ)) ≠ 0))
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (noS2 = true ∨ VanishesTo ZP (toGeneric Q₁) l₁) →
      (hasS0 = true ∧ ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c3_nk.1 ∧ (shape Q_Z).j ≤ c3_nk.2.1 ∧ toGeneric Q_Z ∉ ZP ∧
        ∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) ∨
      (includeInv = true ∧ g_of ZP = f ∧ ¬ Invariant f ZP)) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let bg' := max p_g.b (max (p_g.j + 1) 5)
    let jg' := max p_g.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bg' (jg' + 1), jg' + 1, 1)
    let c3p : BJHCap := (max (bf' - 1) 4, max (jf' - 2) 4, 0)
    let c4B : BJHCap := bjhLiftedCap p_g 133437
    Γ.card ≤
      (if noS2 then bvpTerm c0 c1 c2 c3_nk c4B (l₁ * lZ) else mainSharedCostBvp c0 c1 c2 c3_nk c4B l₁ lZ) +
      (if includeInv then bvpTerm c0 c1 c2 c3p c4B 1 else 0) +
      (if !noS2 && 2 ≤ l₁ then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l₁ - 2)) else 0) +
      (if hasS0 then cdivNat (bjhMixFast c0 c1 c2 c3_nk c3_nk) (13824 * l₁ * max 1 (lZ - 1)) else 0) :=
  bkk_4cut_gen_5D_bvp_core hm f hp_g hpt_g hf_box hon Q₁ hq₁_pos hq₁_ch hQ₁_box hl₁
    includeInv hasS0 noS2 (Or.inl ⟨hf, ht, hproper₁⟩) hQ₁ord hprod_lt_p c3_nk hc3_ch hc3_t0 hc3_pos hlZ
    S_keep hinv_spec hnoS2 hcov_nk g_of hg_box hcut_bad

/-- Existential-cover swapped `bkk_4cut_gen_5D_bvp_swap_cov` (takes `hcov_nk` instead of `hnot_keep`). -/
theorem bkk_4cut_gen_5D_bvp_swap_cov {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf0 : f ≠ 0)
    {p_f : Shape} (hp_f : K1_13_7_1.Chamber p_f) (hpt_f : 1 ≤ p_f.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4) (hQ₁ : Irreducible Q₁) (hQ₁t : 0 < (shape Q₁).t) (hproper₁ : ¬ Q₁ ∣ f)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hQ₁on : ∀ γ ∈ Γ, atJet Q₁ (extend (s γ)) = 0)
    (hprod_lt_p : p_f.b * q₁.b < K1.p)
    {w_min : ℕ} (hw_min : 1 ≤ w_min)
    (S_keep : Finset (Ideal GeoJets))
    (hwZlen : ∀ (ZP : Ideal GeoJets) (hZ : ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset), ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      (w_min : ℕ∞) ≤ cycleLength (intersectionIdeal f Q₁) ZP (Ideal.mem_minimalPrimesFinset.mp hZ).isPrime)
    (hcov_nk : ∀ γ ∈ Γ, ∃ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep ∧ ZP ≤ markIdeal (extend (s γ)))
    (hsep : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      toGeneric (separant f) ∉ ZP ∧ ¬ Invariant f ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (separant f) (extend (s γ)) ≠ 0)) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bf' (jf' + 1), jf' + 1, 1)
    let c3p : BJHCap := (max (bf' - 1) 4, max (jf' - 2) 4, 0)
    let c4B : BJHCap := bjhLiftedCap p_f 133437
    Γ.card ≤ bvpTerm c0 c1 c2 c1 c4B w_min + bvpTerm c0 c1 c2 c3p c4B 1 := by
  have h := bkk_4cut_gen_5D_bvp_core hm f hp_f hpt_f hf_box hon Q₁ hq₁_pos hq₁_ch hQ₁_box (l₁ := w_min) hw_min
    true false true (Or.inr ⟨rfl, hQ₁, hQ₁t, hproper₁, hf0⟩)
    (fun γ hγ => by
      simp only [↓reduceIte]; intro m hm
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by
        ext i; by_cases hi : i ∈ m.support
        · have hle := Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
          have h0' : ∑ x ∈ m.support, m x < 1 := h0
          rw [Finsupp.zero_apply]; omega
        · exact Finsupp.notMem_support_iff.mp hi
      subst hm0
      have hc0 : ∀ P : Row 4, (K1_13.shiftJet P (extend (s γ))).coeff 0 = atJet P (extend (s γ)) := fun P => by
        rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
        induction P using MvPolynomial.induction_on with
        | C c => simp [K1_13.shiftJet, K1_13.atJet]
        | add a b iha ihb => simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_add, map_add] at iha ihb ⊢; rw [iha, ihb]
        | mul_X a j ihj =>
          simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
            map_mul, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Pi.zero_apply, zero_add] at ihj ⊢
          rw [ihj]
      exact (MvPolynomial.mem_support_iff.mp hm) ((hc0 Q₁).trans (hQ₁on γ hγ)))
    (fun _ => hprod_lt_p) (q₁.b, q₁.j, 0) ⟨by dsimp only; omega, hq₁_ch⟩ rfl hq₁_pos (lZ := 1) le_rfl
    S_keep (fun _ => ⟨rfl, rfl, fun _ => rfl⟩)
    (fun _ => ⟨fun _ => rfl, hwZlen⟩)
    hcov_nk (fun _ => f)
    (fun ZP hZ hnk hhit => by
      have hs := hsep ZP hZ hnk hhit
      exact ⟨hf_box, (Ideal.mem_minimalPrimesFinset.mp hZ).1.2 (Ideal.subset_span (Or.inl rfl)),
        hs.1, fun γ hγ hZM => ⟨hon γ hγ, hs.2.2 γ hγ hZM⟩⟩)
    (fun ZP hZ hnk hhit _ => Or.inr ⟨rfl, rfl, (hsep ZP hZ hnk hhit).2.1⟩)
  simpa only [↓reduceIte, mul_one, Bool.not_true, Bool.false_and, Bool.false_eq_true, add_zero] using h

/-- Swapped `bkk_4cut_gen_5D_bvp` (`Q₁` irreducible, `¬ Q₁ ∣ f`, `f ≠ 0`, `noS2 = true`):
    used for `sing_ni_k_bound_77` on `(separant^[k] f, f)` without requiring `separant^[k] f` to be irreducible! -/
theorem bkk_4cut_gen_5D_bvp_swap {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf0 : f ≠ 0)
    {p_f : Shape} (hp_f : K1_13_7_1.Chamber p_f) (hpt_f : 1 ≤ p_f.t)
    (hf_box : InBox (shape f) p_f)
    (hon : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0)
    (Q₁ : Row 4) (hQ₁ : Irreducible Q₁) (hQ₁t : 0 < (shape Q₁).t) (hproper₁ : ¬ Q₁ ∣ f)
    {q₁ : Shape} (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hQ₁on : ∀ γ ∈ Γ, atJet Q₁ (extend (s γ)) = 0)
    (hprod_lt_p : p_f.b * q₁.b < K1.p)
    (S_keep : Finset (Ideal GeoJets))
    (hnot_keep : ∀ γ ∈ Γ, ∀ ZP ∈ S_keep, ¬ (ZP ≤ markIdeal (extend (s γ))))
    (hsep : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset, ZP ∉ S_keep →
      (∃ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ))) →
      toGeneric (separant f) ∉ ZP ∧ ¬ Invariant f ZP ∧
      (∀ γ ∈ Γ, ZP ≤ markIdeal (extend (s γ)) → atJet (separant f) (extend (s γ)) ≠ 0)) :
    let bf' := max p_f.b (max (p_f.j + 1) 5)
    let jf' := max p_f.j 4
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (max bf' (jf' + 1), jf' + 1, 1)
    let c3p : BJHCap := (max (bf' - 1) 4, max (jf' - 2) 4, 0)
    let c4B : BJHCap := bjhLiftedCap p_f 133437
    Γ.card ≤ bvpTerm c0 c1 c2 c1 c4B 1 + bvpTerm c0 c1 c2 c3p c4B 1 :=
  bkk_4cut_gen_5D_bvp_swap_cov hm f hf0 hp_f hpt_f hf_box hon Q₁ hQ₁ hQ₁t hproper₁ hq₁_pos hq₁_ch hQ₁_box
    hQ₁on hprod_lt_p (w_min := 1) le_rfl S_keep
    (fun ZP hZ _ _ => by
      have hcomm : intersectionIdeal f Q₁ = intersectionIdeal Q₁ f := by
        unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
      have hmin : (intersectionIdeal Q₁ f).IsMinimalPrime ZP := hcomm ▸ Ideal.mem_minimalPrimesFinset.mp hZ
      have h1 := ((cutCycle_bounds_77 hQ₁ hQ₁t hproper₁).1 ZP hmin).2.1
      simpa only [Nat.cast_one, hcomm] using h1)
    (fun γ hγ => by
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      have hpt_J : intersectionIdeal f Q₁ ≤ markIdeal (extend (s γ)) := by
        rw [intersectionIdeal, Ideal.span_le]; intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg'
        · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
        · rw [Set.mem_singleton_iff.mp hg']
          exact K1_13_6_1.mem_markIdeal.mpr (hQ₁on γ hγ)
      obtain ⟨ZP, hZmin, hZM⟩ := Ideal.exists_minimalPrimes_le hpt_J
      exact ⟨ZP, Ideal.mem_minimalPrimesFinset.mpr hZmin, fun hk => hnot_keep γ hγ ZP hk hZM, hZM⟩) hsep


end

end Koala6978.Jet4.Subcase2b5D
