import ProximityPrize.SubmissionLower.Jet4_Subcase2bSing
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsW17
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCase2aCut

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 50000

/-!
# Single-Rectangle `W17` Kills & Unified Single-Factor Rung / `G_230` Handlers (`Jet4_Subcase2bSingRung`)

Proves with zero `sorry`:
1. **Section 1 (`W17` Single-Rectangle Kill & Kept-Surface Extraction):**
   - `box4Finset_subset_jetColumns8000`, `box4Finset_subset_jetColumns24000`,
   - `w17_rect_kill_sound`, `w17_extract_kept_surfaces`,
   - `w17_extract_8K60` (`≤ 1143`), `w17_extract_8K30` (`≤ 766`), `w17_extract_24K22` (`≤ 600`),
   - `isKeptSurface_of_geoKept_of_pair`, `isGeoKeptSurface_of_keptFactor`, `not_isGeoKeptSurface_cut_rung`.
2. **Section 2 (Pair Surface Cut, `uniq_sing`, & 5D BKK Rung Cores):**
   - `exists_surface_cut_of_pair`, `uniq_sing_card_le`,
   - `rung_bvp_core_77`, `rung_zsep_77`, `row1_pad_bound_77`,
   - `rung_ni_c1_77`, `rung_ni_c2_nos2_77`, `rung_enx_main_77`.
3. **Section 3 (Unified 4-Mode Zero-`cAnc` Rung Handler & `G_230 \ T1 → 8K@60` Handler):**
   - `rung_zeroAnc_factor_bound_77`: matches `rungZeroAncLeafCost` for ALL 4 modes (`0, 1, 2, 3`),
   - `g230_to_8k60_factor_bound_77`: matches `g230To8k60LeafCost` for strict modes `0` (`PR714@0`) and `1` (`8K@60`).
-/

namespace Koala6978.Jet4.Subcase2bSingRung

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal separant intersectionIdeal
  divisorIdeal Invariant cycleLength)
open K1_13_6_2_4 (cylinder sectionIdeal pointIdeal oldEmbedding)
open K1_13_7_2 (liftLower lowerFlow eval_liftLower eval_lowerFlow)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5)
open Koala6978.Jet4.AlgGeo (hasseDeriv multiOrder VanishesTo coeff_hasseDeriv shiftPoly_hasseDeriv
  exists_minimal_proper_hasse_cut)
open Koala6978.Jet4.Case2C (BJHCap Chamber3 Allowed3 bjhLiftedCap)
open Koala6978.Jet4.Descent (Messages6977 errors6977 incidenceGap6977 evalAlg5 jetPoint5Alg
  toAlg5 liftRow4To5 flowRow4To5 allowed3_mono cutCycle_bounds_77 orderAtPrime
  orderAtPrime_pderiv_ge cycleLength_ge_mul_orderAtPrime subcase2c_row1_bound)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower
  r7_symbolic_power_weight_bound_K1p)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen clearDenom_irred_genToRow4
  height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (bvpPoly bvpPoly_allowed3 mem_symPow_comap_of_vanishesTo)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptSurface IsKeptFactor
  genToGeo_toGen cycleLength_comap_map_lt_p not_isKeptSurface_cut)
open Koala6978.Jet4.Subcase2bBoxUb (box4Finset checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2b5D (bkk_4cut_gen_5D_bvp bkk_4cut_gen_5D_bvp_cov
  bkk_4cut_gen_5D_enext bkk_4cut_gen_5D_enext_cov bkk_4cut_bvp_5D_gen bkk_4cut_bvp_5D_gen_sub
  evalAlg5_oldEmbedding_5d atJet_eq_zero_of_orderAt_5d GlobalDim2Cont)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm enxTerm mainSharedCostBvp
  mainSharedCostEnx pureSingCost box4CardExact w17RectCandJ w17RectLb w17RectKillLoop
  checkW17RectKill w17_rect_kill_8K60 w17_rect_kill_8K30 w17_rect_kill_24K22
  bankCap singNiKCost rungZeroAncLeafCost g230To8k60LeafCost RungNoAncTree
  checkRungZeroAncTree checkRungZeroAncLeaf_sound checkBankWeff
  WMAX_8K60_RECT WMAX_8K30_RECT WMAX_24K22_RECT)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bSing (separant_ne_zero_of_t_pos cyl_not_bound_77
  cycleLength_cut_ge_of_vanishesTo pure_sing_bound_77 mem_box4Finset_iff
  card_box4Finset_eq_box4CardExact finrank_sub_le_box4_rect sing_ni_k_bound_77
  sing_ni_k_bound_77_cov continued_marks_sing_bound_77 continued_marks_tw10b_77
  continued_marks_sing_bound_sym3_76 continued_marks_tw10b_sym3_76
  shape_separant_le shape_iter_separant_le shape_lowerFlow_le row4_allowed3_of_box
  flow_allowed3_of_box sing_prime_dichotomy toGen_irreducible_of_irred
  not_orderAt_two_of_separant_ne_zero exists_bank_cut_Weff exists_bank_cut_of_not_kept coeff3)
open scoped BigOperators

/-! ### Section 1: 100%-Sound Single-Rectangle `W17` Kill Bounds -/

theorem box4Finset_subset_jetColumns8000 {b0 j0 t0 : ℕ}
    (hb : b0 ≤ 9199) (hj : j0 ≤ 4667) (ht : t0 ≤ 1390) :
    box4Finset b0 j0 t0 ⊆ Koala6978.Jet4.Row4Bank8000.jetColumns8000 := by
  intro m hm
  have h := mem_box4Finset_iff.mp hm
  unfold Koala6978.Jet4.Row4Bank8000.jetColumns8000
  rw [Set.Finite.mem_toFinset]
  have hwg : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [gradeWeight]
  have hwo : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [oldWeight, mul_comm]
  refine ⟨by rw [hwg]; omega, by rw [hwo]; omega, by omega, ?_⟩
  rw [hwg]; unfold Koala6978.Jet4.Row4Bank8000.cap8000
  rw [ite_eq_left (by omega : m 0 + m 1 + m 2 + m 3 < 9200)]; omega

theorem box4Finset_subset_jetColumns24000 {b0 j0 t0 : ℕ}
    (hb : b0 ≤ 28799) (hj : j0 ≤ 13920) (ht : t0 ≤ 4320) :
    box4Finset b0 j0 t0 ⊆ Koala6978.Jet4.Row4Bank24000.jetColumns24000 := by
  intro m hm
  have h := mem_box4Finset_iff.mp hm
  unfold Koala6978.Jet4.Row4Bank24000.jetColumns24000
  rw [Set.Finite.mem_toFinset]
  have hwg : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [gradeWeight]
  have hwo : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
    simp [oldWeight, mul_comm]
  refine ⟨by rw [hwg]; omega, by rw [hwo]; omega, by omega, ?_⟩
  rw [hwg]; unfold Koala6978.Jet4.Row4Bank24000.cap24000
  rw [ite_eq_left (by omega : m 0 + m 1 + m 2 + m 3 < 28800)]; omega

private theorem finrank_le_sub_w17RectCandJ {cols : Finset JetExp} {Q0 J T sym L j0 : ℕ}
    (hcard : cols.card = sym)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T → box4Finset b0 j0' t0 ⊆ cols)
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V → L ≤ linWeight 1 7 0 (shape4 f)) :
    Module.finrank GenericField ↥V ≤ sym - w17RectCandJ Q0 J T L j0 := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv : Module.finrank GenericField ↥V ≤ sym := by
    calc Module.finrank GenericField ↥V
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono hV_le
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  unfold w17RectCandJ; dsimp only
  split_ifs with h1 h2
  · simpa using htriv
  · have hle := finrank_sub_le_box4_rect hV_le h2
      (hsub_rect (min Q0 (L - 1 - 7 * min J (min Q0 j0))) (min J (min Q0 j0))
        (min T (min J (min Q0 j0) / 3)) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))
      (by omega) hno_small
    rwa [hcard] at hle
  · simpa using htriv

private theorem finrank_le_sub_w17RectLb {cols : Finset JetExp} {Q0 J T sym L : ℕ}
    (hcard : cols.card = sym) (hJQ0 : J ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T → box4Finset b0 j0' t0 ⊆ cols)
    {V : Submodule GenericField GenJets}
    (hV_le : V ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hno_small : ∀ f : GenJets, f ≠ 0 → f ∈ V → L ≤ linWeight 1 7 0 (shape4 f)) :
    Module.finrank GenericField ↥V ≤ sym - min sym (w17RectLb Q0 J T L) := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv : Module.finrank GenericField ↥V ≤ sym := by
    calc Module.finrank GenericField ↥V
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono hV_le
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  suffices hraw : Module.finrank GenericField ↥V ≤ sym - w17RectLb Q0 J T L by omega
  unfold w17RectLb; dsimp only
  by_cases h0 : (L == 0) = true
  · rw [ite_eq_left h0]; simpa using htriv
  · rw [ite_eq_right h0]
    by_cases hfull : Q0 + 7 * J < L
    · rw [ite_eq_left hfull]
      have hle := finrank_sub_le_box4_rect hV_le hJQ0 (hsub_rect Q0 J T le_rfl le_rfl le_rfl)
        (by omega) hno_small
      rwa [hcard] at hle
    · rw [ite_eq_right hfull]
      have hcand (j0 : ℕ) := finrank_le_sub_w17RectCandJ hcard hsub_rect hV_le hno_small (j0 := j0)
      have hmax : ∀ a b : ℕ, Module.finrank GenericField ↥V ≤ sym - a →
          Module.finrank GenericField ↥V ≤ sym - b → Module.finrank GenericField ↥V ≤ sym - max a b := by
        intro a b ha hb; by_cases h : a ≤ b
        · rwa [max_eq_right h]
        · rwa [max_eq_left (by omega)]
      refine hmax _ _
        (hmax _ _ (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _)))
                  (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _))))
        (hmax _ _ (hmax _ _ (hmax _ _ (hcand _) (hcand _)) (hmax _ _ (hcand _) (hcand _)))
                  (hmax _ _ (hcand _) ?_))
      split_ifs
      · exact hcand _
      · simpa using htriv

/-- **100%-Sound Single-Rectangle `W17` Kill Theorem (`w17_rect_kill_sound`):**
    If `checkW17RectKill Q0 B J T sym need sh W_kill = true`, then NO layer family `V` inside `cols`
    achieving `need ≤ ∑_{r=1}^R finrank (V r)` can have `L_k ≤ linWeight 1 7 0 (shape4 f)` for all
    `k ≥ 2` and nonzero `f ∈ V (sh + k)`! -/
theorem w17_rect_kill_sound {cols : Finset JetExp} {Q0 B J T sym need sh W_kill R : ℕ}
    (hcard : cols.card = sym) (hJQ0 : J ≤ Q0) (hcols_box : ∀ m ∈ cols,
      m.weight gradeWeight ≤ B ∧ m.weight oldWeight ≤ J ∧ m 3 ≤ T)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ J → t0 ≤ T → box4Finset b0 j0' t0 ⊆ cols)
    (V : ℕ → Submodule GenericField GenJets)
    (hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (cols : Set JetExp))
    (hV_need : need ≤ ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r))
    (hno_small : ∀ k, 2 ≤ k → ∀ f : GenJets, f ≠ 0 → f ∈ V (sh + k) →
      (k * W_kill + 1) / 2 ≤ linWeight 1 7 0 (shape4 f))
    (hchk : checkW17RectKill Q0 B J T sym need sh W_kill = true) :
    False := by
  have _ : Module.Finite GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
    MvPolynomial.restrictSupport_finite cols.finite_toSet
  have htriv (r : ℕ) : Module.finrank GenericField ↥(V r) ≤ sym := by
    calc Module.finrank GenericField ↥(V r)
        ≤ Module.finrank GenericField (MvPolynomial.restrictSupport GenericField (cols : Set JetExp)) :=
          Submodule.finrank_mono (hV_le r)
      _ = cols.card := MvPolynomial.finrank_restrictSupport_finset (K := GenericField) cols
      _ = sym := hcard
  have hzero_of_gt : ∀ k, 2 ≤ k → B + 7 * J < (k * W_kill + 1) / 2 →
      Module.finrank GenericField ↥(V (sh + k)) = 0 := fun k hk hgt => by
    have hbot : V (sh + k) = ⊥ := by
      rw [eq_bot_iff]; intro f hfV; by_contra hf0
      have hLf := hno_small k hk f hf0 hfV
      have hfj := hV_le (sh + k) hfV
      have hfb : (shape4 f).b ≤ B := by
        simp only [shape4, MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hm' := (hcols_box m (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hm))).1
        have hwg : m.weight gradeWeight = m.sum fun _ e => e := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]
          simp [gradeWeight]
        omega
      have hfj' : (shape4 f).j ≤ J := by
        simp only [shape4, MvPolynomial.weightedTotalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hm' := (hcols_box m (Finset.mem_coe.mp ((MvPolynomial.mem_restrictSupport_iff GenericField).mp hfj hm))).2.1
        have hwo : m.weight oldWeight = Finsupp.weight (fun i : Fin 4 => i.val) m := by
          rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
            Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]
          simp [oldWeight]
        omega
      unfold linWeight at hLf; omega
    rw [hbot]; exact finrank_bot _ _
  have hloop_sound : ∀ fuel k0 acc acc_end, 2 ≤ k0 →
      w17RectKillLoop Q0 B J T sym W_kill fuel k0 acc = (acc_end, true) →
      ∀ K_hi, acc + ∑ k ∈ Finset.Icc k0 K_hi, Module.finrank GenericField ↥(V (sh + k)) ≤ acc_end := by
    intro fuel; induction fuel with
    | zero => intro k0 acc acc_end _ h; simp [w17RectKillLoop] at h
    | succ fuel ih =>
      intro k0 acc acc_end hk0 h K_hi
      unfold w17RectKillLoop at h; dsimp only at h
      split_ifs at h with hgt
      · simp only [Prod.mk.injEq, and_true] at h; subst h
        have hsum0 : ∑ k ∈ Finset.Icc k0 K_hi, Module.finrank GenericField ↥(V (sh + k)) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk' := Finset.mem_Icc.mp hk
            have hmono : (k0 * W_kill + 1) / 2 ≤ (k * W_kill + 1) / 2 :=
              Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right W_kill hk'.1) 1)
            exact hzero_of_gt k (by omega) (lt_of_lt_of_le hgt hmono)
        rw [hsum0, add_zero]
      · have hstep := finrank_le_sub_w17RectLb hcard hJQ0 hsub_rect (hV_le (sh + k0)) (hno_small k0 hk0)
        by_cases hle : k0 ≤ K_hi
        · have hIcc : Finset.Icc k0 K_hi = insert k0 (Finset.Icc (k0 + 1) K_hi) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hih := ih (k0 + 1) (acc + (sym - min sym (w17RectLb Q0 J T ((k0 * W_kill + 1) / 2)))) acc_end (by omega) h K_hi
          omega
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
          have hih := ih (k0 + 1) (acc + (sym - min sym (w17RectLb Q0 J T ((k0 * W_kill + 1) / 2)))) acc_end (by omega) h 0
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero] at hih
          omega
  unfold checkW17RectKill at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  set res := w17RectKillLoop Q0 B J T sym W_kill 1500 2 sym
  have hres_eq : w17RectKillLoop Q0 B J T sym W_kill 1500 2 sym = (res.1, true) := by
    rcases h : res with ⟨a, b⟩; simp only [h] at hchk; rw [hchk.1] at h; exact h
  have htail := hloop_sound 1500 2 sym res.1 le_rfl hres_eq R
  have hhead : ∑ r ∈ Finset.Icc 1 (min R sh), Module.finrank GenericField ↥(V r) ≤ sh * sym := by
    calc ∑ r ∈ Finset.Icc 1 (min R sh), Module.finrank GenericField ↥(V r)
        ≤ ∑ _ ∈ Finset.Icc 1 (min R sh), sym := Finset.sum_le_sum fun r _ => htriv r
      _ = (Finset.Icc 1 (min R sh)).card * sym := by simp
      _ ≤ sh * sym := Nat.mul_le_mul_right sym (by simp)
  have htotal : ∑ r ∈ Finset.Icc 1 R, Module.finrank GenericField ↥(V r) ≤ sh * sym + res.1 := by
    by_cases hR : R ≤ sh
    · have : min R sh = R := min_eq_left hR
      rw [this] at hhead; omega
    · by_cases hR1 : R = sh + 1
      · subst hR1
        have hIcc : Finset.Icc 1 (sh + 1) = insert (sh + 1) (Finset.Icc 1 sh) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have : min (sh + 1) sh = sh := min_eq_right (by omega)
        rw [this] at hhead
        have h1 := htriv (sh + 1)
        have h2 : sym ≤ res.1 := by
          have := hloop_sound 1500 2 sym res.1 le_rfl hres_eq 0
          rw [Finset.Icc_eq_empty (by decide), Finset.sum_empty, add_zero] at this; exact this
        omega
      · have hsplit1 : Finset.Icc 1 R = Finset.Icc 1 sh ∪ insert (sh + 1) (Finset.Icc (sh + 2) R) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
        have hdisj : Disjoint (Finset.Icc 1 sh) (insert (sh + 1) (Finset.Icc (sh + 2) R)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
        rw [hsplit1, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
        have hsh_min : min R sh = sh := min_eq_right (by omega)
        rw [hsh_min] at hhead
        have hshift : ∑ r ∈ Finset.Icc (sh + 2) R, Module.finrank GenericField ↥(V r) =
            ∑ k ∈ Finset.Icc 2 (R - sh), Module.finrank GenericField ↥(V (sh + k)) := by
          refine Finset.sum_nbij (fun r => r - sh)
            (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
            (fun k hk => ⟨sh + k, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, by dsimp only; omega⟩)
            (fun r hr => by simp only [Finset.mem_Icc] at hr; rw [Nat.add_sub_cancel' (by omega)])
        rw [hshift]
        have hsub_tail : ∑ k ∈ Finset.Icc 2 (R - sh), Module.finrank GenericField ↥(V (sh + k)) ≤
            ∑ k ∈ Finset.Icc 2 R, Module.finrank GenericField ↥(V (sh + k)) :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
        have h1 := htriv (sh + 1)
        omega
  omega

/-- Product of coprime powers `F^{e F}` divides `f` in UFD `GenJets` when each `F^{e F} ∣ f`. -/
private theorem prod_pow_dvd_of_pairwise_not_assoc {L : List GenJets} {e : GenJets → ℕ} {f : GenJets}
    (hirr : ∀ F ∈ L, Irreducible F)
    (hpw : L.Pairwise fun A B => ¬ Associated A B)
    (hdvd : ∀ F ∈ L, F ^ e F ∣ f) :
    (L.map fun F => F ^ e F).prod ∣ f := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.prod_cons]
    have ha_irr := hirr a List.mem_cons_self
    have ha_dvd := hdvd a List.mem_cons_self
    have ht_dvd := ih (fun F hF => hirr F (List.mem_cons_of_mem _ hF)) hpw.2
      (fun F hF => hdvd F (List.mem_cons_of_mem _ hF))
    have hcop : IsRelPrime (a ^ e a) (t.map fun F => F ^ e F).prod := by
      refine IsRelPrime.pow_left ?_
      have hprod : ∀ l : List GenJets, (∀ F ∈ l, Irreducible F) → (∀ F ∈ l, ¬ Associated a F) →
          IsRelPrime a (l.map fun F => F ^ e F).prod := by
        intro l; induction l with
        | nil => intro _ _; simp [isRelPrime_one_right]
        | cons b tl ihtl =>
          intro hi hna
          rw [List.map_cons, List.prod_cons]
          refine IsRelPrime.mul_right ?_ (ihtl (fun F hF => hi F (List.mem_cons_of_mem _ hF))
            (fun F hF => hna F (List.mem_cons_of_mem _ hF)))
          refine IsRelPrime.pow_right ?_
          have hb_irr := hi b List.mem_cons_self
          exact (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha_irr.ne_zero).mpr fun p hpa hpb hp => by
            have h1 := (ha_irr.dvd_iff.mp hpa).resolve_left hp.not_isUnit
            have h2 := (hb_irr.dvd_iff.mp hpb).resolve_left hp.not_isUnit
            exact hna b List.mem_cons_self (h1.trans h2.symm)
      exact hprod t (fun F hF => hirr F (List.mem_cons_of_mem _ hF)) hpw.1
    exact hcop.mul_dvd ha_dvd ht_dvd

private theorem shape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
  unfold shape4
  have h1 : MvPolynomial.totalDegree (1 : GenJets) = 0 := MvPolynomial.totalDegree_one
  have h2 : MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) (1 : GenJets) = 0 := by
    rw [MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]; simp
  have h3 : MvPolynomial.degreeOf 3 (1 : GenJets) = 0 := MvPolynomial.degreeOf_one 3
  rw [h1, h2, h3]

/-- Lower bound on `linWeight 1 7 0 (shape4 f)` from `1×` factors `T1` (`F^{(k+1)/2} ∣ f`) and
    `2×` factors `T2` (`F^k ∣ f`) that are jointly pairwise non-associated irreducibles! -/
theorem w17_div_lower_bound {T1 T2 : List GenJets} {k : ℕ} {f : GenJets} (hf0 : f ≠ 0)
    (hirr1 : ∀ F ∈ T1, Irreducible F) (hirr2 : ∀ F ∈ T2, Irreducible F)
    (hpw : (T1 ++ T2).Pairwise fun A B => ¬ Associated A B)
    (hdvd1 : ∀ F ∈ T1, F ^ ((k + 1) / 2) ∣ f)
    (hdvd2 : ∀ F ∈ T2, F ^ k ∣ f) :
    (k * ((T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          2 * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) + 1) / 2 ≤
      linWeight 1 7 0 (shape4 f) := by
  classical
  let e (F : GenJets) : ℕ := if F ∈ T2 then k else (k + 1) / 2
  have hT1_not_T2 : ∀ F ∈ T1, F ∉ T2 := fun F hF1 hF2 => by
    have hdisj := List.pairwise_append.mp hpw
    exact hdisj.2.2 F hF1 F hF2 (Associated.refl F)
  have hdvd_all : ∀ F ∈ T1 ++ T2, F ^ e F ∣ f := fun F hF => by
    rcases List.mem_append.mp hF with h1 | h2
    · simp only [e, hT1_not_T2 F h1, ↓reduceIte]; exact hdvd1 F h1
    · simp only [e, h2, ↓reduceIte]; exact hdvd2 F h2
  have hirr_all : ∀ F ∈ T1 ++ T2, Irreducible F := fun F hF => by
    rcases List.mem_append.mp hF with h1 | h2
    · exact hirr1 F h1
    · exact hirr2 F h2
  have hprod_dvd := prod_pow_dvd_of_pairwise_not_assoc hirr_all hpw hdvd_all
  obtain ⟨R, hR⟩ := hprod_dvd
  have hP_ne : ∀ l : List GenJets, (∀ F ∈ l, Irreducible F) →
      (l.map fun F => F ^ e F).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (l.map fun F => F ^ e F).prod) =
        (l.map fun F => e F * linWeight 1 7 0 (shape4 F)).sum := by
    intro l; induction l with
    | nil =>
      intro _; refine ⟨one_ne_zero, ?_⟩
      simp [shape4_one, linWeight]
    | cons a tl ihtl =>
      intro hi
      have ha_irr := hi a List.mem_cons_self
      have ha_pow : ∀ n : ℕ, a ^ n ≠ 0 ∧ linWeight 1 7 0 (shape4 (a ^ n)) = n * linWeight 1 7 0 (shape4 a) := by
        intro n; induction n with
        | zero => simp [shape4_one, linWeight]
        | succ m ihm =>
          rw [pow_succ]
          have hne := mul_ne_zero ihm.1 ha_irr.ne_zero
          have hmul := shape4_mul_eq ihm.1 ha_irr.ne_zero
          refine ⟨hne, ?_⟩
          have h2 := ihm.2
          unfold linWeight at h2 ⊢
          rw [hmul.1, hmul.2.1, Nat.add_mul, one_mul]; omega
      have htl := ihtl (fun F hF => hi F (List.mem_cons_of_mem _ hF))
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      have hmul := shape4_mul_eq (ha_pow (e a)).1 htl.1
      refine ⟨mul_ne_zero (ha_pow (e a)).1 htl.1, ?_⟩
      unfold linWeight at ha_pow htl ⊢
      rw [hmul.1, hmul.2.1]; have h1 := (ha_pow (e a)).2; omega
  have hP := hP_ne (T1 ++ T2) hirr_all
  have hR0 : R ≠ 0 := fun h0 => hf0 (by rw [hR, h0, mul_zero])
  have hmul := shape4_mul_eq hP.1 hR0
  rw [← hR] at hmul
  have hf_ge : ((T1 ++ T2).map fun F => e F * linWeight 1 7 0 (shape4 F)).sum ≤ linWeight 1 7 0 (shape4 f) := by
    rw [← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
  have hsum_mul : ∀ (c : ℕ) (l : List GenJets),
      (l.map fun F => c * linWeight 1 7 0 (shape4 F)).sum =
        c * (l.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
    intro c l; induction l with
    | nil => simp
    | cons a tl ih => simp [ih, mul_add]
  have hsum_split : ((T1 ++ T2).map fun F => e F * linWeight 1 7 0 (shape4 F)).sum =
      ((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
      k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
    rw [List.map_append, List.sum_append]
    have h1 : (T1.map fun F => e F * linWeight 1 7 0 (shape4 F)).sum =
        ((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
      have hm : T1.map (fun F => e F * linWeight 1 7 0 (shape4 F)) =
          T1.map (fun F => ((k + 1) / 2) * linWeight 1 7 0 (shape4 F)) :=
        List.map_congr_left fun F hF => by simp only [e, hT1_not_T2 F hF, ↓reduceIte]
      rw [hm]; exact hsum_mul _ _
    have h2 : (T2.map fun F => e F * linWeight 1 7 0 (shape4 F)).sum =
        k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum := by
      have hm : T2.map (fun F => e F * linWeight 1 7 0 (shape4 F)) =
          T2.map (fun F => k * linWeight 1 7 0 (shape4 F)) :=
        List.map_congr_left fun F hF => by simp only [e, hF, ↓reduceIte]
      rw [hm]; exact hsum_mul _ _
    rw [h1, h2]
  rw [hsum_split] at hf_ge
  have hk2 : k ≤ 2 * ((k + 1) / 2) := by omega
  have hmul1 : k * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum ≤
      2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by
    calc k * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum
        ≤ (2 * ((k + 1) / 2)) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum :=
          Nat.mul_le_mul_right _ hk2
      _ = 2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by ring
  have hmul2 : k * ((T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
      2 * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) ≤
      2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
        k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by
    calc k * ((T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          2 * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum)
        = k * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          2 * (k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by ring
      _ ≤ 2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum) +
          2 * (k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := Nat.add_le_add_right hmul1 _
      _ = 2 * (((k + 1) / 2) * (T1.map fun F => linWeight 1 7 0 (shape4 F)).sum +
          k * (T2.map fun F => linWeight 1 7 0 (shape4 F)).sum) := by ring
  omega

/-- **100%-Sound `W17` Kept-Surface Factor Extraction (`w17_extract_kept_surfaces`):**
    Given ANY finite set `T : Finset (Ideal GeoJets)` of height-2 primes that are `IsKeptSurface B ZP`,
    extracts a list `fs : List (Row 4)` of irreducible `Row 4` polynomials (`Irreducible F ∧ Irreducible (toGen F)`)
    with `∑_{F ∈ fs} linWeight 1 7 0 (shape F) ≤ W_kill - 1` such that EVERY `ZP ∈ T` contains `toGeneric F`
    for some `F ∈ fs`! Uses `w17_rect_kill_sound` + `r7_symbolic_power_weight_bound_K1p`! -/
theorem w17_extract_kept_surfaces {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    {Q0 W_kill : ℕ} (hcard : B.cols.card = B.symCount) (hJQ0 : B.box.j ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ B.box.j → t0 ≤ B.box.t → box4Finset b0 j0' t0 ⊆ B.cols)
    (hchk : checkW17RectKill Q0 B.box.b B.box.j B.box.t B.symCount B.layerNeed B.shift W_kill = true)
    (hW_pos : 1 ≤ W_kill)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ W_kill - 1 ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) ≤ W_kill - 1 := by
    by_contra hno; push Not at hno
    have hmin : ∀ g ∈ (⨅ ZP ∈ T, ZP.comap genToGeo), g ≠ 0 → W_kill ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    let V (r : ℕ) : Submodule GenericField GenJets :=
      if hr : r ∈ Finset.Icc 1 B.maxOrder then B.U r else ⊥
    have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) := fun r => by
      dsimp only [V]; split_ifs with hr
      · intro f hf; exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun m hm =>
          Finset.mem_coe.mpr (B.hsupp r hr f hf hm)
      · exact bot_le
    have hV_need : B.layerNeed ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) := by
      calc B.layerNeed
          ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r := B.hsum
        _ ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) :=
            Finset.sum_le_sum fun r hr => by
              have hV_eq : V r = B.U r := dite_eq_left hr
              rw [← B.hfin r hr]
              exact le_of_eq (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) hV_eq).symm
    have hcols_box : ∀ m ∈ B.cols, m.weight gradeWeight ≤ B.box.b ∧ m.weight oldWeight ≤ B.box.j ∧ m 3 ≤ B.box.t := by
      intro m hm
      have h := B.hcols_box m hm
      have hwg : m.weight gradeWeight = m.sum fun _ e => e := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
          Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
      have hwo : m.weight oldWeight = m.sum fun i e => i.val * e := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
          Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]
        simp [oldWeight, mul_comm]
      exact ⟨hwg ▸ h.1, hwo ▸ h.2.1, h.2.2⟩
    exact w17_rect_kill_sound hcard hJQ0 hcols_box hsub_rect V hV_le hV_need
      (fun k hk f hf0 hfV => by
        dsimp only [V] at hfV; split_ifs at hfV with hr
        · have hr' : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
          have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T
            (fun ZP => ZP.comap genToGeo)
            (fun ZP hZP => by have _ := (hT ZP hZP).1; exact Ideal.IsPrime.comap genToGeo)
            (fun ZP hZP => by
              have hht := height_comap_genToGeo_eq (hT ZP hZP).1
              rw [hht, (hT ZP hZP).2.1])
            (W_b := 1) (W_j := 7) (W_t := 0) (C_W := W_kill) (r := k)
            hmin hf0
            (fun ZP hZP => by
              have _ := (hT ZP hZP).1
              have hsp := (hT ZP hZP).2.2 (B.shift + k) hr' f hfV (Ideal.IsPrime.comap genToGeo)
              rwa [Nat.add_sub_cancel_left] at hsp)
          omega
        · exfalso; simp at hfV; exact hf0 hfV)
      hchk
  obtain ⟨g, hg0, hg_mem, hg_w⟩ := hex_g
  -- Factor `g` in UFD `GenJets` and clear denominators of each irreducible factor to `Row 4`!
  let fac_ms := UniqueFactorizationMonoid.factors g
  obtain ⟨u_fac, hu_fac⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hfac_irr : ∀ p ∈ fac_ms.toList, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hp)
  have hclear_list : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) →
      ∃ fs : List (Row 4),
        (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = linWeight 1 7 0 (shape4 l.prod) ∧
        Associated (fs.map toGen).prod l.prod := by
    intro l; induction l with
    | nil =>
      intro _
      refine ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_, Associated.refl 1⟩
      simp [shape4_one, linWeight]
    | cons p tl ih =>
      intro hi
      have hp_irr := hi p List.mem_cons_self
      obtain ⟨F, u, hF_irr, hu0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hp_irr
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_ass⟩ := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
      have hu_unit : IsUnit (MvPolynomial.C u : GenJets) :=
        (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hF_ass : Associated (toGen F) p := by
        rw [hF_eq, mul_comm]
        exact (associated_mul_unit_right p _ hu_unit).symm
      have htoGen_irr : Irreducible (toGen F) := hF_ass.symm.irreducible hp_irr
      have htl_ne : tl.prod ≠ 0 := by
        apply List.prod_ne_zero
        intro h0; exact (hi 0 (List.mem_cons_of_mem _ h0)).ne_zero rfl
      have hmul := shape4_mul_eq hp_irr.ne_zero htl_ne
      refine ⟨F :: fs', ?_, ?_, ?_⟩
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG'
        · exact ⟨hF_irr, htoGen_irr⟩
        · exact hfs'_irr G hG'
      · rw [List.map_cons, List.sum_cons, List.prod_cons, hF_sh, hfs'_sum]
        unfold linWeight; rw [hmul.1, hmul.2.1]; omega
      · rw [List.map_cons, List.prod_cons, List.prod_cons]
        exact hF_ass.mul_mul hfs'_ass
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_ass⟩ := hclear_list fac_ms.toList hfac_irr
  have hprod_eq : fac_ms.toList.prod = fac_ms.prod := Multiset.prod_toList fac_ms
  have hass_g : Associated (fs.map toGen).prod g := by
    rw [hprod_eq] at hfs_ass
    exact hfs_ass.trans ⟨u_fac, hu_fac⟩
  have hshape_g : shape4 (fac_ms.toList.prod) = shape4 g := by
    rw [hprod_eq]
    have hfac_ne : fac_ms.prod ≠ 0 := fun h0 => hg0 (by rw [← hu_fac, h0, zero_mul])
    have hu_ne : (u_fac : GenJets) ≠ 0 := u_fac.isUnit.ne_zero
    have hmul := shape4_mul_eq hfac_ne hu_ne
    rw [hu_fac] at hmul
    have hu_sh : shape4 (u_fac : GenJets) = ⟨0, 0, 0⟩ := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u_fac.isUnit
      have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
      have hm := shape4_mul_eq hu_ne hv0; rw [hv, shape4_one] at hm
      rcases hsu : shape4 (u_fac : GenJets) with ⟨bu, ju, tu⟩
      rw [hsu] at hm; simp only at hm; congr <;> omega
    rcases hs1 : shape4 fac_ms.prod with ⟨b1, j1, t1⟩
    rcases hs2 : shape4 g with ⟨b2, j2, t2⟩
    rw [hs1, hs2, hu_sh] at hmul; simp only at hmul; congr <;> omega
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hshape_g]; exact hg_w, fun ZP hZP => ?_⟩
  have hZp : ZP.IsPrime := (hT ZP hZP).1
  have hg_in_comap : g ∈ ZP.comap genToGeo := by
    have hle : (⨅ ZP' ∈ T, ZP'.comap genToGeo) ≤ ZP.comap genToGeo :=
      iInf₂_le ZP hZP
    exact hle hg_mem
  have hg_in : genToGeo g ∈ ZP := hg_in_comap
  obtain ⟨u, hu⟩ := hass_g.symm
  have hprod_in : (fs.map toGeneric).prod ∈ ZP := by
    have hmap_prod : genToGeo (fs.map toGen).prod = (fs.map toGeneric).prod := by
      rw [map_list_prod, List.map_map]
      congr 1; exact List.map_congr_left fun F _ => genToGeo_toGen F
    rw [← hmap_prod, ← hu, map_mul]
    exact Ideal.mul_mem_right _ ZP hg_in
  have hmem_l : ∃ q ∈ fs.map toGeneric, q ∈ ZP := by
    by_contra hall; push Not at hall
    have : ∀ l : List GeoJets, (∀ q ∈ l, q ∉ ZP) → l.prod ∉ ZP := by
      intro l; induction l with
      | nil => intro _; exact hZp.one_notMem
      | cons a tl ihtl =>
        intro h; rw [List.prod_cons]
        intro hmem
        rcases hZp.mem_or_mem hmem with ha | htl
        · exact h a List.mem_cons_self ha
        · exact ihtl (fun q hq => h q (List.mem_cons_of_mem _ hq)) htl
    exact this (fs.map toGeneric) hall hprod_in
  obtain ⟨_, hq_mem, hq_in⟩ := hmem_l
  obtain ⟨F, hF_mem, rfl⟩ := List.mem_map.mp hq_mem
  exact ⟨F, hF_mem, hq_in⟩

/-- **100%-Sound Joint `W17` Extraction with Pre-Extracted Kept Factors (`w17_extract_kept_surfaces_with_factors`):**
    Given ANY finite set `T : Finset (Ideal GeoJets)` of height-2 primes with `IsKeptSurface B ZP`
    AND a pairwise non-associated list `K_fac : List (Row 4)` of irreducible kept factors (`IsKeptFactor B (toGen F)`),
    extracts a list `fs : List (Row 4)` of irreducible factors with
      `∑_{F ∈ fs} W17(F) + 2 * ∑_{F ∈ K_fac} W17(F) ≤ W_kill - 1`
    such that EVERY `ZP ∈ T` contains `toGeneric F` for some `F ∈ K_fac` OR some `F ∈ fs`! -/
theorem w17_extract_kept_surfaces_with_factors {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    {Q0 W_kill : ℕ} (hcard : B.cols.card = B.symCount) (hJQ0 : B.box.j ≤ Q0)
    (hsub_rect : ∀ b0 j0' t0, b0 ≤ Q0 → j0' ≤ B.box.j → t0 ≤ B.box.t → box4Finset b0 j0' t0 ⊆ B.cols)
    (hchk : checkW17RectKill Q0 B.box.b B.box.j B.box.t B.symCount B.layerNeed B.shift W_kill = true)
    (hW_pos : 1 ≤ W_kill)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B (toGen F)) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ W_kill - 1 ∧
      ∀ ZP ∈ T, (∃ F ∈ K_fac, toGeneric F ∈ ZP) ∨ (∃ F ∈ fs, toGeneric F ∈ ZP) := by
  classical
  have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
  have _ : CharP (Polynomial Geom) K1.p :=
    charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
  have _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
  let T' := T.filter fun ZP => ∀ F ∈ K_fac, toGeneric F ∉ ZP
  let W_K := (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum
  let K_gen := K_fac.map toGen
  have hK_gen_irr : ∀ p ∈ K_gen, Irreducible p := fun p hp => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact (hK_irr F hF).2
  have hK_gen_pw : K_gen.Pairwise fun A B => ¬ Associated A B := List.pairwise_map.mpr hK_pw
  have hK_prod_dvd : ∀ k, 1 ≤ k → ∀ f, (∀ F ∈ K_fac, (toGen F) ^ k ∣ f) →
      (K_gen.map (fun p => p ^ k)).prod ∣ f := fun k _ f hdvd =>
    prod_pow_dvd_of_pairwise_not_assoc hK_gen_irr hK_gen_pw
      (fun p hp => by obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hp; exact hdvd F hF)
  have hK_prod_w : ∀ k, (K_gen.map (fun p => p ^ k)).prod ≠ 0 ∧
      linWeight 1 7 0 (shape4 (K_gen.map (fun p => p ^ k)).prod) = k * W_K := fun k => by
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, Irreducible (toGen F)) →
        ((l.map toGen).map (fun p => p ^ k)).prod ≠ 0 ∧
        linWeight 1 7 0 (shape4 ((l.map toGen).map (fun p => p ^ k)).prod) =
          k * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => intro _; simp [shape4_one, linWeight]
      | cons F tl ih =>
        intro hi
        have hF_irr := hi F List.mem_cons_self
        have hF_pow_ne : (toGen F) ^ k ≠ 0 := pow_ne_zero k hF_irr.ne_zero
        have htl := ih (fun G hG => hi G (List.mem_cons_of_mem _ hG))
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
        refine ⟨mul_ne_zero hF_pow_ne htl.1, ?_⟩
        have hmul := shape4_mul_eq hF_pow_ne htl.1
        have hpow : ∀ n, (shape4 ((toGen F) ^ n)).b = n * (shape4 (toGen F)).b ∧
            (shape4 ((toGen F) ^ n)).j = n * (shape4 (toGen F)).j := by
          intro n; induction n with
          | zero => simp [shape4_one]
          | succ m ihm =>
            rw [pow_succ]
            have hm := shape4_mul_eq (pow_ne_zero m hF_irr.ne_zero) hF_irr.ne_zero
            rw [hm.1, hm.2.1, ihm.1, ihm.2]; constructor <;> ring
        have hp := hpow k
        have hshF := Koala6978.Jet4.Subcase2b.shape4_toGen F
        unfold linWeight at htl ⊢
        rw [hmul.1, hmul.2.1, hp.1, hp.2, hshF]
        have htl2 := htl.2
        linarith
    exact haux K_fac (fun F hF => (hK_irr F hF).2)
  have hK_prod_notMem : ∀ k, ∀ ZP ∈ T', (K_gen.map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := fun k ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hZp : ZP.IsPrime := (hT ZP hZf.1).1
    have hPc : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
    intro hmem
    have haux : ∀ l : List (Row 4), (∀ F ∈ l, toGeneric F ∉ ZP) →
        ((l.map toGen).map (fun p => p ^ k)).prod ∉ ZP.comap genToGeo := by
      intro l; induction l with
      | nil => intro _; simpa using hPc.one_notMem
      | cons F tl ih =>
        intro hall hprod
        rw [List.map_cons, List.map_cons, List.prod_cons] at hprod
        rcases hPc.mem_or_mem hprod with h1 | h2
        · have hF_in : toGen F ∈ ZP.comap genToGeo := hPc.mem_of_pow_mem k h1
          have hF_geo : toGeneric F ∈ ZP := by rwa [Ideal.mem_comap, genToGeo_toGen] at hF_in
          exact hall F List.mem_cons_self hF_geo
        · exact ih (fun G hG => hall G (List.mem_cons_of_mem _ hG)) h2
    exact haux K_fac hZf.2 hmem
  -- Setup `V` and `hcols_box` once to invoke `w17_rect_kill_sound`
  let V (r : ℕ) : Submodule GenericField GenJets :=
    if hr : r ∈ Finset.Icc 1 B.maxOrder then B.U r else ⊥
  have hV_le : ∀ r, V r ≤ MvPolynomial.restrictSupport GenericField (B.cols : Set JetExp) := fun r => by
    dsimp only [V]; split_ifs with hr
    · intro f hf; exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun m hm =>
        Finset.mem_coe.mpr (B.hsupp r hr f hf hm)
    · exact bot_le
  have hV_need : B.layerNeed ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) := by
    calc B.layerNeed
        ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r := B.hsum
      _ ≤ ∑ r ∈ Finset.Icc 1 B.maxOrder, Module.finrank GenericField ↥(V r) :=
          Finset.sum_le_sum fun r hr => by
            have hV_eq : V r = B.U r := dite_eq_left hr
            rw [← B.hfin r hr]
            exact le_of_eq (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) hV_eq).symm
  have hcols_box : ∀ m ∈ B.cols, m.weight gradeWeight ≤ B.box.b ∧ m.weight oldWeight ≤ B.box.j ∧ m 3 ≤ B.box.t := by
    intro m hm
    have h := B.hcols_box m hm
    have hwg : m.weight gradeWeight = m.sum fun _ e => e := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four, Fin.sum_univ_four]; simp [gradeWeight]
    have hwo : m.weight oldWeight = m.sum fun i e => i.val * e := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, Fin.sum_univ_four]
      simp [oldWeight, mul_comm]
    exact ⟨hwg ▸ h.1, hwo ▸ h.2.1, h.2.2⟩
  -- Step 1: `2 * W_K < W_kill` is forced by `w17_rect_kill_sound`!
  have h2WK_lt : 2 * W_K < W_kill := by
    by_contra hge; push Not at hge
    exact w17_rect_kill_sound hcard hJQ0 hcols_box hsub_rect V hV_le hV_need
      (fun k hk f hf0 hfV => by
        dsimp only [V] at hfV; split_ifs at hfV with hr
        · have hr' : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
          obtain ⟨q, hq⟩ := hK_prod_dvd k (by omega) f (fun F hF => by
            have h := hK_kept F hF (B.shift + k) hr' f hfV; rwa [Nat.add_sub_cancel_left] at h)
          have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
          have hP := hK_prod_w k
          have hmul := shape4_mul_eq hP.1 hq0
          have hfw : k * W_K ≤ linWeight 1 7 0 (shape4 f) := by
            rw [hq, ← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
          have hkw : k * W_kill ≤ 2 * (k * W_K) := by
            calc k * W_kill ≤ k * (2 * W_K) := Nat.mul_le_mul_left k hge
              _ = 2 * (k * W_K) := by ring
          omega
        · exfalso; simp at hfV; exact hf0 hfV)
      hchk
  -- Step 2: `∃ g ∈ ⋂_{ZP ∈ T'} ZP.comap genToGeo` with `g ≠ 0` and `W17(g) + 2 * W_K ≤ W_kill - 1`!
  have hex_g : ∃ g : GenJets, g ≠ 0 ∧ g ∈ (⨅ ZP ∈ T', ZP.comap genToGeo) ∧
      linWeight 1 7 0 (shape4 g) + 2 * W_K ≤ W_kill - 1 := by
    by_contra hno; push Not at hno
    let C_W := W_kill - 2 * W_K
    have hmin : ∀ g ∈ (⨅ ZP ∈ T', ZP.comap genToGeo), g ≠ 0 → C_W ≤ linWeight 1 7 0 (shape4 g) := by
      intro g hg hg0; have := hno g hg0 hg; omega
    exact w17_rect_kill_sound hcard hJQ0 hcols_box hsub_rect V hV_le hV_need
      (fun k hk f hf0 hfV => by
        dsimp only [V] at hfV; split_ifs at hfV with hr
        · have hr' : B.shift + k ∈ Finset.Icc (B.shift + 1) B.maxOrder :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr).2⟩
          obtain ⟨q, hq⟩ := hK_prod_dvd k (by omega) f (fun F hF => by
            have h := hK_kept F hF (B.shift + k) hr' f hfV; rwa [Nat.add_sub_cancel_left] at h)
          have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hq, h0, mul_zero])
          have hP := hK_prod_w k
          have hmul := shape4_mul_eq hP.1 hq0
          have hr7 := r7_symbolic_power_weight_bound_K1p (k := GenericField) T'
            (fun ZP => ZP.comap genToGeo)
            (fun ZP hZP => by have _ := (hT ZP (Finset.mem_filter.mp hZP).1).1; exact Ideal.IsPrime.comap genToGeo)
            (fun ZP hZP => by
              have hTi := hT ZP (Finset.mem_filter.mp hZP).1
              rw [height_comap_genToGeo_eq hTi.1, hTi.2.1])
            (W_b := 1) (W_j := 7) (W_t := 0) (C_W := C_W) (r := k)
            hmin hq0
            (fun ZP hZP => by
              have hZf := Finset.mem_filter.mp hZP
              have _ : ZP.IsPrime := (hT ZP hZf.1).1
              have _ : (ZP.comap genToGeo).IsPrime := Ideal.IsPrime.comap genToGeo
              have hsp := (hT ZP hZf.1).2.2 (B.shift + k) hr' f hfV (Ideal.IsPrime.comap genToGeo)
              rw [Nat.add_sub_cancel_left, hq] at hsp
              unfold MemSymbolicPower at hsp ⊢
              rw [map_mul] at hsp
              have hu : IsUnit (algebraMap GenJets (Localization.AtPrime (ZP.comap genToGeo))
                  (K_gen.map (fun p => p ^ k)).prod) :=
                IsLocalization.map_units (Localization.AtPrime (ZP.comap genToGeo))
                  (⟨(K_gen.map (fun p => p ^ k)).prod, hK_prod_notMem k ZP hZP⟩ : (ZP.comap genToGeo).primeCompl)
              obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hu
              have hmul_m := Ideal.mul_mem_left _ v hsp
              rwa [← mul_assoc, hv, one_mul] at hmul_m)
          have hfw : linWeight 1 7 0 (shape4 f) = k * W_K + linWeight 1 7 0 (shape4 q) := by
            rw [hq, ← hP.2]; unfold linWeight; rw [hmul.1, hmul.2.1]; omega
          have hdecomp : k * W_kill = 2 * (k * W_K) + k * C_W := by
            have h1 : W_kill = 2 * W_K + C_W := by dsimp only [C_W]; omega
            calc k * W_kill = k * (2 * W_K + C_W) := by rw [h1]
              _ = 2 * (k * W_K) + k * C_W := by ring
          omega
        · exfalso; simp at hfV; exact hf0 hfV)
      hchk
  obtain ⟨g, hg0, hg_mem, hg_w⟩ := hex_g
  -- Factor `g` in UFD `GenJets` and clear denominators of each irreducible factor to `Row 4`!
  let fac_ms := UniqueFactorizationMonoid.factors g
  obtain ⟨u_fac, hu_fac⟩ := UniqueFactorizationMonoid.factors_prod hg0
  have hfac_irr : ∀ p ∈ fac_ms.toList, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hp)
  have hclear_list : ∀ l : List GenJets, (∀ p ∈ l, Irreducible p) →
      ∃ fs : List (Row 4),
        (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum = linWeight 1 7 0 (shape4 l.prod) ∧
        Associated (fs.map toGen).prod l.prod := by
    intro l; induction l with
    | nil =>
      intro _
      refine ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_, Associated.refl 1⟩
      simp [shape4_one, linWeight]
    | cons p tl ih =>
      intro hi
      have hp_irr := hi p List.mem_cons_self
      obtain ⟨F, u, hF_irr, hu0, hF_eq, _, hF_sh⟩ := clearDenom_irred_genToRow4 hp_irr
      obtain ⟨fs', hfs'_irr, hfs'_sum, hfs'_ass⟩ := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
      have hu_unit : IsUnit (MvPolynomial.C u : GenJets) :=
        (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hF_ass : Associated (toGen F) p := by
        rw [hF_eq, mul_comm]
        exact (associated_mul_unit_right p _ hu_unit).symm
      have htoGen_irr : Irreducible (toGen F) := hF_ass.symm.irreducible hp_irr
      have htl_ne : tl.prod ≠ 0 := by
        apply List.prod_ne_zero
        intro h0; exact (hi 0 (List.mem_cons_of_mem _ h0)).ne_zero rfl
      have hmul := shape4_mul_eq hp_irr.ne_zero htl_ne
      refine ⟨F :: fs', ?_, ?_, ?_⟩
      · intro G hG; rcases List.mem_cons.mp hG with rfl | hG'
        · exact ⟨hF_irr, htoGen_irr⟩
        · exact hfs'_irr G hG'
      · rw [List.map_cons, List.sum_cons, List.prod_cons, hF_sh, hfs'_sum]
        unfold linWeight; rw [hmul.1, hmul.2.1]; omega
      · rw [List.map_cons, List.prod_cons, List.prod_cons]
        exact hF_ass.mul_mul hfs'_ass
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_ass⟩ := hclear_list fac_ms.toList hfac_irr
  have hprod_eq : fac_ms.toList.prod = fac_ms.prod := Multiset.prod_toList fac_ms
  have hass_g : Associated (fs.map toGen).prod g := by
    rw [hprod_eq] at hfs_ass
    exact hfs_ass.trans ⟨u_fac, hu_fac⟩
  have hshape_g : shape4 (fac_ms.toList.prod) = shape4 g := by
    rw [hprod_eq]
    have hfac_ne : fac_ms.prod ≠ 0 := fun h0 => hg0 (by rw [← hu_fac, h0, zero_mul])
    have hu_ne : (u_fac : GenJets) ≠ 0 := u_fac.isUnit.ne_zero
    have hmul := shape4_mul_eq hfac_ne hu_ne
    rw [hu_fac] at hmul
    have hu_sh : shape4 (u_fac : GenJets) = ⟨0, 0, 0⟩ := by
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp u_fac.isUnit
      have hv0 : v ≠ 0 := fun h0 => one_ne_zero (by rw [← hv, h0, mul_zero])
      have hm := shape4_mul_eq hu_ne hv0; rw [hv, shape4_one] at hm
      rcases hsu : shape4 (u_fac : GenJets) with ⟨bu, ju, tu⟩
      rw [hsu] at hm; simp only at hm; congr <;> omega
    rcases hs1 : shape4 fac_ms.prod with ⟨b1, j1, t1⟩
    rcases hs2 : shape4 g with ⟨b2, j2, t2⟩
    rw [hs1, hs2, hu_sh] at hmul; simp only at hmul; congr <;> omega
  refine ⟨fs, hfs_irr, by rw [hfs_sum, hshape_g]; exact hg_w, fun ZP hZP => ?_⟩
  by_cases hK_hit : ∃ F ∈ K_fac, toGeneric F ∈ ZP
  · exact Or.inl hK_hit
  · right
    push Not at hK_hit
    have hZP' : ZP ∈ T' := Finset.mem_filter.mpr ⟨hZP, hK_hit⟩
    have hZp : ZP.IsPrime := (hT ZP hZP).1
    have hle : (⨅ ZP' ∈ T', ZP'.comap genToGeo) ≤ ZP.comap genToGeo := iInf₂_le ZP hZP'
    have hg_in : genToGeo g ∈ ZP := hle hg_mem
    obtain ⟨u, hu⟩ := hass_g.symm
    have hprod_in : (fs.map toGeneric).prod ∈ ZP := by
      have hmap_prod : genToGeo (fs.map toGen).prod = (fs.map toGeneric).prod := by
        rw [map_list_prod, List.map_map]
        congr 1; exact List.map_congr_left fun F _ => genToGeo_toGen F
      rw [← hmap_prod, ← hu, map_mul]
      exact Ideal.mul_mem_right _ ZP hg_in
    have hmem_l : ∃ q ∈ fs.map toGeneric, q ∈ ZP := by
      by_contra hall; push Not at hall
      have : ∀ l : List GeoJets, (∀ q ∈ l, q ∉ ZP) → l.prod ∉ ZP := by
        intro l; induction l with
        | nil => intro _; exact hZp.one_notMem
        | cons a tl ihtl =>
          intro h; rw [List.prod_cons]
          intro hmem
          rcases hZp.mem_or_mem hmem with ha | htl
          · exact h a List.mem_cons_self ha
          · exact ihtl (fun q hq => h q (List.mem_cons_of_mem _ hq)) htl
      exact this (fs.map toGeneric) hall hprod_in
    obtain ⟨_, hq_mem, hq_in⟩ := hmem_l
    obtain ⟨F, hF_mem, rfl⟩ := List.mem_map.mp hq_mem
    exact ⟨F, hF_mem, hq_in⟩

/-- **`8K@60` Joint `W17` Extraction with Pre-Extracted Kept Factors (`∑ W17(fs) + 2*∑ W17(K_fac) ≤ 1143`)!** -/
theorem w17_extract_8K60_with_factors {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 60)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B (toGen F)) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K60_RECT ∧
      ∀ ZP ∈ T, (∃ F ∈ K_fac, toGeneric F ∈ ZP) ∨ (∃ F ∈ fs, toGeneric F ∈ ZP) :=
  w17_extract_kept_surfaces_with_factors B (Q0 := 9199) (W_kill := 1144)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K60)
    (by decide) T hT K_fac hK_irr hK_pw hK_kept

/-- **`8K@30` Joint `W17` Extraction with Pre-Extracted Kept Factors (`∑ W17(fs) + 2*∑ W17(K_fac) ≤ 766`)!** -/
theorem w17_extract_8K30_with_factors {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 30)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B (toGen F)) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
        2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K30_RECT ∧
      ∀ ZP ∈ T, (∃ F ∈ K_fac, toGeneric F ∈ ZP) ∨ (∃ F ∈ fs, toGeneric F ∈ ZP) :=
  w17_extract_kept_surfaces_with_factors B (Q0 := 9199) (W_kill := 767)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K30)
    (by decide) T hT K_fac hK_irr hK_pw hK_kept

/-- **`8K@60` `W17` Kept-Surface Extraction (`≤ 1143`)!** -/
theorem w17_extract_8K60 {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 60)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K60_RECT ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP :=
  w17_extract_kept_surfaces B (Q0 := 9199) (W_kill := 1144)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K60)
    (by decide) T hT

/-- **`8K@30` `W17` Kept-Surface Extraction (`≤ 766`)!** -/
theorem w17_extract_8K30 {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨10667, 4667, 1390⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank8000.jetColumns8000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank8000.symCount8000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank8000.layerNeed8000) (hB_sh : B.shift = 30)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_8K30_RECT ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP :=
  w17_extract_kept_surfaces B (Q0 := 9199) (W_kill := 767)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank8000.jetColumns8000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns8000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_8K30)
    (by decide) T hT

/-- **`24K@22` `W17` Kept-Surface Extraction (`≤ 600`)!** -/
theorem w17_extract_24K22 {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hB_box : B.box = ⟨32160, 13920, 4320⟩) (hB_cols : B.cols = Koala6978.Jet4.Row4Bank24000.jetColumns24000)
    (hB_sym : B.symCount = Koala6978.Jet4.Row4Bank24000.symCount24000)
    (hB_need : B.layerNeed = Koala6978.Jet4.Row4Bank24000.layerNeed24000) (hB_sh : B.shift = 22)
    (T : Finset (Ideal GeoJets))
    (hT : ∀ ZP ∈ T, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B ZP) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F)) ∧
      (fs.map fun F => linWeight 1 7 0 (shape F)).sum ≤ WMAX_24K22_RECT ∧
      ∀ ZP ∈ T, ∃ F ∈ fs, toGeneric F ∈ ZP :=
  w17_extract_kept_surfaces B (Q0 := 28799) (W_kill := 601)
    (by rw [hB_cols, hB_sym]; exact Koala6978.Jet4.Row4Bank24000.jetColumns24000_card)
    (by rw [hB_box]; decide)
    (fun b0 j0' t0 hb hj ht => by
      rw [hB_cols]; rw [hB_box] at hj ht; exact box4Finset_subset_jetColumns24000 hb hj ht)
    (by rw [hB_box, hB_sym, hB_need, hB_sh]; exact w17_rect_kill_24K22)
    (by decide) T hT

/-- Bridge from `IsGeoKeptSurface B W` to `IsKeptSurface B W` for any minimal prime `W` of `(F, Q)`
    with `(shape F).b * (shape Q).b < K1.p`! -/
theorem isKeptSurface_of_geoKept_of_pair {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F Q : Row 4}
    (hF : Irreducible F) (htF : 0 < (shape F).t) (hndvd : ¬ F ∣ Q)
    (hprod_lt : (shape F).b * (shape Q).b < K1.p)
    {W : Ideal GeoJets} (hWm : (intersectionIdeal F Q).IsMinimalPrime W)
    (hgeo : IsGeoKeptSurface B W) :
    W.height = 2 ∧ IsKeptSurface B W := by
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hWht : W.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hWm
  obtain ⟨hloc, _⟩ := cutCycle_bounds_77 hF htF hndvd
  have hlen_lt : cycleLength (intersectionIdeal F Q) W hWm.isPrime < (K1.p : ℕ∞) :=
    lt_of_le_of_lt (hloc W hWm).2.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
  have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt
  refine ⟨hWht, fun r hr P hPU _ => ?_⟩
  exact mem_symPow_comap_of_vanishesTo hWm.isPrime hWht hlen_cm (hgeo r hr P hPU)

/-- Helper: `hasseDeriv` of `f^k * R` lies in `W` for all `multiOrder α < k` when `f ∈ W`! -/
private theorem vanishesTo_pow_mul_of_mem {W : Ideal GeoJets} {f R : GeoJets} (hfW : f ∈ W) :
    ∀ k : ℕ, VanishesTo W (f ^ k * R) k := by
  intro k
  have hf1 : VanishesTo W f 1 := fun α hα => by
    have hα0 : α = 0 := by
      ext i; by_contra hi
      have h1 : 1 ≤ α.sum (fun _ c => c) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      omega
    subst hα0; rwa [Koala6978.Jet4.AlgGeo.hasseDeriv_zero]
  have hpow : VanishesTo W (f ^ k) k := by
    simpa [mul_one] using Koala6978.Jet4.AlgGeo.vanishesTo_pow hf1 k
  have hR0 : VanishesTo W R 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  simpa [add_zero] using Koala6978.Jet4.AlgGeo.vanishesTo_mul hpow hR0

/-- If `IsKeptFactor B (toGen F)` and `toGeneric F ∈ W`, then `IsGeoKeptSurface B W`! -/
theorem isGeoKeptSurface_of_keptFactor {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {F : Row 4} (hk : IsKeptFactor B (toGen F))
    {W : Ideal GeoJets} (hFW : toGeneric F ∈ W) :
    IsGeoKeptSurface B W := by
  intro r hr P hPU
  obtain ⟨R, hR⟩ := hk r hr P hPU
  have hgeoP : genToGeo P = toGeneric F ^ (r - B.shift) * genToGeo R := by
    rw [hR, map_mul, map_pow, genToGeo_toGen]
  rw [hgeoP]
  exact vanishesTo_pow_mul_of_mem hFW (r - B.shift)

private theorem inBox_of_supp_eq_r {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) {r : ℕ} (hr : r ∈ Finset.Icc 1 B.maxOrder)
    {P : GenJets} (hPU : P ∈ B.U r) {Q : Row 4} (hsupp : Q.support = P.support) :
    InBox (shape Q) B.box := by
  refine ⟨?_, ?_, ?_⟩
  · change Q.totalDegree ≤ B.box.b
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).1
  · change indexDegree Q ≤ B.box.j
    unfold indexDegree
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.1
  · change Q.degreeOf 3 ≤ B.box.t
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (B.hcols_box m (B.hsupp r hr P hPU (hsupp ▸ hm))).2.2

/-- Direct `¬ IsGeoKeptSurface B_out W` cut extraction (`ZERO` `cycleLength < K1.p` needed!). -/
theorem not_isGeoKeptSurface_cut_rung {Γ : Finset K} {s : K → Polynomial K}
    (B_out : Bank4Data Γ s) {W : Ideal GeoJets} (hnot : ¬ IsGeoKeptSurface B_out W) :
    ∃ Q_Z : Row 4, InBox (shape Q_Z) B_out.box ∧ toGeneric Q_Z ∉ W ∧
      ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) (B_out.shift + 1) := by
  unfold IsGeoKeptSurface at hnot; push Not at hnot
  obtain ⟨r, hr, P, hPU, hnotv⟩ := hnot
  have hr_lo := (Finset.mem_Icc.mp hr).1
  have hr_hi := (Finset.mem_Icc.mp hr).2
  have hP0 : P ≠ 0 := fun h0 => hnotv (by rw [h0, map_zero]; intro α _; rw [map_zero]; exact W.zero_mem)
  obtain ⟨Q_orig, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, hQord⟩ := B_out.hclear r (Finset.mem_Icc.mpr ⟨by omega, hr_hi⟩) P hPU hP0
  have hQbox : InBox (shape Q_orig) B_out.box :=
    inBox_of_supp_eq_r B_out (Finset.mem_Icc.mpr ⟨by omega, hr_hi⟩) hPU hQsupp
  have hnotv_Q : ¬ VanishesTo W (toGeneric Q_orig) (r - B_out.shift) := by
    intro hv; apply hnotv
    have hqeq : toGeneric Q_orig = MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c) * genToGeo P := by
      rw [← genToGeo_toGen, hQgen, map_mul]
      unfold genToGeo; rw [MvPolynomial.map_C]
      rfl
    have hc_ne : algebraMap (Polynomial Geom) GeoField c ≠ 0 := by
      have h1 : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
        fun h0 => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (by simpa using h0))
      have h2 : algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c) ≠ 0 :=
        fun h0 => h1 ((algebraMap GenericField GeoField).injective (by simpa using h0))
      exact h2
    intro α hα
    have h1 := hv α hα
    have hC_hd : hasseDeriv α (MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c) * genToGeo P) =
        MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c) * hasseDeriv α (genToGeo P) := by
      ext u
      rw [coeff_hasseDeriv, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_hasseDeriv, mul_left_comm]
    rw [hqeq, hC_hd] at h1
    have h2 := Ideal.mul_mem_left W (MvPolynomial.C (algebraMap (Polynomial Geom) GeoField c)⁻¹) h1
    rwa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h2
  obtain ⟨α, hα_lt, hα_not, _, _⟩ := exists_minimal_proper_hasse_cut hnotv_Q
  let Q_Z := hasseDeriv α Q_orig
  have hhd_eq : toGeneric Q_Z = hasseDeriv α (toGeneric Q_orig) :=
    Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) α Q_orig
  have hsupp_Z : ∀ m ∈ Q_Z.support, m + α ∈ Q_orig.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
    rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
  have hbox_Z : InBox (shape Q_Z) B_out.box := by
    refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
    · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp_Z m hm)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h1
      exact (Nat.le_add_right _ _).trans (h1.trans hQbox.1)
    · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp_Z m hm)
      rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)] at h1
      exact (Nat.le_add_right _ _).trans (h1.trans hQbox.2.1)
    · change Q_Z.degreeOf 3 ≤ B_out.box.t
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      exact (by simp : m 3 ≤ (m + α) 3).trans
        ((Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp_Z m hm)).trans
          (by rw [← MvPolynomial.degreeOf_eq_sup]; exact hQbox.2.2))
  refine ⟨Q_Z, hbox_Z, by rwa [hhd_eq], fun γ hγ m hm => ?_⟩
  have hcomm : K1_13.shiftJet Q_Z (extend (s γ)) = hasseDeriv α (K1_13.shiftJet Q_orig (extend (s γ))) :=
    shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) α Q_orig
  rw [hcomm] at hm
  have hma : m + α ∈ (K1_13.shiftJet Q_orig (extend (s γ))).support := by
    rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
    rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
  have hge := hQord γ hγ (m + α) hma
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hge
  unfold multiOrder at hα_lt; omega

/-! ### Section 2: Pair Surface Cut, `uniq_sing`, & 4-Mode Unified Rung Handler -/

/-- Helper: `atJet (lowerFlow q) S = 0` from `atJet (liftLower q) S = 0`. -/
private theorem atJet_lowerFlow_eq_zero_r {q : Row 3} {S : Polynomial Geom}
    (hq : atJet (liftLower q) S = 0) : atJet (lowerFlow q) S = 0 := by
  let f_aux : Row 4 := MvPolynomial.X 3 - MvPolynomial.C (Polynomial.hasseDeriv 3 S)
  have haux0 : atJet f_aux S = 0 := by simp [f_aux, atJet, K1_13.jet]
  have haux_reg : K1_13_7.RegularAt f_aux S := by
    unfold K1_13_7.RegularAt
    have hpd : MvPolynomial.pderiv (3 : Fin 4) f_aux = 1 := by simp [f_aux, MvPolynomial.pderiv_X]
    rw [hpd]; simp [atJet]
  exact eval_lowerFlow (f := f_aux) haux0 haux_reg ((eval_liftLower q S).symm.trans hq)

/-- Helper: monotonic `bvpPoly_allowed3` keeping `{M k}` opaque to prevent unfolding `Finset.range 133442`. -/
private theorem bvpPoly_allowed3_mono_r {p : Shape} {g : Row 4} {c : BJHCap}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    {M k : ℕ} (hk : M ≤ k + 5)
    (h1 : (bjhLiftedCap p k).1 ≤ c.1) (h2 : (bjhLiftedCap p k).2.1 ≤ c.2.1) (h3 : (bjhLiftedCap p k).2.2 ≤ c.2.2)
    (x a : K) : ∀ m ∈ (bvpPoly M g k x a).support, Allowed3 c m :=
  fun m hm => allowed3_mono h1 h2 h3 (bvpPoly_allowed3 hp ht hG hk x a m hm)

/-- Helper: for any minimal prime `W` of `intersectionIdeal F Q` (`Irreducible F`, `0 < (shape F).t`,
    `¬ F ∣ Q`, `(shape F).b * (shape Q).b < K1.p`), proves `W.height = 2` and extracts `Q_Z` in `B_out.box`
    from `¬ IsKeptSurface B_out W`! -/
theorem exists_surface_cut_of_pair {Γ : Finset K} {s : K → Polynomial K}
    (B_out : Bank4Data Γ s) {F Q : Row 4}
    (hF : Irreducible F) (htF : 0 < (shape F).t) (hndvd : ¬ F ∣ Q)
    (hprod_lt : (shape F).b * (shape Q).b < K1.p)
    {W : Ideal GeoJets} (hWm : (intersectionIdeal F Q).IsMinimalPrime W)
    (hnot_kept : ¬ IsKeptSurface B_out W) :
    W.height = 2 ∧
    ∃ Q_Z : Row 4, InBox (shape Q_Z) B_out.box ∧ toGeneric Q_Z ∉ W ∧
      ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) (B_out.shift + 1) := by
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hWht : W.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hWm
  obtain ⟨hloc, _⟩ := cutCycle_bounds_77 hF htF hndvd
  have hlen_lt : cycleLength (intersectionIdeal F Q) W hWm.isPrime < (K1.p : ℕ∞) :=
    lt_of_le_of_lt (hloc W hWm).2.2 (ENat.natCast_lt_natCast.mpr hprod_lt)
  have hlen_cm := cycleLength_comap_map_lt_p hWm hlen_lt
  exact ⟨hWht, not_isKeptSurface_cut B_out hWm.isPrime hWht hlen_cm hnot_kept⟩

private theorem one_le_affineDegree_of_dim_two_r (P : K1_13_6_3.JetIdeal) (hP : P ≠ ⊤)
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

/-- **Unique-Mark Singular Component Bound (`uniq_sing_card_le`):**
    At most `bf * bf` marks can lie on components `W ∈ MinPrimes(F, separant F)` that each hit `≤ 1` mark! -/
theorem uniq_sing_card_le {Γ Γ_u : Finset K} {s : K → Polynomial K}
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (ht_lt : t1 < K1.p)
    (huniq : ∀ γ ∈ Γ_u, ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ_u, W ≤ markIdeal (extend (s γ')) → γ' = γ) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5)
    Γ_u.card ≤ bf * bf := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5)
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hproper_sep : ¬ F ∣ separant F := by
    intro hdvd; obtain ⟨R, hR⟩ := hdvd
    have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
    have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
    rw [← hR] at hdeg
    have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
    dsimp only [shape] at h1 hdeg ht1 ⊢; omega
  obtain ⟨hloc, hsum_le⟩ := cutCycle_bounds_77 hF ht1 hproper_sep
  let S := (intersectionIdeal F (separant F)).minimalPrimesFinset
  have hcard_le_S : Γ_u.card ≤ S.card := by
    choose W_of hW_in hW_le hW_u using huniq
    have hinj : Set.InjOn (fun γ => if h : γ ∈ Γ_u then W_of γ h else ⊥) (Γ_u : Set K) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe] at ha hb
      simp only [dite_eq_left ha, dite_eq_left hb] at heq
      have hle_b : W_of a ha ≤ markIdeal (extend (s b)) := heq ▸ hW_le b hb
      exact (hW_u a ha b hb hle_b).symm
    have hsub : Γ_u.image (fun γ => if h : γ ∈ Γ_u then W_of γ h else ⊥) ⊆ S := by
      intro W hW; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hW
      simp only [dite_eq_left hγ]; exact hW_in γ hγ
    calc Γ_u.card
        = (Γ_u.image (fun γ => if h : γ ∈ Γ_u then W_of γ h else ⊥)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hS_le : S.card ≤ (shape F).b * (shape (separant F)).b := by
    have hQ : (S.card : ℚ) ≤ ((shape F).b * (shape (separant F)).b : ℕ) := by
      calc (S.card : ℚ)
          = ∑ _ ∈ S, (1 : ℚ) := by simp
        _ ≤ ∑ W ∈ S, (K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) W : ℚ) *
              MvPolynomial.affineDegree W := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hWm := Ideal.mem_minimalPrimesFinset.mp hW
            have hfin : cycleLength (intersectionIdeal F (separant F)) W hWm.isPrime ≠ ⊤ :=
              ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hloc W hWm).2.2
            have hl1 : (1 : ℕ) ≤ K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) W := by
              unfold K1_13_6_3.cycleWeight
              rw [dite_eq_left hWm.isPrime]
              have hpos := (hloc W hWm).2.1
              have h1 := ENat.toNat_le_toNat hpos hfin
              simpa using h1
            have hl1q : (1 : ℚ) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal F (separant F)) W : ℚ) := by
              exact_mod_cast hl1
            have hd1 : (1 : ℚ) ≤ MvPolynomial.affineDegree W :=
              one_le_affineDegree_of_dim_two_r W hWm.isPrime.ne_top (hloc W hWm).1
            nlinarith
        _ ≤ ((shape F).b * (shape (separant F)).b : ℕ) := hsum_le
    exact_mod_cast hQ
  have hsh_s := shape_separant_le hF_box
  have hbF : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
  have hbs : (shape (separant F)).b ≤ bf := hsh_s.1.trans (by dsimp only [bf, pb]; omega)
  exact hcard_le_S.trans (hS_le.trans (Nat.mul_le_mul hbF hbs))

/-- **Unified Rung BVP Core (`rung_bvp_core_77`):**
    Handles BOTH Mode 0 (`Q₁ = Q_sm, we_in = 1`) AND Mode 1 (`Q₁ = Q_in, we_in = we`) in ONE theorem! -/
theorem rung_bvp_core_77 {w_msg : I → K} {Γ Γ_lo : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_lo ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hno_sing_r1 : (j1 = 3 ∧ t1 = 1) → ∀ γ ∈ Γ_lo, atJet (separant F) (extend (s γ)) ≠ 0)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {c1 : BJHCap} (hch1 : Chamber3 c1) (hc1_t0 : c1.2.2 = 0)
    (hQ₁_box : (shape Q₁).b ≤ c1.1 ∧ (shape Q₁).j ≤ c1.2.1)
    {c_out : BJHCap} (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    {we_in lZ_out : ℕ} (hwe : 1 ≤ we_in) (hlZ : 1 ≤ lZ_out)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_lo, ∃ W ∈ Surfaces_in, W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_lo, W ≤ markIdeal (extend (s γ))) →
      (we_in : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_out.1 ∧ (shape Q_W).j ≤ c_out.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_lo, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) lZ_out) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    Γ_lo.card ≤
      bvpTerm c0 c1 c2_s c_out c4_u (we_in * lZ_out) +
      cdivNat (bjhMixFast c0 c1 c2_s c_out c0) (13824 * we_in * lZ_out) +
      cdivNat (bjhMixFast c0 c1 c2_s c_out c_out) (13824 * we_in) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let p_f : Shape := ⟨pb, j1, t1⟩
  let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
  let c4b : BJHCap := bjhLiftedCap p_f 133437
  let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩
  have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
  have hch_4b : Chamber3 c4b := by
    unfold c4b bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_f.t) / 2)) ((4 + 133437 * (p_f.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch_4s2 : Chamber3 c4_s2 := by
    unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch4 : Chamber3 c4_u := ⟨by
    have h1 := hch_4b.1; have h2 := hch_4s2.1; dsimp only [c4_u]; omega, by
    have h1 := hch_4b.2; have h2 := hch_4s2.2; dsimp only [c4_u]; omega⟩
  have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
  have hF_all : ∀ m ∈ (oldEmbedding (toGeneric F)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hF_box.1.trans (by dsimp only [c0, bf, pb]; omega), hF_box.2.1.trans (by dsimp only [c0, jf]; omega), hF_box.2.2⟩
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0 ⊢; rw [hc1_t0]
  have hQ₁_all : ∀ m ∈ (oldEmbedding (toGeneric Q₁)).support, Allowed3 c1 m := fun m hm => by
    rw [← hc1_eq]
    exact row4_allowed3_of_box (⟨hQ₁_box.1, hQ₁_box.2, le_rfl⟩ : InBox (shape Q₁) ⟨c1.1, c1.2.1, (shape Q₁).t⟩) m hm
  have hc_out_eq : (c_out.1, c_out.2.1, 0) = c_out := by
    rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0 ⊢; rw [hc_out_t0]
  have hmL : Messages6977 w_msg Γ_lo s := hm.mono hsub
  have hb := bkk_4cut_bvp_5D_gen hmL F Q₁ hF ht1 hproper₁ hch0 hch1 hch2 hch_out hch4 hch0 hch_out
    hc2_coords hF_all hQ₁_all Surfaces_in hSurf_sub hSurf_cov true true true (Nat.mul_pos hwe hlZ) hwe
    (fun W hWin hWhit => by
      obtain ⟨hwlen, Q_W, hQb, hQj, hQnot, hQord⟩ := hW_cut W hWin hWhit
      have hWm := hSurf_sub hWin
      have hWp := (Ideal.mem_minimalPrimesFinset.mp hWm).isPrime
      have hQ_all : ∀ m ∈ (oldEmbedding (toGeneric Q_W)).support, Allowed3 c_out m := fun m hm => by
        rw [← hc_out_eq]
        exact row4_allowed3_of_box (⟨hQb, hQj, le_rfl⟩ : InBox (shape Q_W) ⟨c_out.1, c_out.2.1, (shape Q_W).t⟩) m hm
      refine ⟨we_in, toGeneric Q_W, hwe, hwlen, hQnot, hQ_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
      · rw [evalAlg5_oldEmbedding_5d]
        exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_5d (hQord γ hγ hWM) hlZ)
      · by_cases hvan : VanishesTo C4 (toGeneric Q_W) lZ_out
        · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
          have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
          have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
          have hFC4 : toGeneric F ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
          refine ⟨lZ_out, hlZ, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
          by_cases hsepC : toGeneric (separant F) ∈ C4
          · by_cases hj3t1 : j1 = 3 ∧ t1 = 1
            · obtain ⟨γ0, hγ0, hC4le⟩ := hC4hit
              exact absurd (K1_13_6_1.mem_markIdeal.mp (hC4le hsepC)) (hno_sing_r1 hj3t1 γ0 hγ0)
            · rcases sing_prime_dichotomy hmL hF hF_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit hFC4 hsepC with
                ⟨γ₀, hγ₀, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
              · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
              · have hg_box : InBox (shape (separant^[k] F)) p_f := by
                  have h1 := shape_iter_separant_le hF_box k
                  exact ⟨h1.1.trans (by dsimp only [p_f, pb]; omega), h1.2.1.trans (by dsimp only [p_f]; omega),
                    h1.2.2.trans (by dsimp only [p_f]; omega)⟩
                have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] F)))).support, Allowed3 c0 m := by
                  have hs := shape_separant_le hg_box
                  exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_f, pb]; omega),
                    hs.2.1.trans (by dsimp only [c0, jf, p_f]; omega), hs.2.2⟩
                right; left; refine ⟨rfl, separant^[k] F, hskC, hsk1_not,
                  flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
                  fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hg_box (by omega : 133442 ≤ 133437 + 5)
                    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
                  hsep_s1,
                  fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
                  fun hfalse => absurd hfalse (by decide)⟩
              · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                  have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                  exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
                by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
                · have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                    have hs := shape_separant_le hlf_box
                    exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                      hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
                  right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                    flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                    fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y,
                    hsep_s2,
                    fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                    fun hfalse => absurd hfalse (by decide)⟩
                · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ _ hC4M =>
                    K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                  have h0 := row4_allowed3_of_box hlf_box m hm
                  have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                    unfold c4_s2 bjhLiftedCap; dsimp only
                    have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                    have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                      (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                    exact ⟨hB, hJ⟩
                  exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · -- Regular `separant F ∉ C4` → `bvpPoly` on `F`!
            have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
            have hsep_F : ∀ m ∈ (oldEmbedding (toGeneric (separant F))).support, Allowed3 c0 m := by
              have hs := shape_separant_le hF_box
              exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, pb]; omega),
                hs.2.1.trans (by dsimp only [c0, jf]; omega), hs.2.2⟩
            right; left; refine ⟨rfl, F, hFC4, hsepC,
              flow_allowed3_of_box hF_p (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
              fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hF_p (by omega : 133442 ≤ 133437 + 5)
                (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
              hsep_F,
              fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hFC4),
              fun hfalse => absurd hfalse (by decide)⟩
        · unfold VanishesTo at hvan; push Not at hvan
          obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
          refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
            Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
          · have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) :=
              Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_W
            rw [← hhd]
            have hsupp : ∀ m ∈ (hasseDeriv β Q_W).support, m + β ∈ Q_W.support := fun m hm => by
              rw [MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
              rw [MvPolynomial.mem_support_iff]; intro h0; exact hm (by rw [h0, mul_zero])
            have hbox : InBox (shape (hasseDeriv β Q_W)) ⟨c_out.1, c_out.2.1, (shape Q_W).t⟩ := by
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
            intro m hm; rw [← hc_out_eq]; exact row4_allowed3_of_box hbox m hm
          · have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
            have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) :=
              Koala6978.Jet4.AlgGeo.hasseDeriv_map (f := K1_13_6.genericCoeffs) β Q_W
            rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
            apply atJet_eq_zero_of_orderAt_5d (r := lZ_out - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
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
  unfold bvpTerm
  simp only [↓reduceIte, errors6977, incidenceGap6977] at hb ⊢
  rw [show 13824 * we_in * lZ_out = 13824 * (we_in * lZ_out) by ring]
  exact hb

/-- **Unified `z_sep` Bound (`rung_zsep_77`):**
    Bounds marks on `Surfaces_in ⊆ MinPrimes(F, Q₁)` where `toGeneric g_sep ∉ W` and `atJet g_sep (s γ) = 0`
    for some `g_sep` in `c0_sep` (`separant F` or `separant^[k+1] F`)!
    Matches `z_sep` in BOTH Mode 2 (`we_in = we`) AND Mode 3 (`we_in = 1`)! -/
theorem rung_zsep_77 {w_msg : I → K} {Γ Γ_sep : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_sep ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (hj_lt : j1 < K1.p)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hj3t1 : ¬ (j1 = 3 ∧ t1 = 1))
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {c1 : BJHCap} (hch1 : Chamber3 c1) (hc1_t0 : c1.2.2 = 0)
    (hQ₁_box : (shape Q₁).b ≤ c1.1 ∧ (shape Q₁).j ≤ c1.2.1)
    {we_in : ℕ} (hwe : 1 ≤ we_in)
    (Surfaces_in : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_in ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (Γ_W : Ideal GeoJets → Finset K)
    (hΓW_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ_sep)
    (hSurf_cov : ∀ γ ∈ Γ_sep, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (hW_sep : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      (we_in : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ g_sep : Row 4, (shape g_sep).b ≤ max (max b1 j1 - 1) (max (j1 - 3) 4) ∧
        (shape g_sep).j ≤ max (j1 - 3) 4 ∧ toGeneric g_sep ∉ W ∧
        ∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → atJet g_sep (extend (s γ)) = 0) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    Γ_sep.card ≤
      bvpTerm c0 c1 c2_s c0_sep c4_u we_in +
      cdivNat (bjhMixFast c0 c1 c2_s c0_sep c0) (13824 * we_in) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let c0 : BJHCap := (bf, jf, 0)
  let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let p_f : Shape := ⟨pb, j1, t1⟩
  let p_s2 : Shape := ⟨max pb (j1 + 1), j1 + 1, 1⟩
  let c4b : BJHCap := bjhLiftedCap p_f 133437
  let c4_s2 : BJHCap := bjhLiftedCap p_s2 133437
  let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
  have hch0 : Chamber3 c0 := ⟨by dsimp only [c0, jf]; omega, by dsimp only [c0, bf, jf, pb]; omega⟩
  have hch_sep : Chamber3 c0_sep := ⟨by dsimp only [c0_sep]; omega, by dsimp only [c0_sep]; omega⟩
  have hch2 : Chamber3 c2_s := ⟨by dsimp only [c2_s, jf]; omega, by dsimp only [c2_s, bf, jf]; omega⟩
  have hp_f : K1_13_7_1.Chamber p_f := ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩
  have hp_s2 : K1_13_7_1.Chamber p_s2 := ⟨by dsimp only [p_s2]; omega, by dsimp only [p_s2]; omega⟩
  have hch_4b : Chamber3 c4b := by
    unfold c4b bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_f.t) / 2)) ((4 + 133437 * (p_f.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch_4s2 : Chamber3 c4_s2 := by
    unfold c4_s2 bjhLiftedCap Chamber3; dsimp only
    have hmin := min_le_right (min (1 + 133437) ((2 + 133437 * p_s2.t) / 2)) ((4 + 133437 * (p_s2.j - 2)) / 4)
    exact ⟨by omega, le_max_right _ _⟩
  have hch4 : Chamber3 c4_u := ⟨by
    have h1 := hch_4b.1; have h2 := hch_4s2.1; dsimp only [c4_u]; omega, by
    have h1 := hch_4b.2; have h2 := hch_4s2.2; dsimp only [c4_u]; omega⟩
  have hc2_coords : 4 ≤ c2_s.2.1 ∧ 1 ≤ c2_s.2.2 ∧ c2_s.2.1 ≤ c2_s.1 := by dsimp only [c2_s, bf, jf]; omega
  have hF_all : ∀ m ∈ (oldEmbedding (toGeneric F)).support, Allowed3 c0 m :=
    row4_allowed3_of_box ⟨hF_box.1.trans (by dsimp only [c0, bf, pb]; omega), hF_box.2.1.trans (by dsimp only [c0, jf]; omega), hF_box.2.2⟩
  have hc1_eq : (c1.1, c1.2.1, 0) = c1 := by rcases c1 with ⟨a, b, c⟩; dsimp only at hc1_t0 ⊢; rw [hc1_t0]
  have hQ₁_all : ∀ m ∈ (oldEmbedding (toGeneric Q₁)).support, Allowed3 c1 m := fun m hm => by
    rw [← hc1_eq]
    exact row4_allowed3_of_box (⟨hQ₁_box.1, hQ₁_box.2, le_rfl⟩ : InBox (shape Q₁) ⟨c1.1, c1.2.1, (shape Q₁).t⟩) m hm
  have hmS : Messages6977 w_msg Γ_sep s := hm.mono hsub
  have hb := bkk_4cut_bvp_5D_gen_sub hmS F Q₁ hF ht1 hproper₁ hch0 hch1 hch2 hch_sep hch4 hch0 hch0
    hc2_coords hF_all hQ₁_all Surfaces_in hSurf_sub Γ_W hΓW_sub hSurf_cov true true false hwe le_rfl
    (fun W hWin hWhit => by
      obtain ⟨hwlen, g_sep, hgb, hgj, hgnot, hgon⟩ := hW_sep W hWin hWhit
      have hWm := hSurf_sub hWin
      have hg_all : ∀ m ∈ (oldEmbedding (toGeneric g_sep)).support, Allowed3 c0_sep m :=
        row4_allowed3_of_box (⟨hgb, hgj, le_rfl⟩ : InBox (shape g_sep) ⟨c0_sep.1, c0_sep.2.1, (shape g_sep).t⟩)
      refine ⟨we_in, toGeneric g_sep, hwe, hwlen, hgnot, hg_all, fun γ hγ hWM => ?_, fun C4 hC4m hC4hit => ?_⟩
      · rw [evalAlg5_oldEmbedding_5d]; exact K1_13_6_1.mem_markIdeal.mpr (hgon γ hγ hWM)
      · have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
        have hcl_C4 : (1 : ℕ∞) ≤ cycleLength (W ⊔ Ideal.span {toGeneric g_sep}) C4 hC4p :=
          K1_13_6_3_6.length_pos hC4p (Ideal.mem_minimalPrimesFinset.mp hC4m).le
        have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
        have hFC4 : toGeneric F ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
        refine ⟨1, le_rfl, hcl_C4, Or.inl ⟨by omega, ?_⟩⟩
        by_cases hsepC : toGeneric (separant F) ∈ C4
        · have hC4hit_sep : ∃ γ₀ ∈ Γ_sep, C4 ≤ markIdeal (extend (s γ₀)) := by
            obtain ⟨γ₀, hγ₀, hle⟩ := hC4hit
            exact ⟨γ₀, hΓW_sub W hWin hγ₀, hle⟩
          rcases sing_prime_dichotomy hmS hF hF_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit_sep hFC4 hsepC with
            ⟨γ₀, hγ₀, huniq⟩ | ⟨_, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
          · obtain ⟨γ₁, hγ₁, hle₁⟩ := hC4hit
            have hγeq : γ₁ = γ₀ := huniq γ₁ (hΓW_sub W hWin hγ₁) hle₁
            exact Or.inl ⟨rfl, γ₁, hγ₁, fun γ' hγ' hle' => (huniq γ' (hΓW_sub W hWin hγ') hle').trans hγeq.symm⟩
          · have hg_box : InBox (shape (separant^[k] F)) p_f := by
              have h1 := shape_iter_separant_le hF_box k
              exact ⟨h1.1.trans (by dsimp only [p_f, pb]; omega), h1.2.1.trans (by dsimp only [p_f]; omega),
                h1.2.2.trans (by dsimp only [p_f]; omega)⟩
            have hsep_s1 : ∀ m ∈ (oldEmbedding (toGeneric (separant (separant^[k] F)))).support, Allowed3 c0 m := by
              have hs := shape_separant_le hg_box
              exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_f, pb]; omega),
                hs.2.1.trans (by dsimp only [c0, jf, p_f]; omega), hs.2.2⟩
            right; left; refine ⟨rfl, separant^[k] F, hskC, hsk1_not,
              flow_allowed3_of_box hg_box (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
              fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hg_box (by omega : 133442 ≤ 133437 + 5)
                (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
              hsep_s1,
              fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hskC),
              fun hfalse => absurd hfalse (by decide)⟩
          · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
              have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
              exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
            by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
            · have hsep_s2 : ∀ m ∈ (oldEmbedding (toGeneric (separant (lowerFlow q_C)))).support, Allowed3 c0 m := by
                have hs := shape_separant_le hlf_box
                exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, p_s2, pb]; omega),
                  hs.2.1.trans (by dsimp only [c0, jf, p_s2]; omega), hs.2.2⟩
              right; left; refine ⟨rfl, lowerFlow q_C, hlfC, hsep_lf_not,
                flow_allowed3_of_box hlf_box (by dsimp only [c2_s, bf, jf, p_s2, pb]; omega) (by dsimp only [c2_s, jf, p_s2]; omega),
                fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
                  (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) x y,
                hsep_s2,
                fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hlfC),
                fun hfalse => absurd hfalse (by decide)⟩
            · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ _ hC4M =>
                K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
              have h0 := row4_allowed3_of_box hlf_box m hm
              have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                unfold c4_s2 bjhLiftedCap; dsimp only
                have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                  (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                exact ⟨hB, hJ⟩
              exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
        · have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
          have hsep_F : ∀ m ∈ (oldEmbedding (toGeneric (separant F))).support, Allowed3 c0 m := by
            have hs := shape_separant_le hF_box
            exact row4_allowed3_of_box ⟨hs.1.trans (by dsimp only [c0, bf, pb]; omega),
              hs.2.1.trans (by dsimp only [c0, jf]; omega), hs.2.2⟩
          right; left; refine ⟨rfl, F, hFC4, hsepC,
            flow_allowed3_of_box hF_p (by dsimp only [c2_s, bf, jf, p_f, pb]; omega) (by dsimp only [c2_s, jf, p_f]; omega),
            fun x y => bvpPoly_allowed3_mono_r hp_f ht1_ge hF_p (by omega : 133442 ≤ 133437 + 5)
              (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) x y,
            hsep_F,
            fun γ _ hC4M => K1_13_6_1.mem_markIdeal.mp (hC4M hFC4),
            fun hfalse => absurd hfalse (by decide)⟩)
  unfold bvpTerm
  simp only [↓reduceIte, Bool.false_eq_true, add_zero, errors6977, incidenceGap6977] at hb ⊢
  exact hb

/-- Helper: marks on `Γ_F` with `atJet (separant F) = 0` when `j1 = 3 ∧ t1 = 1` have card `≤ b1`. -/
theorem row1_pad_bound_77 {w_msg : I → K} {Γ Γ_r1 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_r1 ⊆ Γ)
    {F : Row 4} {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t) (hj_lt : j1 < K1.p)
    (hj3t1 : j1 = 3 ∧ t1 = 1)
    (hsep : ∀ γ ∈ Γ_r1, atJet (separant F) (extend (s γ)) = 0) :
    Γ_r1.card ≤ b1 := by
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1
    (lt_of_le_of_lt (hF_box.2.2.trans (by dsimp only; omega)) hj_lt)
  have hsep_sh := shape_separant_le hF_box
  have hsep_j0 : (shape (separant F)).j = 0 := by have := hsep_sh.2.1; dsimp only at this; omega
  exact (subcase2c_row1_bound hm (separant F) hsep_ne hsep_j0 Γ_r1 hsub hsep).trans
    (by have := hsep_sh.1; dsimp only at this; omega)

/-- Helper: `atJet P S = 0 → OrderAt P S 1`. -/
private theorem orderAt_one_of_atJet_zero {P : Row 4} {S : Polynomial Geom} (h0 : atJet P S = 0) :
    OrderAt P S 1 := fun m hm => by
  by_contra hlt
  have hm0 : m = 0 := by
    ext i; by_contra hi
    have : 1 ≤ m.sum fun _ c => c := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact (Nat.pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega
  subst hm0
  have hev : atJet P S = (K1_13.shiftJet P S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    clear h0 hm hlt
    induction P using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  exact MvPolynomial.mem_support_iff.mp hm (hev ▸ h0)

/-- **Helper `rung_ni_c1_77`:** Bounds marks covered by non-invariant components `Surfaces_ni1 ⊆ MinPrimes(F, Q_sm)`
    with `atJet (separant F) ≠ 0`, matching `ni_c1 = bvpTerm c0 c_sm c2 c_sm c4b 1 + bvpTerm c0 c_sm c2 c3p c4b 1`! -/
theorem rung_ni_c1_77 {w_msg : I → K} {Γ Γ_ni1 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni1 ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_ni1, atJet F (extend (s γ)) = 0)
    (hsep_ne : ∀ γ ∈ Γ_ni1, atJet (separant F) (extend (s γ)) ≠ 0)
    {Q_sm : Row 4} (hproper_sm : ¬ F ∣ Q_sm) {q_sm : Shape}
    (hq_pos : 1 ≤ q_sm.b ∧ 1 ≤ q_sm.j) (hq_ch : q_sm.j ≤ q_sm.b) (hQ_box : InBox (shape Q_sm) q_sm)
    (hQ_on : ∀ γ ∈ Γ_ni1, atJet Q_sm (extend (s γ)) = 0)
    (hprod_lt : max b1 j1 * q_sm.b < K1.p)
    (Surfaces_ni1 : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_ni1 ⊆ (intersectionIdeal F Q_sm).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_ni1, ∃ W ∈ Surfaces_ni1, W ≤ markIdeal (extend (s γ)))
    (hni : ∀ W ∈ Surfaces_ni1, ¬ Invariant F W) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c_sm : BJHCap := (q_sm.b, q_sm.j, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    Γ_ni1.card ≤ bvpTerm c0 c_sm c2 c_sm c4b 1 + bvpTerm c0 c_sm c2 c3p c4b 1 := by
  classical
  dsimp only
  let pb := max b1 j1; let p_f : Shape := ⟨pb, j1, t1⟩
  let S_keep := (intersectionIdeal F Q_sm).minimalPrimesFinset \ Surfaces_ni1
  have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
  have hmN : Messages6977 w_msg Γ_ni1 s := hm.mono hsub
  have hb := bkk_4cut_gen_5D_bvp_cov hmN F hF ht1 (p_f := p_f) (p_g := p_f)
    ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩ ht1_ge hF_p hon
    Q_sm hproper_sm hq_pos hq_ch hQ_box (l₁ := 1) le_rfl true false true
    (fun γ hγ => by simp only [↓reduceIte]; exact orderAt_one_of_atJet_zero (hQ_on γ hγ))
    (fun _ => hprod_lt) (q_sm.b, q_sm.j, 0) ⟨by dsimp only; omega, hq_ch⟩ rfl hq_pos (lZ := 1) le_rfl S_keep
    (fun _ => ⟨rfl, rfl, fun _ => rfl⟩)
    (fun _ => ⟨fun _ => rfl, fun W hW _ _ => by
      have h1 := ((cutCycle_bounds_77 hF ht1 hproper_sm).1 W (Ideal.mem_minimalPrimesFinset.mp hW)).2.1
      simpa only [Nat.cast_one] using h1⟩)
    (fun γ hγ => by
      obtain ⟨W, hWin, hWle⟩ := hSurf_cov γ hγ
      exact ⟨W, hSurf_sub hWin, fun hs => (Finset.mem_sdiff.mp hs).2 hWin, hWle⟩)
    (fun _ => F)
    (fun W hWm hnot hhit => by
      obtain ⟨γ0, hγ0, hWle0⟩ := hhit
      refine ⟨hF_p, (Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)),
        fun hsepW => hsep_ne γ0 hγ0 (K1_13_6_1.mem_markIdeal.mp (hWle0 hsepW)),
        fun γ hγ _ => ⟨hon γ hγ, hsep_ne γ hγ⟩⟩)
    (fun W hWm hnot _ _ => by
      have hWin : W ∈ Surfaces_ni1 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact Or.inr ⟨rfl, rfl, hni W hWin⟩)
  simpa only [↓reduceIte, mul_one, Bool.not_true, Bool.false_and, Bool.false_eq_true, add_zero] using hb

/-- **Helper `rung_ni_c2_nos2_77`:** Bounds marks on `Surfaces_ni2 ⊆ MinPrimes(F, Q_in)` cut by `Q_sm ∉ W`
    (`cycleLength ≥ we`), matching `ni_c2 = bvpTerm c0 c_in c2 c_sm c4b we + cdivNat (bjhMixFast c0 c_in c2 c_sm c_sm) (13824 * we)`! -/
theorem rung_ni_c2_nos2_77 {w_msg : I → K} {Γ Γ_ni2 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_ni2 ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_ni2, atJet F (extend (s γ)) = 0)
    {Q_in Q_sm : Row 4} (hproper_in : ¬ F ∣ Q_in) {q_in : Shape}
    (hq_pos : 1 ≤ q_in.b ∧ 1 ≤ q_in.j) (hq_ch : q_in.j ≤ q_in.b) (hQ_box : InBox (shape Q_in) q_in)
    (hQ_in_on : ∀ γ ∈ Γ_ni2, atJet Q_in (extend (s γ)) = 0)
    {c_sm : BJHCap} (hch_sm : Chamber3 c_sm) (hc_sm_t0 : c_sm.2.2 = 0)
    (hc_sm_pos : 1 ≤ c_sm.1 ∧ 1 ≤ c_sm.2.1)
    (hQ_sm_box : (shape Q_sm).b ≤ c_sm.1 ∧ (shape Q_sm).j ≤ c_sm.2.1)
    (hQ_sm_on : ∀ γ ∈ Γ_ni2, atJet Q_sm (extend (s γ)) = 0)
    {we : ℕ} (hwe : 1 ≤ we)
    (Surfaces_ni2 : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_ni2 ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset)
    (hSurf_cov : ∀ γ ∈ Γ_ni2, ∃ W ∈ Surfaces_ni2, W ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_spec : ∀ W ∈ Surfaces_ni2, (∃ γ ∈ Γ_ni2, W ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of W)) ⟨max b1 j1, j1, t1⟩ ∧
      toGeneric (g_of W) ∈ W ∧ toGeneric (separant (g_of W)) ∉ W ∧
      ∀ γ ∈ Γ_ni2, W ≤ markIdeal (extend (s γ)) →
        atJet (g_of W) (extend (s γ)) = 0 ∧ atJet (separant (g_of W)) (extend (s γ)) ≠ 0)
    (hW_spec : ∀ W (hWin : W ∈ Surfaces_ni2), (∃ γ ∈ Γ_ni2, W ≤ markIdeal (extend (s γ))) →
      (we : ℕ∞) ≤ cycleLength (intersectionIdeal F Q_in) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      toGeneric Q_sm ∉ W) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c_in : BJHCap := (q_in.b, q_in.j, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    Γ_ni2.card ≤
      bvpTerm c0 c_in c2 c_sm c4b we +
      cdivNat (bjhMixFast c0 c_in c2 c_sm c_sm) (13824 * we) := by
  classical
  dsimp only
  let pb := max b1 j1; let p_f : Shape := ⟨pb, j1, t1⟩
  let S_keep := (intersectionIdeal F Q_in).minimalPrimesFinset \ Surfaces_ni2
  have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
  have hmN : Messages6977 w_msg Γ_ni2 s := hm.mono hsub
  have hb := bkk_4cut_gen_5D_bvp_cov hmN F hF ht1 (p_f := p_f) (p_g := p_f)
    ⟨by dsimp only [p_f, pb]; omega, by dsimp only [p_f]; omega⟩ ht1_ge hF_p hon
    Q_in hproper_in hq_pos hq_ch hQ_box hwe false true true
    (fun γ hγ => by simp only [↓reduceIte]; exact orderAt_one_of_atJet_zero (hQ_in_on γ hγ))
    (fun h => absurd h (by decide)) c_sm hch_sm hc_sm_t0 hc_sm_pos
    (lZ := 1) le_rfl S_keep
    (fun h => absurd h (by decide))
    (fun _ => ⟨fun h => absurd h (by decide), fun W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_ni2 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact (hW_spec W hWin hhit).1⟩)
    (fun γ hγ => by
      obtain ⟨W, hWin, hWle⟩ := hSurf_cov γ hγ
      exact ⟨W, hSurf_sub hWin, fun hs => (Finset.mem_sdiff.mp hs).2 hWin, hWle⟩)
    g_of
    (fun W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_ni2 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hg_spec W hWin hhit)
    (fun W hWm hnot hhit _ => by
      have hWin : W ∈ Surfaces_ni2 := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact Or.inl ⟨rfl, Q_sm, hQ_sm_box.1, hQ_sm_box.2, (hW_spec W hWin hhit).2,
        fun γ hγ _ => orderAt_one_of_atJet_zero (hQ_sm_on γ hγ)⟩)
  simpa only [↓reduceIte, mul_one, Bool.false_eq_true, Bool.not_true, Bool.false_and, add_zero,
    Nat.sub_self, max_eq_left (Nat.zero_le 1)] using hb

private def bjhIE5 : List BJHCap → ℤ → BJHCap → ℤ
  | [], sgn, acc => sgn * Koala6978.Jet4.Case2C.bjhVolNumZ acc.1 acc.2.1 acc.2.2
  | c :: cs, sgn, acc => bjhIE5 cs (-sgn) acc + bjhIE5 cs sgn (Koala6978.Jet4.Case2C.bjhAdd acc c)

private instance : Std.Commutative Koala6978.Jet4.Case2C.bjhAdd :=
  ⟨fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by simp [Koala6978.Jet4.Case2C.bjhAdd]; omega⟩

private instance : Std.Associative Koala6978.Jet4.Case2C.bjhAdd :=
  ⟨fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by simp [Koala6978.Jet4.Case2C.bjhAdd]; omega⟩

private theorem bjhIE5_eq_sum (caps : Fin 5 → BJHCap) :
    ∀ (l : List (Fin 5)), l.Nodup → ∀ (sgn : ℤ) (acc : BJHCap),
      bjhIE5 (l.map caps) sgn acc =
        ∑ J ∈ l.toFinset.powerset,
          (if (l.toFinset.card - J.card) % 2 = 0 then sgn else -sgn) *
            let p := J.fold Koala6978.Jet4.Case2C.bjhAdd acc caps
            Koala6978.Jet4.Case2C.bjhVolNumZ p.1 p.2.1 p.2.2 := by
  intro l; induction l with
  | nil => intro _ sgn acc; simp [bjhIE5]
  | cons a l ih =>
    intro hnd sgn acc
    rw [List.nodup_cons] at hnd
    have ha_not : a ∉ l.toFinset := by simpa using hnd.1
    simp only [List.map_cons, bjhIE5, ih hnd.2 (-sgn) acc, ih hnd.2 sgn (Koala6978.Jet4.Case2C.bjhAdd acc (caps a))]
    have hpow : (insert a l.toFinset).powerset =
        l.toFinset.powerset ∪ l.toFinset.powerset.image (insert a) := Finset.powerset_insert _ _
    have hcard_ins : (insert a l.toFinset).card = l.toFinset.card + 1 := Finset.card_insert_of_notMem ha_not
    have hdisj : Disjoint l.toFinset.powerset (l.toFinset.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro S hS hIm
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hIm
      exact ha_not (Finset.mem_powerset.mp hS (Finset.mem_insert_self a J))
    have hinj : Set.InjOn (insert a) (l.toFinset.powerset : Set (Finset (Fin 5))) := by
      intro J1 hJ1 J2 hJ2 hEq
      have ha1 : a ∉ J1 := fun h => ha_not (Finset.mem_powerset.mp hJ1 h)
      have ha2 : a ∉ J2 := fun h => ha_not (Finset.mem_powerset.mp hJ2 h)
      rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, hEq]
    simp only [List.toFinset_cons]
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have hJle : J.card ≤ l.toFinset.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      have hpar : ((insert a l.toFinset).card - J.card) % 2 = (l.toFinset.card - J.card + 1) % 2 := by
        rw [hcard_ins]; congr 1; omega
      rw [hpar]; split_ifs with h1 h2 <;> try omega
      · simp
    · refine Finset.sum_congr rfl fun J hJ => ?_
      have haJ : a ∉ J := fun h => ha_not (Finset.mem_powerset.mp hJ h)
      have hpar : ((insert a l.toFinset).card - (insert a J).card) % 2 = (l.toFinset.card - J.card) % 2 := by
        rw [hcard_ins, Finset.card_insert_of_notMem haJ]; congr 1; omega
      rw [hpar, Finset.fold_insert haJ]
      have hcomm : ∀ S : Finset (Fin 5),
          Koala6978.Jet4.Case2C.bjhAdd (caps a) (S.fold Koala6978.Jet4.Case2C.bjhAdd acc caps) =
          S.fold Koala6978.Jet4.Case2C.bjhAdd (Koala6978.Jet4.Case2C.bjhAdd acc (caps a)) caps := fun S => by
        induction S using Finset.induction_on with
        | empty => simp [Koala6978.Jet4.Case2C.bjhAdd]; omega
        | @insert b S' hbS ihS =>
          rw [Finset.fold_insert hbS, Finset.fold_insert hbS, ← ihS]
          simp [Koala6978.Jet4.Case2C.bjhAdd]; omega
      rw [hcomm J]

private theorem bjhMixZ_eq_bjhIE5 (c0 c1 c2 c3 c4 : BJHCap) :
    Koala6978.Jet4.Case2C.bjhMixZ ![c0, c1, c2, c3, c4] = bjhIE5 [c0, c1, c2, c3, c4] 1 (0, 0, 0) := by
  let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
  have h1 := bjhIE5_eq_sum caps [0, 1, 2, 3, 4] (by decide) 1 (0, 0, 0)
  have hmap : ([0, 1, 2, 3, 4] : List (Fin 5)).map caps = [c0, c1, c2, c3, c4] := rfl
  have hfin : ([0, 1, 2, 3, 4] : List (Fin 5)).toFinset = Finset.univ := by decide
  rw [hmap, hfin] at h1
  rw [h1]; unfold Koala6978.Jet4.Case2C.bjhMixZ
  refine Finset.sum_congr rfl fun J _ => ?_
  have hsum : ∀ S : Finset (Fin 5),
      S.fold Koala6978.Jet4.Case2C.bjhAdd (0, 0, 0) caps = Koala6978.Jet4.Case2C.bjhSum S caps := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [Koala6978.Jet4.Case2C.bjhSum]
    | @insert a S' haS ihS =>
      rw [Finset.fold_insert haS, ihS]
      simp [Koala6978.Jet4.Case2C.bjhSum, Koala6978.Jet4.Case2C.bjhAdd, Finset.sum_insert haS]
  have hsgn : (-1 : ℤ) ^ (5 - J.card) = if (5 - J.card) % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd (5 - J.card) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ite_eq_left (by omega), show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [hk, ite_eq_right (by omega), pow_add, pow_mul]; norm_num
  rw [hsum J, Finset.card_univ, Fintype.card_fin, ← hsgn]

/-- Exact algebraic monotonicity of `bjhMixFast` in slot 2 (`c2`) when `c0.2.2 = c1.2.2 = c3.2.2 = 0`! -/
theorem bjhMixFast_mono_slot2 {b0 j0 b1 j1 b2 j2 b2' j2' h2 b3 j3 b4 j4 h4 : ℕ}
    (hb0 : j0 ≤ b0) (hb1 : j1 ≤ b1) (hb3 : j3 ≤ b3)
    (hb2 : b2 ≤ b2') (hj2 : j2 ≤ j2') :
    bjhMixFast (b0, j0, 0) (b1, j1, 0) (b2, j2, h2) (b3, j3, 0) (b4, j4, h4) ≤
      bjhMixFast (b0, j0, 0) (b1, j1, 0) (b2', j2', h2) (b3, j3, 0) (b4, j4, h4) := by
  rw [Koala6978.Jet4.Subcase2bBudgets.bjhMixFast_eq, Koala6978.Jet4.Subcase2bBudgets.bjhMixFast_eq]
  unfold Koala6978.Jet4.Case2C.bjhMix
  apply Int.toNat_le_toNat
  have hdiff :
      Koala6978.Jet4.Case2C.bjhMixZ ![(b0, j0, 0), (b1, j1, 0), (b2', j2', h2), (b3, j3, 0), (b4, j4, h4)] -
      Koala6978.Jet4.Case2C.bjhMixZ ![(b0, j0, 0), (b1, j1, 0), (b2, j2, h2), (b3, j3, 0), (b4, j4, h4)] =
      2304 * (h4 : ℤ) * j0 * j1 * j3 * ((b2' : ℤ) - b2) +
      (2304 * ((b0 : ℤ) - j0) * h4 * j1 * j3 + 2304 * ((b1 : ℤ) - j1) * h4 * j0 * j3 +
       2304 * ((b3 : ℤ) - j3) * h4 * j0 * j1 + 2688 * h4 * j0 * j1 * j3) * ((j2' : ℤ) - j2) := by
    rw [bjhMixZ_eq_bjhIE5, bjhMixZ_eq_bjhIE5]
    dsimp only [bjhIE5, Koala6978.Jet4.Case2C.bjhAdd, Koala6978.Jet4.Case2C.bjhVolNumZ]
    push_cast; ring
  have hnn : 0 ≤
      2304 * (h4 : ℤ) * j0 * j1 * j3 * ((b2' : ℤ) - b2) +
      (2304 * ((b0 : ℤ) - j0) * h4 * j1 * j3 + 2304 * ((b1 : ℤ) - j1) * h4 * j0 * j3 +
       2304 * ((b3 : ℤ) - j3) * h4 * j0 * j1 + 2688 * h4 * j0 * j1 * j3) * ((j2' : ℤ) - j2) := by
    have hd0 : (0 : ℤ) ≤ (b0 : ℤ) - j0 := by omega
    have hd1 : (0 : ℤ) ≤ (b1 : ℤ) - j1 := by omega
    have hd3 : (0 : ℤ) ≤ (b3 : ℤ) - j3 := by omega
    have hdb : (0 : ℤ) ≤ (b2' : ℤ) - b2 := by omega
    have hdj : (0 : ℤ) ≤ (j2' : ℤ) - j2 := by omega
    positivity
  linarith

theorem enxTerm_mono_slot2 {b0 j0 b1 j1 b2 j2 b2' j2' h2 b3 j3 b4 j4 h4 d : ℕ}
    (hb0 : j0 ≤ b0) (hb1 : j1 ≤ b1) (hb3 : j3 ≤ b3)
    (hb2 : b2 ≤ b2') (hj2 : j2 ≤ j2') :
    enxTerm (b0, j0, 0) (b1, j1, 0) (b2, j2, h2) (b3, j3, 0) (b4, j4, h4) d ≤
      enxTerm (b0, j0, 0) (b1, j1, 0) (b2', j2', h2) (b3, j3, 0) (b4, j4, h4) d := by
  unfold enxTerm cdivNat
  have h1 := bjhMixFast_mono_slot2 hb0 hb1 hb3 hb2 hj2 (h2 := h2) (b4 := b4) (j4 := j4) (h4 := h4)
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h1 _) 1)

/-- **Helper `rung_enx_main_77`:** Unified ENX handler for Modes 2 & 3 (both regular `g_of W = F`
    and non-cylindrical singular `g_of W = separant^[k] F` invariant non-continued surfaces
    in ONE single `bkk_4cut_gen_5D_enext_cov` call!). -/
theorem rung_enx_main_77 {w_msg : I → K} {Γ Γ_main : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_main ⊆ Γ)
    {F : Row 4} (hF : Irreducible F) {b1 j1 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hon : ∀ γ ∈ Γ_main, atJet F (extend (s γ)) = 0)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {q₁ : Shape}
    (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hq₁_b : q₁.b ≤ 35000) (hq₁_j : q₁.j ≤ 15000)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (hQ₁ord : ∀ γ ∈ Γ_main, OrderAt Q₁ (extend (s γ)) 1)
    (hprod_lt : max b1 j1 * q₁.b < K1.p)
    {c_out : BJHCap} (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000)
    {lZ : ℕ} (hlZ : 1 ≤ lZ) (hw_cap : 2 * max l₁ lZ ≤ 1000)
    (Surfaces_main : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_main ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (hnoS2 : ∀ W (hWin : W ∈ Surfaces_main), (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) →
      (l₁ : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime)
    (hSurf_cov : ∀ γ ∈ Γ_main, ∃ W ∈ Surfaces_main, W ≤ markIdeal (extend (s γ)))
    (g_of : Ideal GeoJets → Row 4)
    (hg_spec : ∀ W ∈ Surfaces_main, (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) →
      InBox (shape (g_of W)) ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ ∧
      toGeneric (g_of W) ∈ W ∧ toGeneric (separant (g_of W)) ∉ W ∧
      Invariant (g_of W) W ∧ toGeneric (K1_13_6.membershipTest (g_of W)) ∉ W ∧
      (∀ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ)) →
        atJet (g_of W) (extend (s γ)) = 0 ∧ atJet (separant (g_of W)) (extend (s γ)) ≠ 0) ∧
      (∀ C4 : Ideal GeoJets, (divisorIdeal W (K1_13_6.membershipTest (g_of W))).IsMinimalPrime C4 →
        Invariant (g_of W) C4 → ∀ γ ∈ Γ_main, ¬ C4 ≤ markIdeal (extend (s γ))))
    (hcut_bad : ∀ W ∈ Surfaces_main, (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) →
      ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c_out.1 ∧ (shape Q_Z).j ≤ c_out.2.1 ∧ toGeneric Q_Z ∉ W ∧
        ∀ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ)) → OrderAt Q_Z (extend (s γ)) lZ) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c4e_g : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669
    Γ_main.card ≤
      enxTerm c0 c1 c2_s c_out c4e_g (l₁ * lZ) +
      cdivNat (bjhMixFast c0 c1 c2_s c_out c_out) (13824 * l₁ * max 1 (lZ - 1)) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let p_f : Shape := ⟨pb, j1, t1⟩
  let p_g : Shape := ⟨max pb (j1 + 1), j1 + 1, t1⟩
  let S_keep := (intersectionIdeal F Q₁).minimalPrimesFinset \ Surfaces_main
  have hF_p : InBox (shape F) p_f := ⟨hF_box.1.trans (by dsimp only [p_f, pb]; omega), hF_box.2.1, hF_box.2.2⟩
  have hmN : Messages6977 w_msg Γ_main s := hm.mono hsub
  have hb := bkk_4cut_gen_5D_enext_cov hmN F hF ht1 (p_f := p_f) (p_g := p_g)
    ⟨by dsimp only [p_g, pb]; omega, by dsimp only [p_g]; omega⟩ ht1_ge hF_p hon
    Q₁ hproper₁ hq₁_pos hq₁_ch hQ₁_box hq₁_b hq₁_j hl₁ true
    (fun γ hγ => by simp only [↓reduceIte]; exact hQ₁ord γ hγ)
    c_out hch_out hc_out_t0 hc_out_pos
    hc_out_b hc_out_j hlZ hw_cap S_keep
    (fun ZP hZm _ _ => by
      have hZmin := Ideal.mem_minimalPrimesFinset.mp hZm
      have hle1 := ((cutCycle_bounds_77 hF ht1 hproper₁).1 ZP hZmin).2.2
      have hle2 : (shape F).b * (shape Q₁).b < K1.p :=
        (Nat.mul_le_mul hF_p.1 hQ₁_box.1).trans_lt hprod_lt
      exact K1_13_6_3_1_1.proof F Q₁ ZP hZmin (hle1.trans_lt (by exact_mod_cast hle2)))
    (fun _ W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_main := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hnoS2 W hWin hhit)
    (fun γ hγ => by
      obtain ⟨W, hWin, hWle⟩ := hSurf_cov γ hγ
      exact ⟨W, hSurf_sub hWin, fun hs => (Finset.mem_sdiff.mp hs).2 hWin, hWle⟩)
    g_of
    (fun W hWm hnot hhit => by
      have hWin : W ∈ Surfaces_main := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hg_spec W hWin hhit)
    (fun W hWm hnot hhit _ => by
      have hWin : W ∈ Surfaces_main := by by_contra hno; exact hnot (Finset.mem_sdiff.mpr ⟨hWm, hno⟩)
      exact hcut_bad W hWin hhit)
  dsimp only [p_f, p_g] at hb
  simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_and, add_zero] at hb
  have hc_out_eq : c_out = (c_out.1, c_out.2.1, 0) := by
    rcases c_out with ⟨a, b, c⟩; dsimp only at hc_out_t0; subst hc_out_t0; rfl
  let bg' := max (max pb (j1 + 1)) (max (j1 + 1 + 1) 5)
  let jg' := max (j1 + 1) 4
  have hb2_le : max bg' (jg' + 1) ≤ max bf (jf + 2) := by dsimp only [bg', jg', bf, jf, pb]; omega
  have hj2_le : jg' + 1 ≤ jf + 2 := by dsimp only [jg', jf]; omega
  have hbf_ge : jf ≤ bf := by dsimp only [bf, jf, pb]; omega
  have hcout_ge : c_out.2.1 ≤ c_out.1 := hch_out.2
  have h1 : enxTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bg' (jg' + 1), jg' + 1, 1) c_out
        (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669) (l₁ * lZ) ≤
      enxTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out
        (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669) (l₁ * lZ) := by
    rw [hc_out_eq]
    exact enxTerm_mono_slot2 hbf_ge hq₁_ch hcout_ge hb2_le hj2_le
  have h2 : cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bg' (jg' + 1), jg' + 1, 1) c_out c_out)
        (13824 * l₁ * max 1 (lZ - 1)) ≤
      cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out c_out)
        (13824 * l₁ * max 1 (lZ - 1)) := by
    rw [hc_out_eq]; unfold cdivNat
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
      (bjhMixFast_mono_slot2 hbf_ge hq₁_ch hcout_ge hb2_le hj2_le) _) 1)
  exact hb.trans (Nat.add_le_add h1 h2)

/-! ### Section 3: Unified 4-Mode Zero-`cAnc` Rung Handler & `G_230 \ T1 → 8K@60` Handler -/

/-- Helper: `checkFactorFailBox4Weff ... = true` implies `(we - 1) * symCount < layerNeed`. -/
private theorem mul_pred_lt_of_checkFactorFailBox4Weff {B J T b j t sym need M we : ℕ}
    (h : checkFactorFailBox4Weff B J T b j t sym need M we = true) :
    (we - 1) * sym < need := by
  unfold checkFactorFailBox4Weff at h
  dsimp only at h
  split_ifs at h with h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- Helper: if `ZP` is a height-2 prime containing `intersectionIdeal F Q` (`Irreducible F`, `¬ F ∣ Q`),
    then `ZP` is a minimal prime of `intersectionIdeal F Q`! -/
private theorem isMinimalPrime_intersection_of_height_two {F Q : Row 4}
    (hF : Irreducible F) (hndvd : ¬ F ∣ Q)
    {ZP : Ideal GeoJets} (hZp : ZP.IsPrime) (hZht : ZP.height = 2)
    (hFZ : toGeneric F ∈ ZP) (hQZ : toGeneric Q ∈ ZP) :
    (intersectionIdeal F Q).IsMinimalPrime ZP := by
  have _ : ZP.IsPrime := hZp
  have hle : intersectionIdeal F Q ≤ ZP := by
    rw [intersectionIdeal, Ideal.span_le]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hFZ
    · rw [Set.mem_singleton_iff.mp hx']; exact hQZ
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hle
  have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hndvd (hass.dvd.trans (had hrq))
  have hPht : P.height = 2 :=
    K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hPmin
  have hPeq : P = ZP := by
    by_contra hne
    have _ : P.IsPrime := hPmin.isPrime
    have hlt : P.height < ZP.height := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hPle hne)
    rw [hPht, hZht] at hlt; exact lt_irrefl _ hlt
  rwa [← hPeq]

/-- Helper: `¬ F ∣ separant F` when `Irreducible F`, `1 ≤ (shape F).t`, `(shape F).t < K1.p`. -/
private theorem not_dvd_separant_of_irred {F : Row 4} (hF : Irreducible F)
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p) : ¬ F ∣ separant F := by
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 ht_lt
  intro hdvd; obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
  dsimp only [shape] at h1 hdeg ht1 ⊢; omega

/-- Helper: `¬ F ∣ separant^[k] F` for `1 ≤ k < (shape F).t` when `Irreducible F` and `(shape F).t < K1.p`. -/
private theorem not_dvd_iter_separant_of_irred {F : Row 4} (hF : Irreducible F)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k < (shape F).t) (ht_lt : (shape F).t < K1.p) :
    ¬ F ∣ separant^[k] F := by
  have hne : separant^[k] F ≠ 0 := by
    have hdeg_pos : ∀ m, m ≤ (shape F).t → (separant^[m] F) ≠ 0 ∧ (shape (separant^[m] F)).t = (shape F).t - m := by
      intro m; induction m with
      | zero => intro _; exact ⟨hF.ne_zero, by simp⟩
      | succ n ih =>
        intro hn
        obtain ⟨hn0, hnt⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        have htpos : 1 ≤ (shape (separant^[n] F)).t := by omega
        have htlt : (shape (separant^[n] F)).t < K1.p := by omega
        refine ⟨separant_ne_zero_of_t_pos htpos htlt, ?_⟩
        have hle := (shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape (separant^[n] F)) (shape (separant^[n] F)))).2.2
        have hge : (shape (separant^[n] F)).t - 1 ≤ (shape (separant (separant^[n] F))).t := by
          -- Leading `X 3`-monomial survives `pderiv 3` because `t < K1.p`!
          set G := separant^[n] F
          have hG_deg : G.degreeOf 3 = (shape G).t := rfl
          have hG_pos : 0 < G.degreeOf 3 := by omega
          obtain ⟨m0, hm0_supp, hm0_3⟩ : ∃ m0 ∈ G.support, m0 3 = G.degreeOf 3 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            have hne_s : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hn0
            obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image G.support (fun s => s 3) hne_s
            exact ⟨m0, hm0, le_antisymm (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm0)
              (Finset.sup_le fun s hs => hmax s hs)⟩
          let m' : Fin 4 →₀ ℕ := m0 - Finsupp.single 3 1
          have hm'_add : m' + Finsupp.single 3 1 = m0 := by
            ext i; by_cases hi : i = 3
            · subst hi; simp [m']; omega
            · simp [m', Ne.symm hi]
          have hm'_supp : m' ∈ (separant G).support := by
            rw [MvPolynomial.mem_support_iff, separant, MvPolynomial.coeff_pderiv, hm'_add]
            have h3eq : m' 3 + 1 = m0 3 := by
              have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hm'_add; simpa using this
            have hmul_ne : (G.coeff m0) * ((m0 3 : ℕ) : Polynomial Geom) ≠ 0 := by
              refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm0_supp) ?_
              have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
              have _ : CharP (Polynomial Geom) K1.p :=
                charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
              intro h0
              have hdvd := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (m0 3)).mp h0
              have hlt' : m0 3 < K1.p := by omega
              exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
            rw [← h3eq] at hmul_ne
            simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hmul_ne
          have h3 : m' 3 = (shape G).t - 1 := by simp [m', hm0_3, hG_deg]
          change (shape G).t - 1 ≤ (separant G).degreeOf 3
          rw [← h3, MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'_supp
        have hle' : (shape (separant (separant^[n] F))).t ≤ (shape (separant^[n] F)).t - 1 := hle
        omega
    exact (hdeg_pos k (by omega)).1
  intro hdvd; obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h0 => hne (by rw [hR, h0, mul_zero])
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
  rw [← hR] at hdeg
  have h1 := (shape_iter_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F)) k).2.2
  dsimp only [shape] at h1 hdeg hk1 hk_lt ⊢; omega

/-- **Unified ENX-Mode Core (`rung_enx_mode_core_77`):**
    Handles the exact 9-way mark partition for BOTH Mode 2 (`useNi2 = true, Q₁ = Q_in, we_in = we`)
    and Mode 3 (`useNi2 = false, Q₁ = Q_230, we_in = 1`)! -/
private theorem rung_enx_mode_core_77 {w_msg : I → K} {Γ Γ_lo : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_lo ⊆ Γ)
    (B_out : Bank4Data Γ s)
    {c_out : BJHCap} (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift ≤ 100)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (regOnly : Bool)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γ_lo, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_ndvd230 : ¬ F ∣ Q_230)
    (hQ230_on : if regOnly then (F, separant F) ∈ BadPairs ∧ K1_13.TrueWeightLE (separant F) 2000000000 ∧
        ∀ γ ∈ Γ_lo, atJet (separant F) (extend (s γ)) ≠ 0 → atJet Q_230 (extend (s γ)) = 0
      else ∀ γ ∈ Γ_lo, atJet Q_230 (extend (s γ)) = 0)
    {b1 j1 t1 : ℕ} (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163)
    {Q₁ : Row 4} (hproper₁ : ¬ F ∣ Q₁) {q₁ : Shape}
    (hq₁_pos : 1 ≤ q₁.b ∧ 1 ≤ q₁.j) (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (shape Q₁) q₁)
    (hq₁_b : q₁.b ≤ 35000) (hq₁_j : q₁.j ≤ 15000)
    {we_in : ℕ} (hwe : 1 ≤ we_in) (hwe_le : we_in ≤ 400)
    (useNi2 : Bool) (hno_ni2 : useNi2 = false → Q₁ = Q_230)
    (skipMain : Bool)
    (Surfaces_lo : Finset (Ideal GeoJets))
    (hSurf_sub : Surfaces_lo ⊆ (intersectionIdeal F Q₁).minimalPrimesFinset)
    (S_hi_rem : Finset (Ideal GeoJets))
    (hShi_sub : S_hi_rem ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset)
    (hShi_spec : ∀ W ∈ S_hi_rem, IsKeptSurface B_out W ∧
      (toGeneric Q_230 ∈ W ∨ (regOnly = true ∧ (F, separant F) ∈ BadPairs ∧ toGeneric (separant F) ∈ W)) ∧
      (∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3)))
    (hSurf_cov : ∀ γ ∈ Γ_lo,
      (∃ W ∈ Surfaces_lo, W ≤ markIdeal (extend (s γ))) ∨
      (∃ W ∈ S_hi_rem, W ≤ markIdeal (extend (s γ)) ∧
        ∀ h : (∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ W ∧
          toGeneric (separant (separant^[k] F)) ∉ W),
          atJet (separant (separant^[Classical.choose h] F)) (extend (s γ)) ≠ 0))
    (hskip : skipMain = true → ∀ W ∈ Surfaces_lo, IsKeptSurface B_out W)
    (hW_spec : ∀ W (hWin : W ∈ Surfaces_lo),
      (we_in : ℕ∞) ≤ cycleLength (intersectionIdeal F Q₁) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      (toGeneric Q_230 ∈ W → ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3))) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
    let c230 : BJHCap := (308, 129, 0)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    let c4e_g : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669
    let lZ_out := B_out.shift + 1
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (gOf : Ideal GeoJets → Row 4),
      Γ_keep ⊆ Γ_lo ∧ S_keep ⊆ Surfaces_lo ∪ S_hi_rem ∧
      (Γ_lo \ Γ_keep).card ≤
        (if skipMain then 0 else
          enxTerm c0 c1 c2_s c_out c4e_g (we_in * lZ_out) +
          cdivNat (bjhMixFast c0 c1 c2_s c_out c_out) (13824 * we_in * max 1 (lZ_out - 1))) +
        (bvpTerm c0 c230 c2 c230 c4b 1 + bvpTerm c0 c230 c2 c3p c4b 1) +
        (if useNi2 then bvpTerm c0 c1 c2 c230 c4b we_in + cdivNat (bjhMixFast c0 c1 c2 c230 c230) (13824 * we_in) else 0) +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308)) +
        (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
        (bvpTerm c0 c1 c2_s c0_sep c4_u we_in + cdivNat (bjhMixFast c0 c1 c2_s c0_sep c0) (13824 * we_in)) +
        singNiKCost b1 j1 t1 c0 +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
        bf * bf + b1 ∧
      (∀ W ∈ S_keep, IsKeptSurface B_out W ∧
        (toGeneric Q_230 ∈ W ∨ (regOnly = true ∧ (F, separant F) ∈ BadPairs ∧ toGeneric (separant F) ∈ W)) ∧
        InBox (shape (gOf W)) ⟨b1, j1, t1⟩ ∧ toGeneric (gOf W) ∈ W ∧ toGeneric (separant (gOf W)) ∉ W ∧
        Invariant (gOf W) W ∧ toGeneric (K1_13_6.membershipTest (gOf W)) ∉ W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (gOf W)) (extend (s γ)) ≠ 0 ∧
        ∀ C : K1_13_6_3.JetIdeal,
          (divisorIdeal W (K1_13_6.membershipTest (gOf W))).IsMinimalPrime C → Invariant (gOf W) C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  dsimp only
  let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
  let lZ_out := B_out.shift + 1
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hprod_lt1 : max b1 j1 * q₁.b < K1.p := by
    have h1 : max b1 j1 ≤ 1143 := by omega
    have h2 : 1143 * 35000 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hq₁_b) h2
  have hprod_lt230 : max b1 j1 * 308 < K1.p := by
    have h1 : max b1 j1 ≤ 1143 := by omega
    have h2 : 1143 * 308 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 308 h1) h2
  have hprod_lt_sing : max b1 j1 * max (max b1 j1) (max (j1 + 1) 5) < K1.p := by
    have h1 : max b1 j1 ≤ 1143 := by omega
    have h2 : max (max b1 j1) (max (j1 + 1) 5) ≤ 1143 := by omega
    have h3 : 1143 * 1143 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hon_all : ∀ γ ∈ Γ_lo, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    rcases hSurf_cov γ hγ with ⟨W, hWin, hWle⟩ | ⟨W, hWin, hWle, _⟩
    · exact K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).le
        (Ideal.subset_span (Or.inl rfl))))
    · exact K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hShi_sub hWin)).le
        (Ideal.subset_span (Or.inl rfl))))
  have hQ₁_of_surf : ∀ {γ : K} {W : Ideal GeoJets}, W ∈ Surfaces_lo → W ≤ markIdeal (extend (s γ)) →
      atJet Q₁ (extend (s γ)) = 0 := fun hWin hWle =>
    K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).le
      (Ideal.subset_span (Or.inr (Set.mem_singleton _)))))
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hheight_inter : ∀ {Q : Row 4}, ¬ F ∣ Q → ∀ {W : Ideal GeoJets},
      (intersectionIdeal F Q).IsMinimalPrime W → W.height = 2 := fun {Q} hndvd {W} hWm => by
    have hrel : IsRelPrime (toGeneric F) (toGeneric Q) := by
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
        (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
      intro r hrf hrq hr
      obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
      have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
        apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
      rcases hF.dvd_iff.mp (had hrf) with hu | hass
      · exact ha.not_isUnit hu
      · exact hndvd (hass.dvd.trans (had hrq))
    exact K1_13_6_1_2.pair_height
      (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
      hrel hWm
  have hW_ht (W : Ideal GeoJets) (hWin : W ∈ Surfaces_lo) : W.height = 2 :=
    hheight_inter hproper₁ (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin))
  have hW_cut (W : Ideal GeoJets) (hWin : W ∈ Surfaces_lo) (hnk : ¬ IsKeptSurface B_out W) :
      ∃ Q_Z : Row 4, (shape Q_Z).b ≤ c_out.1 ∧ (shape Q_Z).j ≤ c_out.2.1 ∧ toGeneric Q_Z ∉ W ∧
        ∀ γ ∈ Γ, OrderAt Q_Z (extend (s γ)) lZ_out := by
    obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
      exists_surface_cut_of_pair B_out hF ht1 hproper₁
        ((Nat.mul_le_mul (hF_box.1.trans (le_max_left _ _)) hQ₁_box.1).trans_lt hprod_lt1)
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)) hnk
    exact ⟨Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot, hQord⟩
  -- Step 1: Split off `Γ_r1` when `j1 = 3 ∧ t1 = 1`!
  let Γ_r1 := if j1 = 3 ∧ t1 = 1 then Γ_lo.filter fun γ => atJet (separant F) (extend (s γ)) = 0 else ∅
  let Γ' := Γ_lo \ Γ_r1
  have hΓ_r1_card : Γ_r1.card ≤ b1 := by
    dsimp only [Γ_r1]; split_ifs with hj3t1
    · exact row1_pad_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF_box ht1 hj_lt hj3t1
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    · simp
  have hΓ'_sub : Γ' ⊆ Γ := Finset.sdiff_subset.trans hsub
  have hΓ'_lo : Γ' ⊆ Γ_lo := Finset.sdiff_subset
  have hlo_le : Γ_lo.card ≤ Γ'.card + Γ_r1.card := by
    have h1 : Γ_lo ⊆ Γ' ∪ Γ_r1 := fun γ hγ => by
      by_cases hr : γ ∈ Γ_r1
      · exact Finset.mem_union_right _ hr
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hr⟩)
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  -- Helper predicate: `IsCont H W γ` (`H` continued on `W` at `γ`)
  let IsCont (H : Row 4) (W : Ideal GeoJets) (γ : K) : Prop :=
    toGeneric (K1_13_6.membershipTest H) ∈ W ∨
      ∃ C : K1_13_6_3.JetIdeal,
        toGeneric (K1_13_6.membershipTest H) ∉ W ∧
        (divisorIdeal W (K1_13_6.membershipTest H)).IsMinimalPrime C ∧
        Invariant H C ∧ C ≤ markIdeal (extend (s γ))
  -- Helper: canonical `g_of W` for each `W ∈ Surfaces_lo`
  -- Regular `W` (`separant F ∉ W`): `g_of W = F`.
  -- Non-cylindrical singular `W`: `g_of W = separant^[k] F` for chosen `1 ≤ k < t(F)` with `separant^[k] F ∈ W, separant^[k+1] F ∉ W`.
  let IsNonCylSing (W : Ideal GeoJets) : Prop :=
    toGeneric (separant F) ∈ W ∧
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧
      toGeneric (separant^[k] F) ∈ W ∧ toGeneric (separant (separant^[k] F)) ∉ W
  let kOf (W : Ideal GeoJets) : ℕ :=
    if h : IsNonCylSing W then Classical.choose h.2 else 0
  let gOf (W : Ideal GeoJets) : Row 4 :=
    if toGeneric (separant F) ∉ W then F
    else if IsNonCylSing W then separant^[kOf W] F
    else F
  -- Define the 8 subsets of `Γ'`!
  let Γ_u := Γ'.filter fun γ =>
    ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ γ' ∈ Γ', W ≤ markIdeal (extend (s γ')) → γ' = γ
  let Γ_cyl := Γ'.filter fun γ =>
    ∃ W ∈ (intersectionIdeal F (separant F)).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ∀ m, toGeneric (liftLower (coeff3 F m)) ∈ W
  let Γ_zsep := Γ'.filter fun γ =>
    ∃ W ∈ Surfaces_lo, W ≤ markIdeal (extend (s γ)) ∧
      ((toGeneric (separant F) ∉ W ∧ atJet (separant F) (extend (s γ)) = 0) ∨
       (IsNonCylSing W ∧ atJet (separant (separant^[kOf W] F)) (extend (s γ)) = 0))
  let Γ_nik := Γ'.filter fun γ =>
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧
      atJet (separant^[k] F) (extend (s γ)) = 0 ∧
      atJet (separant (separant^[k] F)) (extend (s γ)) ≠ 0 ∧
      ∃ W ∈ (intersectionIdeal (separant^[k] F) F).minimalPrimesFinset,
        W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant (separant^[k] F) W
  let Q230OrSep (W : Ideal GeoJets) : Prop :=
    toGeneric Q_230 ∈ W ∨ (regOnly = true ∧ (F, separant F) ∈ BadPairs ∧ toGeneric (separant F) ∈ W)
  let Γ_cont_sing := Γ'.filter fun γ =>
    ∃ W ∈ Surfaces_lo ∪ S_hi_rem, IsNonCylSing W ∧ Q230OrSep W ∧ Invariant (separant^[kOf W] F) W ∧
      W ≤ markIdeal (extend (s γ)) ∧
      atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 ∧
      IsCont (separant^[kOf W] F) W γ
  let Γ_ni2 := if useNi2 then (Γ' \ Γ_zsep).filter fun γ =>
    ∃ W ∈ Surfaces_lo, W ≤ markIdeal (extend (s γ)) ∧ ¬ Q230OrSep W ∧
      (toGeneric (separant F) ∉ W ∨ IsNonCylSing W)
    else ∅
  let Γ_ni1 := Γ'.filter fun γ =>
    atJet (separant F) (extend (s γ)) ≠ 0 ∧
    ∃ W ∈ (intersectionIdeal F Q_230).minimalPrimesFinset,
      W ≤ markIdeal (extend (s γ)) ∧ ¬ Invariant F W
  let Γ_cont_sm := Γ'.filter fun γ =>
    atJet (separant F) (extend (s γ)) ≠ 0 ∧
    ∃ W ∈ Surfaces_lo, toGeneric (separant F) ∉ W ∧ toGeneric Q_230 ∈ W ∧
      Invariant F W ∧ W ≤ markIdeal (extend (s γ)) ∧ IsCont F W γ
  let Γ_main := Γ' \ (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2 ∪ Γ_ni1 ∪ Γ_cont_sm)
  -- Bound each of the 9 pieces!
  have h_u : Γ_u.card ≤ bf * bf := by
    refine uniq_sing_card_le (Γ := Γ) (s := s) hF hF_box ht1 ht_lt fun γ hγ => ?_
    obtain ⟨W, hWm, hWle, hu⟩ := (Finset.mem_filter.mp hγ).2
    exact ⟨W, hWm, hWle, fun γ' hγ' hle => hu γ' (Finset.mem_filter.mp hγ').1 hle⟩
  have h_cyl : Γ_cyl.card ≤
      bvpTerm (bf, jf, 0) (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
        (max bf (jf + 2), jf + 2, 1) (max bf (jf + 2), jf + 2, 1)
        (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437) 1 +
      cdivNat (bjhMixFast (bf, jf, 0) (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
        (max bf (jf + 2), jf + 2, 1) (max bf (jf + 2), jf + 2, 1) (bf, jf, 0)) 13824 := by
    by_cases hj3t1 : j1 = 3 ∧ t1 = 1
    · have hemp : Γ_cyl = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
        have hγ' := (Finset.mem_filter.mp hγ).1
        obtain ⟨W, hWm, hWle, _⟩ := (Finset.mem_filter.mp hγ).2
        have hsep0 : atJet (separant F) (extend (s γ)) = 0 :=
          K1_13_6_1.mem_markIdeal.mp (hWle ((Ideal.mem_minimalPrimesFinset.mp hWm).le
            (Ideal.subset_span (Or.inr (Set.mem_singleton _)))))
        have hnotr1 := (Finset.mem_sdiff.mp hγ').2
        dsimp only [Γ_r1] at hnotr1; rw [if_pos hj3t1] at hnotr1
        exact hnotr1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · exact cyl_not_bound_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t hj3t1 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h_zsep : Γ_zsep.card ≤
      bvpTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1)
        (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
        (max (bjhLiftedCap ⟨pb, j1, t1⟩ 133437).1 (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437).1,
         max (bjhLiftedCap ⟨pb, j1, t1⟩ 133437).2.1 (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437).2.1,
         max (bjhLiftedCap ⟨pb, j1, t1⟩ 133437).2.2 (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437).2.2) we_in +
      cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1)
        (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0) (bf, jf, 0)) (13824 * we_in) := by
    by_cases hj3t1 : j1 = 3 ∧ t1 = 1
    · have hemp : Γ_zsep = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
        have hγ' := (Finset.mem_filter.mp hγ).1
        obtain ⟨W, _, hWle, hcase⟩ := (Finset.mem_filter.mp hγ).2
        have hsep0 : atJet (separant F) (extend (s γ)) = 0 := by
          rcases hcase with ⟨_, h0⟩ | ⟨⟨hsepW, _⟩, _⟩
          · exact h0
          · exact K1_13_6_1.mem_markIdeal.mp (hWle hsepW)
        have hnotr1 := (Finset.mem_sdiff.mp hγ').2
        dsimp only [Γ_r1] at hnotr1; rw [if_pos hj3t1] at hnotr1
        exact hnotr1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · let S_zsep := Surfaces_lo.filter fun W => toGeneric (separant F) ∉ W ∨ IsNonCylSing W
      let Γ_W (W : Ideal GeoJets) : Finset K :=
        Γ_zsep.filter fun γ =>
          if toGeneric (separant F) ∉ W then atJet (separant F) (extend (s γ)) = 0
          else atJet (separant (separant^[kOf W] F)) (extend (s γ)) = 0
      refine rung_zsep_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t hj3t1 hproper₁ ⟨by dsimp only; omega, hq₁_ch⟩ rfl ⟨hQ₁_box.1, hQ₁_box.2.1⟩ hwe
        S_zsep ((Finset.filter_subset _ _).trans hSurf_sub) Γ_W (fun _ _ => Finset.filter_subset _ _)
        (fun γ hγ => by
          obtain ⟨W, hWin, hWle, hcase⟩ := (Finset.mem_filter.mp hγ).2
          rcases hcase with ⟨hnot, h0⟩ | ⟨hnc, h0⟩
          · exact ⟨W, Finset.mem_filter.mpr ⟨hWin, Or.inl hnot⟩,
              Finset.mem_filter.mpr ⟨hγ, by rw [ite_eq_left hnot]; exact h0⟩, hWle⟩
          · exact ⟨W, Finset.mem_filter.mpr ⟨hWin, Or.inr hnc⟩,
              Finset.mem_filter.mpr ⟨hγ, by rw [ite_eq_right (not_not.mpr hnc.1)]; exact h0⟩, hWle⟩)
        (fun W hWin _ => by
          have hWlo := (Finset.mem_filter.mp hWin).1
          refine ⟨(hW_spec W hWlo).1, ?_⟩
          by_cases hnot : toGeneric (separant F) ∉ W
          · have hs := shape_separant_le hF_box
            have hsb : (shape (separant F)).b ≤ max (pb - 1) (max (j1 - 3) 4) := by
              have h1 := hs.1; dsimp only [pb] at h1 ⊢; omega
            have hsj : (shape (separant F)).j ≤ max (j1 - 3) 4 := by
              have h1 := hs.2.1; dsimp only at h1 ⊢; omega
            exact ⟨separant F, hsb, hsj, hnot,
              fun γ hγ _ => by have h1 := (Finset.mem_filter.mp hγ).2; rwa [ite_eq_left hnot] at h1⟩
          · have hnc : IsNonCylSing W := ((Finset.mem_filter.mp hWin).2).resolve_left hnot
            have hk_spec := Classical.choose_spec hnc.2
            have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
            have hs := shape_separant_le (shape_iter_separant_le hF_box (kOf W))
            have hkb : (shape (separant (separant^[kOf W] F))).b ≤ max (pb - 1) (max (j1 - 3) 4) := by
              have h1 := hs.1; dsimp only [pb] at h1 ⊢; omega
            have hkj : (shape (separant (separant^[kOf W] F))).j ≤ max (j1 - 3) 4 := by
              have h1 := hs.2.1; dsimp only at h1 ⊢; omega
            refine ⟨separant (separant^[kOf W] F), hkb, hkj, hkeq ▸ hk_spec.2.2.2, fun γ hγ _ => ?_⟩
            have h1 := (Finset.mem_filter.mp hγ).2; rwa [ite_eq_right hnot] at h1)
  have h_nik : Γ_nik.card ≤ singNiKCost b1 j1 t1 (bf, jf, 0) :=
    sing_ni_k_bound_77_cov hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box h3t ht1 ht_lt
      hprod_lt_sing (fun γ hγ => hon_all γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have h_cont_sing : Γ_cont_sing.card ≤
      2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf) := by
    have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
    have hsb : (shape (separant F)).b ≤ bf := (shape_separant_le hF_box).1.trans (by dsimp only [bf, pb]; omega)
    refine continued_marks_sing_bound_sym3_76 hm ((Finset.filter_subset _ _).trans hΓ'_sub) BadPairs hBad
      (fun γ hγ => hnot_g2 γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      F (separant F) hF ht1 hproper_sep hFb hsb
      (fun W => separant^[kOf W] F)
      (fun W _ => (shape_iter_separant_le hF_box (kOf W)).1.trans (by dsimp only [bf, pb]; omega))
      (fun γ hγ => by
        obtain ⟨W, hWu, hnc, hQ230W, hinv, hWle, hsepne, hcont⟩ := (Finset.mem_filter.mp hγ).2
        have hk_spec := Classical.choose_spec hnc.2
        have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
        rcases Finset.mem_union.mp hWu with hWlo | hWhi
        · have hWm_sep : (intersectionIdeal F (separant F)).IsMinimalPrime W :=
            isMinimalPrime_intersection_of_height_two hF hproper_sep
              (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
              ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
              hnc.1
          have hbad_pair : ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W ∧
              (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3) := by
            rcases hQ230W with hq | ⟨hr, hbp, _⟩
            · exact (hW_spec W hWlo).2 hq (separant^[kOf W] F) (hkeq ▸ hk_spec.2.2.1) (hkeq ▸ hk_spec.2.2.2) hinv
            · have htw_sep : K1_13.TrueWeightLE (separant F) 2000000000 := by
                have h := hQ230_on; simp only [hr, ↓reduceIte] at h; exact h.2.1
              exact ⟨(F, separant F), hbp, hWm_sep.le, Or.inl htw_sep⟩
          exact ⟨W, hWm_sep, hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hWle, hsepne, hbad_pair, hcont⟩
        · exact ⟨W, Ideal.mem_minimalPrimesFinset.mp (hShi_sub hWhi), hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2,
            hinv, hWle, hsepne,
            (hShi_spec W hWhi).2.2 (separant^[kOf W] F) (hkeq ▸ hk_spec.2.2.1) (hkeq ▸ hk_spec.2.2.2) hinv, hcont⟩)
  have h_ni2 : Γ_ni2.card ≤
      (if useNi2 then bvpTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 1), jf + 1, 1) (308, 129, 0)
        (bjhLiftedCap ⟨pb, j1, t1⟩ 133437) we_in +
        cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 1), jf + 1, 1) (308, 129, 0) (308, 129, 0))
          (13824 * we_in) else 0) := by
    dsimp only [Γ_ni2]; split_ifs with hu
    · let S_ni2 := Surfaces_lo.filter fun W => ¬ Q230OrSep W ∧ (toGeneric (separant F) ∉ W ∨ IsNonCylSing W)
      exact rung_ni_c2_nos2_77 hm (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hΓ'_sub) hF hF_box ht1
        hb1 hj3 ht1_ge h3t
        (fun γ hγ => hon_all γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1))
        hproper₁ hq₁_pos hq₁_ch hQ₁_box
        (fun γ hγ => by
          obtain ⟨W, hWin, hWle, _, _⟩ := (Finset.mem_filter.mp hγ).2
          exact hQ₁_of_surf hWin hWle)
        (c_sm := (308, 129, 0)) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ ⟨hQ230_box.1, hQ230_box.2.1⟩
        (fun γ hγ => by
          cases hr : regOnly
          · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hQ230_on
            exact hQ230_on γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
          · simp only [hr, ↓reduceIte] at hQ230_on
            obtain ⟨W, hWin, hWle, hnotQ, hor⟩ := (Finset.mem_filter.mp hγ).2
            have hsepW : toGeneric (separant F) ∉ W := fun hsep => hnotQ (Or.inr ⟨hr, hQ230_on.1, hsep⟩)
            have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1, W, hWin, hWle, Or.inl ⟨hsepW, h0⟩⟩)
            exact hQ230_on.2.2 γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1) hsep_ne)
        hwe S_ni2 ((Finset.filter_subset _ _).trans hSurf_sub)
        (fun γ hγ => by
          obtain ⟨W, hWin, hWle, hnot, hor⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨W, Finset.mem_filter.mpr ⟨hWin, hnot, hor⟩, hWle⟩)
        gOf
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          rcases hWf.2.2 with hsepW | hnc
          · have hgeq : gOf W = F := by dsimp only [gOf]; rw [ite_eq_left hsepW]
            rw [hgeq]
            refine ⟨⟨hF_box.1.trans (by dsimp only; omega), hF_box.2.1, hF_box.2.2⟩,
              (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWf.1)).le (Ideal.subset_span (Or.inl rfl)),
              hsepW, fun γ hγ hWle => ⟨hon_all γ (hΓ'_lo (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1),
                fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1,
                    W, hWf.1, hWle, Or.inl ⟨hsepW, h0⟩⟩)⟩⟩
          · have hgeq : gOf W = separant^[kOf W] F := by
              dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
            rw [hgeq]
            have hk_spec := Classical.choose_spec hnc.2
            have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
            have hsb := shape_iter_separant_le hF_box (kOf W)
            refine ⟨⟨hsb.1.trans (by dsimp only; omega), hsb.2.1.trans (Nat.sub_le _ _), hsb.2.2.trans (Nat.sub_le _ _)⟩,
              hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, fun γ hγ hWle =>
                ⟨K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)),
                 fun h0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2
                   (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1,
                     W, hWf.1, hWle, Or.inr ⟨hnc, h0⟩⟩)⟩⟩)
        (fun W hWin _ => ⟨(hW_spec W (Finset.mem_filter.mp hWin).1).1, fun hq => (Finset.mem_filter.mp hWin).2.1 (Or.inl hq)⟩)
    · simp
  have h_ni1 : Γ_ni1.card ≤
      bvpTerm (bf, jf, 0) (308, 129, 0) (max bf (jf + 1), jf + 1, 1) (308, 129, 0)
        (bjhLiftedCap ⟨pb, j1, t1⟩ 133437) 1 +
      bvpTerm (bf, jf, 0) (308, 129, 0) (max bf (jf + 1), jf + 1, 1) (max (bf - 1) 4, max (jf - 2) 4, 0)
        (bjhLiftedCap ⟨pb, j1, t1⟩ 133437) 1 := by
    let S_ni1 := (intersectionIdeal F Q_230).minimalPrimesFinset.filter fun W => ¬ Invariant F W
    exact rung_ni_c1_77 hm ((Finset.filter_subset _ _).trans hΓ'_sub) hF hF_box ht1
      hb1 hj3 ht1_ge h3t
      (fun γ hγ => hon_all γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => (Finset.mem_filter.mp hγ).2.1)
      hF_ndvd230 (q_sm := ⟨308, 129, 43⟩) ⟨by decide, by decide⟩ (by decide) hQ230_box
      (fun γ hγ => by
        cases hr : regOnly
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hQ230_on
          exact hQ230_on γ (hΓ'_lo (Finset.mem_filter.mp hγ).1)
        · simp only [hr, ↓reduceIte] at hQ230_on
          exact hQ230_on.2.2 γ (hΓ'_lo (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2.1)
      hprod_lt230 S_ni1 (Finset.filter_subset _ _)
      (fun γ hγ => by
        obtain ⟨W, hWm, hWle, hni⟩ := (Finset.mem_filter.mp hγ).2.2
        exact ⟨W, Finset.mem_filter.mpr ⟨hWm, hni⟩, hWle⟩)
      (fun W hWin => (Finset.mem_filter.mp hWin).2)
  have h_cont_sm : Γ_cont_sm.card ≤
      2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308) := by
    have hFb : (shape F).b ≤ bf := hF_box.1.trans (by dsimp only [bf, pb]; omega)
    refine continued_marks_tw10b_sym3_76 hm ((Finset.filter_subset _ _).trans hΓ'_sub) BadPairs hBad
      (fun γ hγ => hnot_g2 γ (hΓ'_lo (Finset.mem_filter.mp hγ).1))
      F Q_230 hF ht1 hF_ndvd230 hFb hQ230_box.1 fun γ hγ => ?_
    obtain ⟨hsepne, W, hWlo, hsepW, hQ230W, hinv, hWle, hcont⟩ := (Finset.mem_filter.mp hγ).2
    have hWm230 : (intersectionIdeal F Q_230).IsMinimalPrime W :=
      isMinimalPrime_intersection_of_height_two hF hF_ndvd230
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
        ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
        hQ230W
    exact ⟨W, hWm230, hsepW, hinv, hWle, hsepne,
      (hW_spec W hWlo).2 hQ230W F ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
        hsepW hinv, hcont⟩
  -- Finally split `Γ_main` into `Γ_keep` (on `IsKeptSurface B_out`) and `Γ_main_out`, bounding `Γ_main_out` via `rung_enx_main_77`!
  let S_main := Surfaces_lo.filter fun W =>
    (∃ γ ∈ Γ_main, W ≤ markIdeal (extend (s γ))) ∧
    Q230OrSep W ∧
    ((toGeneric (separant F) ∉ W ∧ Invariant F W ∧ toGeneric (K1_13_6.membershipTest F) ∉ W) ∨
     (IsNonCylSing W ∧ Invariant (separant^[kOf W] F) W ∧
      toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W))
  have hΓm_sub' : Γ_main ⊆ Γ' := Finset.sdiff_subset
  have hΓm_lo : Γ_main ⊆ Γ_lo := hΓm_sub'.trans hΓ'_lo
  have hΓm_sub : Γ_main ⊆ Γ := hΓm_sub'.trans hΓ'_sub
  have hnot_mem_u (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_u := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_cyl (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_cyl := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_zsep (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_zsep := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_nik (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_nik := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_cs (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_cont_sing := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_ni2 (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_ni2 := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_ni1 (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_ni1 := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  have hnot_mem_csm (γ : K) (hγ : γ ∈ Γ_main) : γ ∉ Γ_cont_sm := fun h =>
    (Finset.mem_sdiff.mp hγ).2 (by simp [h])
  let S_hi_main := S_hi_rem.filter fun W =>
    IsNonCylSing W ∧ Invariant (separant^[kOf W] F) W ∧
      toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W
  have hW_main_of : ∀ γ ∈ Γ_main,
      (∃ W ∈ S_main, W ≤ markIdeal (extend (s γ))) ∨
      (∃ W ∈ S_hi_main, W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0) := fun γ hγ => by
    have hγ' := hΓm_sub' hγ
    rcases hSurf_cov γ (hΓ'_lo hγ') with ⟨W, hWlo, hWle⟩ | ⟨W, hWhi, hWle, hsep_hi⟩
    · left
      by_cases hsepW : toGeneric (separant F) ∉ W
      · have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
          hnot_mem_zsep γ hγ (Finset.mem_filter.mpr ⟨hγ', W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)
        have hQ230W : toGeneric Q_230 ∈ W := by
          by_cases hu : useNi2 = true
          · by_contra hnot230
            apply hnot_mem_ni2 γ hγ
            dsimp only [Γ_ni2]; rw [ite_eq_left hu]
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hγ', hnot_mem_zsep γ hγ⟩, W, hWlo, hWle,
              fun h => h.elim hnot230 (fun h' => hsepW h'.2.2), Or.inl hsepW⟩
          · have huf : useNi2 = false := Bool.eq_false_iff.mpr hu
            rw [← hno_ni2 huf]
            exact (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le
              (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
        have hWm230 : (intersectionIdeal F Q_230).IsMinimalPrime W :=
          isMinimalPrime_intersection_of_height_two hF hF_ndvd230
            (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
            ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
            hQ230W
        have hinv : Invariant F W := by
          by_contra hni
          exact hnot_mem_ni1 γ hγ (Finset.mem_filter.mpr ⟨hγ', hsep_ne, W,
            Ideal.mem_minimalPrimesFinset.mpr hWm230, hWle, hni⟩)
        have hmt : toGeneric (K1_13_6.membershipTest F) ∉ W := fun hmem =>
          hnot_mem_csm γ hγ (Finset.mem_filter.mpr ⟨hγ', hsep_ne, W, hWlo, hsepW, hQ230W, hinv, hWle, Or.inl hmem⟩)
        exact ⟨W, Finset.mem_filter.mpr ⟨hWlo, ⟨γ, hγ, hWle⟩, Or.inl hQ230W, Or.inl ⟨hsepW, hinv, hmt⟩⟩, hWle⟩
      · push Not at hsepW
        have hnotr1 : ¬ (j1 = 3 ∧ t1 = 1) := fun hj3t1 => by
          have hsep0 : atJet (separant F) (extend (s γ)) = 0 := K1_13_6_1.mem_markIdeal.mp (hWle hsepW)
          have hnr := (Finset.mem_sdiff.mp hγ').2
          dsimp only [Γ_r1] at hnr; rw [if_pos hj3t1] at hnr
          exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
        have hWm_sep : (intersectionIdeal F (separant F)).IsMinimalPrime W :=
          isMinimalPrime_intersection_of_height_two hF hproper_sep
            (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).isPrime (hW_ht W hWlo)
            ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
            hsepW
        rcases sing_prime_dichotomy (hm.mono hΓ'_sub) hF hF_box ht1 ht_lt hj_lt hnotr1 W hWm_sep.isPrime
            ⟨γ, hγ', hWle⟩ ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl))) hsepW with
          ⟨γ0, hγ0, hu⟩ | ⟨_, k, hk1, hk2, hskW, hsk1W⟩ | ⟨hcylW, _⟩
        · exfalso; apply hnot_mem_u γ hγ
          have hγeq : γ = γ0 := hu γ hγ' hWle
          exact Finset.mem_filter.mpr ⟨hγ', W, Ideal.mem_minimalPrimesFinset.mpr hWm_sep, hWle,
            fun γ' hγ'' hle => (hu γ' hγ'' hle).trans hγeq.symm⟩
        · have hnc : IsNonCylSing W := ⟨hsepW, k, hk1, hk2, hskW, hsk1W⟩
          have hk_spec := Classical.choose_spec hnc.2
          have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dif_pos hnc]
          have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
            hnot_mem_zsep γ hγ (Finset.mem_filter.mpr ⟨hγ', W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)
          have hinv : Invariant (separant^[kOf W] F) W := by
            by_contra hni
            have hndvd_k : ¬ F ∣ separant^[kOf W] F :=
              not_dvd_iter_separant_of_irred hF (hkeq ▸ hk_spec.1) (hkeq ▸ hk_spec.2.1) (lt_of_le_of_lt hF_box.2.2 ht_lt)
            have hcomm : intersectionIdeal (separant^[kOf W] F) F = intersectionIdeal F (separant^[kOf W] F) := by
              unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
            have hWm_k : (intersectionIdeal (separant^[kOf W] F) F).IsMinimalPrime W := by
              rw [hcomm]
              exact isMinimalPrime_intersection_of_height_two hF hndvd_k
                hWm_sep.isPrime (hW_ht W hWlo)
                ((Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)))
                (hkeq ▸ hk_spec.2.2.1)
            exact hnot_mem_nik γ hγ (Finset.mem_filter.mpr ⟨hγ', kOf W, hkeq ▸ hk_spec.1, hkeq ▸ hk_spec.2.1,
              K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)), hsep_ne,
              W, Ideal.mem_minimalPrimesFinset.mpr hWm_k, hWle, hni⟩)
          have hQ230W : Q230OrSep W := by
            by_cases hu : useNi2 = true
            · by_contra hnot230
              apply hnot_mem_ni2 γ hγ
              dsimp only [Γ_ni2]; rw [ite_eq_left hu]
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hγ', hnot_mem_zsep γ hγ⟩, W, hWlo, hWle, hnot230, Or.inr hnc⟩
            · left
              rw [← hno_ni2 (Bool.eq_false_iff.mpr hu)]
              exact (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le
                (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
          have hmt : toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W := fun hmem =>
            hnot_mem_cs γ hγ (Finset.mem_filter.mpr ⟨hγ', W, Finset.mem_union_left _ hWlo, hnc, hQ230W, hinv, hWle, hsep_ne, Or.inl hmem⟩)
          exact ⟨W, Finset.mem_filter.mpr ⟨hWlo, ⟨γ, hγ, hWle⟩, hQ230W, Or.inr ⟨hnc, hinv, hmt⟩⟩, hWle⟩
        · exfalso; exact hnot_mem_cyl γ hγ (Finset.mem_filter.mpr ⟨hγ', W, Ideal.mem_minimalPrimesFinset.mpr hWm_sep, hWle, hcylW⟩)
    · right
      have hWm_sep := Ideal.mem_minimalPrimesFinset.mp (hShi_sub hWhi)
      have hFW : toGeneric F ∈ W := hWm_sep.le (Ideal.subset_span (Or.inl rfl))
      have hsepW : toGeneric (separant F) ∈ W := hWm_sep.le (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
      have hnotr1 : ¬ (j1 = 3 ∧ t1 = 1) := fun hj3t1 => by
        have hsep0 : atJet (separant F) (extend (s γ)) = 0 := K1_13_6_1.mem_markIdeal.mp (hWle hsepW)
        have hnr := (Finset.mem_sdiff.mp hγ').2
        dsimp only [Γ_r1] at hnr; rw [if_pos hj3t1] at hnr
        exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ').1, hsep0⟩)
      rcases sing_prime_dichotomy (hm.mono hΓ'_sub) hF hF_box ht1 ht_lt hj_lt hnotr1 W hWm_sep.isPrime
          ⟨γ, hγ', hWle⟩ hFW hsepW with
        ⟨γ0, _, hu⟩ | ⟨_, k, hk1, hk2, hskW, hsk1W⟩ | ⟨hcylW, _⟩
      · exfalso; apply hnot_mem_u γ hγ
        have hγeq : γ = γ0 := hu γ hγ' hWle
        exact Finset.mem_filter.mpr ⟨hγ', W, hShi_sub hWhi, hWle,
          fun γ' hγ'' hle => (hu γ' hγ'' hle).trans hγeq.symm⟩
      · have hnc : IsNonCylSing W := ⟨hsepW, k, hk1, hk2, hskW, hsk1W⟩
        have hk_spec := Classical.choose_spec hnc.2
        have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dif_pos hnc]
        have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := by
          rw [hkeq]; exact hsep_hi hnc.2
        have hWht_hi : W.height = 2 := hheight_inter hproper_sep hWm_sep
        have hinv : Invariant (separant^[kOf W] F) W := by
          by_contra hni
          have hndvd_k : ¬ F ∣ separant^[kOf W] F :=
            not_dvd_iter_separant_of_irred hF (hkeq ▸ hk_spec.1) (hkeq ▸ hk_spec.2.1) (lt_of_le_of_lt hF_box.2.2 ht_lt)
          have hcomm : intersectionIdeal (separant^[kOf W] F) F = intersectionIdeal F (separant^[kOf W] F) := by
            unfold intersectionIdeal; congr 1; ext x; simp [or_comm]
          have hWm_k : (intersectionIdeal (separant^[kOf W] F) F).IsMinimalPrime W := by
            rw [hcomm]
            exact isMinimalPrime_intersection_of_height_two hF hndvd_k hWm_sep.isPrime hWht_hi hFW (hkeq ▸ hk_spec.2.2.1)
          exact hnot_mem_nik γ hγ (Finset.mem_filter.mpr ⟨hγ', kOf W, hkeq ▸ hk_spec.1, hkeq ▸ hk_spec.2.1,
            K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)), hsep_ne,
            W, Ideal.mem_minimalPrimesFinset.mpr hWm_k, hWle, hni⟩)
        have hQ230W : Q230OrSep W := (hShi_spec W hWhi).2.1
        have hmt : toGeneric (K1_13_6.membershipTest (separant^[kOf W] F)) ∉ W := fun hmem =>
          hnot_mem_cs γ hγ (Finset.mem_filter.mpr ⟨hγ', W, Finset.mem_union_right _ hWhi, hnc, hQ230W, hinv, hWle, hsep_ne, Or.inl hmem⟩)
        exact ⟨W, Finset.mem_filter.mpr ⟨hWhi, hnc, hinv, hmt⟩, hWle, hsep_ne⟩
      · exfalso; exact hnot_mem_cyl γ hγ (Finset.mem_filter.mpr ⟨hγ', W, hShi_sub hWhi, hWle, hcylW⟩)
  let Γ_keep := Γ_main.filter fun γ =>
    (∃ W ∈ S_main, IsKeptSurface B_out W ∧ W ≤ markIdeal (extend (s γ))) ∨
    (∃ W ∈ S_hi_main, W ≤ markIdeal (extend (s γ)) ∧ atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0)
  let Γ_main_out := Γ_main \ Γ_keep
  let S_main_out := S_main.filter fun W => ¬ IsKeptSurface B_out W
  have h_main_out : Γ_main_out.card ≤
      if skipMain then 0 else
        enxTerm (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out
          (bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, t1⟩ 133669) (we_in * lZ_out) +
        cdivNat (bjhMixFast (bf, jf, 0) (q₁.b, q₁.j, 0) (max bf (jf + 2), jf + 2, 1) c_out c_out)
          (13824 * we_in * max 1 (lZ_out - 1)) := by
    split_ifs with hsk
    · have hemp : Γ_main_out = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
        have hγm := (Finset.mem_sdiff.mp hγ).1
        rcases hW_main_of γ hγm with ⟨W, hWin, hWle⟩ | ⟨W, hWin, hWle, hsep⟩
        · exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγm, Or.inl ⟨W, hWin,
            hskip hsk W (Finset.mem_filter.mp hWin).1, hWle⟩⟩)
        · exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨hγm, Or.inr ⟨W, hWin, hWle, hsep⟩⟩)
      rw [hemp, Finset.card_empty]
    · have hΓmo_m : Γ_main_out ⊆ Γ_main := Finset.sdiff_subset
      have hΓmo_lo : Γ_main_out ⊆ Γ_lo := hΓmo_m.trans hΓm_lo
      have hΓmo_sub : Γ_main_out ⊆ Γ := hΓmo_m.trans hΓm_sub
      have hW_mo_of : ∀ γ ∈ Γ_main_out, ∃ W ∈ S_main_out, W ≤ markIdeal (extend (s γ)) := fun γ hγ => by
        have hγf := Finset.mem_sdiff.mp hγ
        rcases hW_main_of γ hγf.1 with ⟨W, hWin, hWle⟩ | ⟨W, hWin, hWle, hsep⟩
        · have hnk : ¬ IsKeptSurface B_out W := fun hk =>
            hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, Or.inl ⟨W, hWin, hk, hWle⟩⟩)
          exact ⟨W, Finset.mem_filter.mpr ⟨hWin, hnk⟩, hWle⟩
        · exact absurd (Finset.mem_filter.mpr ⟨hγf.1, Or.inr ⟨W, hWin, hWle, hsep⟩⟩) hγf.2
      refine rung_enx_main_77 hm hΓmo_sub hF hF_box ht1 hb1 hj3 ht1_ge h3t
        (fun γ hγ => hon_all γ (hΓmo_lo hγ)) hproper₁ hq₁_pos hq₁_ch hQ₁_box hq₁_b hq₁_j
        hwe (fun γ hγ => by
          obtain ⟨W, hWin, hWle⟩ := hW_mo_of γ hγ
          exact orderAt_one_of_atJet_zero (hQ₁_of_surf (Finset.mem_filter.mp (Finset.mem_filter.mp hWin).1).1 hWle))
        hprod_lt1 hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j (lZ := lZ_out) (by omega)
        (by dsimp only [lZ_out]; omega) S_main_out ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hSurf_sub))
        (fun W hWin _ => (hW_spec W (Finset.mem_filter.mp (Finset.mem_filter.mp hWin).1).1).1)
        hW_mo_of gOf
        (fun W hWin _ => by
          have hWmf := Finset.mem_filter.mp (Finset.mem_filter.mp hWin).1
          have hWlo := hWmf.1
          have hQ230W := hWmf.2.2.1
          rcases hWmf.2.2.2 with ⟨hsepW, hinv, hmt⟩ | ⟨hnc, hinv, hmt⟩
          · have hgeq : gOf W = F := by dsimp only [gOf]; rw [if_pos hsepW]
            rw [hgeq]
            have hFb_g : InBox (shape F) ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ :=
              ⟨hF_box.1.trans (by dsimp only; omega), hF_box.2.1.trans (by dsimp only; omega), hF_box.2.2⟩
            refine ⟨hFb_g, (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)),
              hsepW, hinv, hmt, fun γ hγ hWle => ⟨hon_all γ (hΓmo_lo hγ), fun h0 =>
                hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)⟩,
              fun C4 hC4m hC4inv γ hγ hC4le => ?_⟩
            have hWle : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans hC4m.le).trans hC4le
            have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
              hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)
            exact hnot_mem_csm γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), hsep_ne, W, hWlo, hsepW,
              hQ230W.resolve_right (fun h => hsepW h.2.2), hinv, hWle,
              Or.inr ⟨C4, hmt, hC4m, hC4inv, hC4le⟩⟩)
          · have hgeq : gOf W = separant^[kOf W] F := by
              dsimp only [gOf]; rw [if_neg (not_not.mpr hnc.1), if_pos hnc]
            rw [hgeq]
            have hk_spec := Classical.choose_spec hnc.2
            have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dif_pos hnc]
            have hg_box : InBox (shape (separant^[kOf W] F)) ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ := by
              have h1 := shape_iter_separant_le hF_box (kOf W)
              exact ⟨h1.1.trans (by dsimp only; omega), h1.2.1.trans (by dsimp only; omega), h1.2.2.trans (by dsimp only; omega)⟩
            refine ⟨hg_box, hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hmt,
              fun γ hγ hWle => ⟨K1_13_6_1.mem_markIdeal.mp (hWle (hkeq ▸ hk_spec.2.2.1)), fun h0 =>
                hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)⟩,
              fun C4 hC4m hC4inv γ hγ hC4le => ?_⟩
            have hWle : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans hC4m.le).trans hC4le
            have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
              hnot_mem_zsep γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)
            exact hnot_mem_cs γ (hΓmo_m hγ) (Finset.mem_filter.mpr ⟨hΓm_sub' (hΓmo_m hγ), W, Finset.mem_union_left _ hWlo, hnc, hQ230W, hinv, hWle, hsep_ne,
              Or.inr ⟨C4, hmt, hC4m, hC4inv, hC4le⟩⟩))
        (fun W hWin _ => by
          have hWf := Finset.mem_filter.mp hWin
          obtain ⟨Q_Z, hQb, hQj, hQnot, hQord⟩ := hW_cut W (Finset.mem_filter.mp hWf.1).1 hWf.2
          exact ⟨Q_Z, hQb, hQj, hQnot, fun γ hγ _ => hQord γ (hΓmo_sub hγ)⟩)
  -- Sum all 9 bounds for `Γ_lo \ Γ_keep`!
  have hΓ_bad_le : (Γ_lo \ Γ_keep).card ≤ Γ_main_out.card + Γ_ni1.card + Γ_ni2.card + Γ_cont_sm.card +
      Γ_cyl.card + Γ_zsep.card + Γ_nik.card + Γ_cont_sing.card + Γ_u.card + Γ_r1.card := by
    let Γ_bad8 := Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2 ∪ Γ_ni1 ∪ Γ_cont_sm
    have hcov' : Γ_lo \ Γ_keep ⊆ Γ_main_out ∪ Γ_bad8 ∪ Γ_r1 := by
      intro γ hγ
      have hγf := Finset.mem_sdiff.mp hγ
      by_cases hr1 : γ ∈ Γ_r1
      · exact Finset.mem_union_right _ hr1
      · have hγ' : γ ∈ Γ' := Finset.mem_sdiff.mpr ⟨hγf.1, hr1⟩
        by_cases hm' : γ ∈ Γ_main
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm', hγf.2⟩))
        · have hmem : γ ∈ Γ_bad8 := by
            by_contra hno; exact hm' (Finset.mem_sdiff.mpr ⟨hγ', hno⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    have hu := Finset.card_le_card hcov'
    have h0 := Finset.card_union_le (Γ_main_out ∪ Γ_bad8) Γ_r1
    have h1 := Finset.card_union_le Γ_main_out Γ_bad8
    have h2 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2 ∪ Γ_ni1) Γ_cont_sm
    have h3 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing ∪ Γ_ni2) Γ_ni1
    have h4 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik ∪ Γ_cont_sing) Γ_ni2
    have h5 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep ∪ Γ_nik) Γ_cont_sing
    have h6 := Finset.card_union_le (Γ_u ∪ Γ_cyl ∪ Γ_zsep) Γ_nik
    have h7 := Finset.card_union_le (Γ_u ∪ Γ_cyl) Γ_zsep
    have h8 := Finset.card_union_le Γ_u Γ_cyl
    have hbad8 : Γ_bad8.card ≤ Γ_u.card + Γ_cyl.card + Γ_zsep.card + Γ_nik.card +
        Γ_cont_sing.card + Γ_ni2.card + Γ_ni1.card + Γ_cont_sm.card := by
      dsimp only [Γ_bad8]; omega
    omega
  let S_keep := (S_main.filter fun W => IsKeptSurface B_out W) ∪ S_hi_main
  refine ⟨Γ_keep, S_keep, gOf, (Finset.filter_subset _ _).trans hΓm_lo, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset
      ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.subset_union_left))
      ((Finset.filter_subset _ _).trans Finset.subset_union_right)
  · dsimp only [bf, jf, pb, lZ_out] at h_main_out h_ni1 h_ni2 h_cont_sm h_cyl h_zsep h_nik h_cont_sing h_u hΓ_r1_card
    have hsum :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          h_main_out h_ni1) h_ni2) h_cont_sm) h_cyl) h_zsep) h_nik) h_cont_sing) h_u) hΓ_r1_card
    exact hΓ_bad_le.trans hsum
  · intro W hW
    rcases Finset.mem_union.mp hW with hWm_k | hWhi_m
    · have hWmk := Finset.mem_filter.mp hWm_k
      have hWmf := Finset.mem_filter.mp hWmk.1
      have hWlo := hWmf.1
      have hQ230W := hWmf.2.2.1
      refine ⟨hWmk.2, hQ230W, ?_⟩
      rcases hWmf.2.2.2 with ⟨hsepW, hinv, hmt⟩ | ⟨hnc, hinv, hmt⟩
      · have hgeq : gOf W = F := by dsimp only [gOf]; rw [ite_eq_left hsepW]
        rw [hgeq]
        exact ⟨hF_box, (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWlo)).le (Ideal.subset_span (Or.inl rfl)),
          hsepW, hinv, hmt⟩
      · have hgeq : gOf W = separant^[kOf W] F := by
          dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
        rw [hgeq]
        have hk_spec := Classical.choose_spec hnc.2
        have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
        have hsb := shape_iter_separant_le hF_box (kOf W)
        exact ⟨⟨hsb.1.trans (Nat.sub_le _ _), hsb.2.1.trans (Nat.sub_le _ _), hsb.2.2.trans (Nat.sub_le _ _)⟩,
          hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hmt⟩
    · have hWmf := Finset.mem_filter.mp hWhi_m
      have hWhi := hWmf.1
      obtain ⟨hnc, hinv, hmt⟩ := hWmf.2
      have hgeq : gOf W = separant^[kOf W] F := by
        dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
      rw [hgeq]
      have hk_spec := Classical.choose_spec hnc.2
      have hkeq : kOf W = Classical.choose hnc.2 := by dsimp only [kOf]; rw [dite_eq_left hnc]
      have hsb := shape_iter_separant_le hF_box (kOf W)
      exact ⟨(hShi_spec W hWhi).1, (hShi_spec W hWhi).2.1,
        ⟨hsb.1.trans (Nat.sub_le _ _), hsb.2.1.trans (Nat.sub_le _ _), hsb.2.2.trans (Nat.sub_le _ _)⟩,
        hkeq ▸ hk_spec.2.2.1, hkeq ▸ hk_spec.2.2.2, hinv, hmt⟩
  · intro γ hγ
    have hγf := Finset.mem_filter.mp hγ
    rcases hγf.2 with ⟨W, hWin, hWk, hWle⟩ | ⟨W, hWin, hWle, hsep_ne⟩
    · have hWmf := Finset.mem_filter.mp hWin
      have hWlo := hWmf.1
      have hQ230W := hWmf.2.2.1
      refine ⟨W, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hWin, hWk⟩), hWle, ?_⟩
      rcases hWmf.2.2.2 with ⟨hsepW, hinv, hmt⟩ | ⟨hnc, hinv, hmt⟩
      · have hgeq : gOf W = F := by dsimp only [gOf]; rw [ite_eq_left hsepW]
        rw [hgeq]
        have hsep_ne : atJet (separant F) (extend (s γ)) ≠ 0 := fun h0 =>
          hnot_mem_zsep γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, hWlo, hWle, Or.inl ⟨hsepW, h0⟩⟩)
        exact ⟨hsep_ne, fun C hCm hCinv hCle =>
          hnot_mem_csm γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, hsep_ne, W, hWlo, hsepW,
            hQ230W.resolve_right (fun h => hsepW h.2.2), hinv, hWle,
            Or.inr ⟨C, hmt, hCm, hCinv, hCle⟩⟩)⟩
      · have hgeq : gOf W = separant^[kOf W] F := by
          dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
        rw [hgeq]
        have hsep_ne : atJet (separant (separant^[kOf W] F)) (extend (s γ)) ≠ 0 := fun h0 =>
          hnot_mem_zsep γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, hWlo, hWle, Or.inr ⟨hnc, h0⟩⟩)
        exact ⟨hsep_ne, fun C hCm hCinv hCle =>
          hnot_mem_cs γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, Finset.mem_union_left _ hWlo, hnc, hQ230W, hinv, hWle, hsep_ne,
            Or.inr ⟨C, hmt, hCm, hCinv, hCle⟩⟩)⟩
    · have hWmf := Finset.mem_filter.mp hWin
      have hWhi := hWmf.1
      obtain ⟨hnc, hinv, hmt⟩ := hWmf.2
      have hgeq : gOf W = separant^[kOf W] F := by
        dsimp only [gOf]; rw [ite_eq_right (not_not.mpr hnc.1), ite_eq_left hnc]
      refine ⟨W, Finset.mem_union_right _ hWin, hWle, hgeq ▸ hsep_ne, fun C hCm hCinv hCle => by
        rw [hgeq] at hCm hCinv
        exact hnot_mem_cs γ hγf.1 (Finset.mem_filter.mpr ⟨hΓm_sub' hγf.1, W, Finset.mem_union_right _ hWhi, hnc,
          (hShi_spec W hWhi).2.1, hinv, hWle, hsep_ne, Or.inr ⟨C, hmt, hCm, hCinv, hCle⟩⟩)⟩

/-- **Unified Zero-`cAnc` Single-Factor Rung Handler (`rung_zeroAnc_factor_bound_77`):**
    Matches `rungZeroAncLeafCost b1 j1 t1 mode bk_in M we c_out (B_out.shift + 1)` across modes `0, 1, 2`
    (`0`: BVP on `Q_230`, `1`: BVP on `Q_in` + `pureSingCost`, `2`: ENX on `Q_in` + `pureSingCost`)! -/
theorem rung_zeroAnc_factor_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_in B_out : Bank4Data Γ s) (bk_in : ℕ)
    (hBin_b : B_in.box.b = (bankCap bk_in).1) (hBin_j : B_in.box.j = (bankCap bk_in).2.1)
    (hBin_ch : B_in.box.j ≤ B_in.box.b) (hBin_pos : 1 ≤ B_in.box.b ∧ 1 ≤ B_in.box.j)
    (hBin_cap : B_in.box.b ≤ 35000 ∧ B_in.box.j ≤ 15000)
    (hBin_sym_pos : 0 < B_in.symCount)
    (hBin_need_lt : B_in.layerNeed - B_in.shift * B_in.symCount ≤ 400 * B_in.symCount)
    {c_out : BJHCap} (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift ≤ 100)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hF_ndvd230 : ¬ F ∣ Q_230)
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163)
    (T_in : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_in, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_in ZP ∧ ¬ IsKeptSurface B_out ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_out W → ¬ (W ≤ markIdeal (extend (s γ))))
    {mode M we : ℕ} (hmode : mode ≤ 2)
    (hQ230_on : (mode = 0 → ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0) ∧
      (mode = 2 → (∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0) ∨
        ((F, separant F) ∈ BadPairs ∧ ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → atJet Q_230 (extend (s γ)) = 0)))
    (hfail : mode ≠ 0 → 1 ≤ M ∧ 1 ≤ we ∧
      checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
        (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true) :
    Γ_F.card ≤ rungZeroAncLeafCost b1 j1 t1 mode bk_in M we c_out (B_out.shift + 1) := by
  classical
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hprod_lt230 : (shape F).b * (shape Q_230).b < K1.p := by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape Q_230).b ≤ 308 := hQ230_box.1
    have h3 : 1143 * 308 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hprod_lt_in : ∀ Q_in : Row 4, InBox (shape Q_in) B_in.box → (shape F).b * (shape Q_in).b < K1.p := fun Q_in hQ => by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape Q_in).b ≤ 35000 := hQ.1.trans hBin_cap.1
    have h3 : 1143 * 35000 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hprod_lt_sep : (shape F).b * (shape (separant F)).b < K1.p := by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape (separant F)).b ≤ 1143 := by
      have hs := (shape_separant_le hF_box).1; dsimp only at hs; omega
    have h3 : 1143 * 1143 < K1.p := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨ZP, _, hFZ, hZle⟩ := hcov γ hγ
    exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
  have hmode_cases : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
  rcases hmode_cases with rfl | rfl | rfl
  · -- **MODE 0:** Pure BVP on `(F, Q_230)` (`we_in = 1`)!
    unfold rungZeroAncLeafCost; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
    let Γ_r1 := if j1 = 3 ∧ t1 = 1 then Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) = 0 else ∅
    let Γ_lo := Γ_F \ Γ_r1
    have hΓ_r1 : Γ_r1.card ≤ b1 := by
      dsimp only [Γ_r1]; split_ifs with hj3t1
      · exact row1_pad_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF_box ht1 hj_lt hj3t1
          (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      · simp
    let S_230 := (intersectionIdeal F Q_230).minimalPrimesFinset.filter fun W => ¬ IsKeptSurface B_out W
    have hrel230 : IsRelPrime (toGeneric F) (toGeneric Q_230) := by
      apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
        (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
      intro r hrf hrq hr
      obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
      have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
        apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
      rcases hF.dvd_iff.mp (had hrf) with hu | hass
      · exact ha.not_isUnit hu
      · exact hF_ndvd230 (hass.dvd.trans (had hrq))
    have hlo := rung_bvp_core_77 (Γ_lo := Γ_lo) hm (Finset.sdiff_subset.trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t
      (fun hj3t1 γ hγ hsep0 => by
        have hnr := (Finset.mem_sdiff.mp hγ).2
        dsimp only [Γ_r1] at hnr
        rw [ite_eq_left hj3t1] at hnr
        exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, hsep0⟩))
      hF_ndvd230 (c1 := (308, 129, 0)) ⟨by decide, by decide⟩ rfl ⟨hQ230_box.1, hQ230_box.2.1⟩
      hch_out hc_out_t0 (we_in := 1) le_rfl (lZ_out := B_out.shift + 1) (by omega)
      S_230 (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγF := (Finset.mem_sdiff.mp hγ).1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F Q_230 ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hF_on γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (hQ230_on.1 rfl γ (hsub hγF))
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWht : W.height = 2 :=
          K1_13_6_1_2.pair_height
            (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
            hrel230 hWm
        have hnotK : ¬ IsKeptSurface B_out W := fun hk => hnot_out γ hγF W hWm.isPrime hWht hk hWle
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm, hnotK⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
          exists_surface_cut_of_pair B_out hF ht1 hF_ndvd230 hprod_lt230 hWm hWf.2
        refine ⟨((cutCycle_bounds_77 hF ht1 hF_ndvd230).1 W hWm).2.1,
          Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.mem_sdiff.mp hγ).1)⟩)
    simp only [one_mul, mul_one] at hlo
    have hsplit : Γ_F.card ≤ Γ_lo.card + Γ_r1.card := by
      have h1 : Γ_F ⊆ Γ_lo ∪ Γ_r1 := fun γ hγ => by
        by_cases hr : γ ∈ Γ_r1
        · exact Finset.mem_union_right _ hr
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hr⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    omega
  · -- **MODE 1 & MODE 2 SHARED SETUP (`Q_in` from `exists_bank_cut_Weff` + `Γ_hi` via `pure_sing_bound_77`):**
    obtain ⟨hM, hwe, hchk⟩ := hfail (by decide)
    have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
      rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
    obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
      exists_bank_cut_Weff B_in F hF_gen hM hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
    let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
    have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
      dite_eq_left hZp
    have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
    let Γ_hi := Γ_F.filter fun γ =>
      ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧ M + 1 ≤ ordF ZP
    let Γ_lo0 := Γ_F \ Γ_hi
    -- Bound `Γ_hi` via `pure_sing_bound_77`!
    let S_hi := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ M + 1 ≤ ordF ZP
    have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := by
      intro ZP hZP
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
        have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
          unfold toGeneric separant
          ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
          simp
        have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
          (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
        rw [h2] at h1; omega
      have hsepZ : toGeneric (separant F) ∈ ZP :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP
          (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp (by omega)
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
    have hΓ_hi_card : Γ_hi.card ≤ pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out (B_out.shift + 1) (M * (M + 1)) := by
      refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t
        (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          have hS : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩
          exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hS)).le
            (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
        hch_out hc_out_t0 (by omega) (Nat.mul_pos hM (by omega))
        S_hi hS_hi_sub
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩, hZle⟩)
        (fun ZP hZin _ => by
          have hZf := Finset.mem_filter.mp hZin
          have hTi := hT_in ZP hZf.1
          have _ : ZP.IsPrime := hTi.1
          have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
          have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
          have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
            have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
              unfold toGeneric separant
              ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
              simp
            have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
              (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            rw [h2] at h1; omega
          have hcl : ((M * (M + 1) : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
            have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
              (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            have hle : M * (M + 1) ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) := by
              calc M * (M + 1) = (M + 1) * M := Nat.mul_comm _ _
                _ ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) :=
                    Nat.mul_le_mul hord_hi hsep_ord
            exact (ENat.natCast_le_natCast.mpr hle).trans hmul
          obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
            exists_surface_cut_of_pair B_out hF ht1 hproper_sep hprod_lt_sep hWm hTi.2.2.2.1
          exact ⟨hcl, Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
            fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
    -- Now every `γ ∈ Γ_lo0` hits some `ZP ∈ S_lo ⊆ MinPrimes(F, Q_in)` with `cycleLength ≥ we`!
    let S_lo := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ M
    have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
    have hS_lo_cl : ∀ ZP (hZin : ZP ∈ S_lo),
        (we : ℕ∞) ≤ cycleLength (intersectionIdeal F Q_in) ZP
          (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime := fun ZP hZin => by
      have hZf := Finset.mem_filter.mp hZin
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hwe_le := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
      have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
        hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
      exact (ENat.natCast_le_natCast.mpr hwe_le).trans hmul
    have hlo0_cov : ∀ γ ∈ Γ_lo0, ∃ ZP ∈ S_lo, ZP ≤ markIdeal (extend (s γ)) := fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
      have hord_le : ordF ZP ≤ M := by
        by_contra hgt; push Not at hgt
        exact hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZin, hFZ, hZle, hgt⟩)
      exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩
    -- **MODE 1:** BVP on `(F, Q_in)`!
    unfold rungZeroAncLeafCost; dsimp only; simp only [show (1 == 0) = false by decide,
      show (1 == 3) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    let Γ_r1 := if j1 = 3 ∧ t1 = 1 then Γ_lo0.filter fun γ => atJet (separant F) (extend (s γ)) = 0 else ∅
    let Γ_lo := Γ_lo0 \ Γ_r1
    have hΓ_r1 : Γ_r1.card ≤ b1 := by
      dsimp only [Γ_r1]; split_ifs with hj3t1
      · exact row1_pad_bound_77 hm (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hsub)
          hF_box ht1 hj_lt hj3t1 (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      · simp
    have hcbk_t0 : (bankCap bk_in).2.2 = 0 := by unfold bankCap; split_ifs <;> rfl
    have hch_in : Chamber3 (bankCap bk_in) :=
      ⟨by rw [hcbk_t0, mul_zero]; exact Nat.zero_le _, by rw [← hBin_b, ← hBin_j]; exact hBin_ch⟩
    have hlo := rung_bvp_core_77 (Γ_lo := Γ_lo) hm ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t
      (fun hj3t1 γ hγ hsep0 => by
        have hnr := (Finset.mem_sdiff.mp hγ).2
        dsimp only [Γ_r1] at hnr
        rw [ite_eq_left hj3t1] at hnr
        exact hnr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, hsep0⟩))
      hF_not_Q hch_in hcbk_t0 ⟨hBin_b ▸ hQbox.1, hBin_j ▸ hQbox.2.1⟩
      hch_out hc_out_t0 hwe (lZ_out := B_out.shift + 1) (by omega)
      S_lo hS_lo_sub
      (fun γ hγ => hlo0_cov γ (Finset.mem_sdiff.mp hγ).1)
      (fun ZP hZin _ => by
        have hZf := Finset.mem_filter.mp hZin
        have hTi := hT_in ZP hZf.1
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)
        obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
          exists_surface_cut_of_pair B_out hF ht1 hF_not_Q (hprod_lt_in Q_in hQbox) hWm hTi.2.2.2.1
        exact ⟨hS_lo_cl ZP hZin, Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
          fun γ hγ _ => hQord γ (hsub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hγ).1).1)⟩)
    have hsplit : Γ_F.card ≤ Γ_lo.card + Γ_hi.card + Γ_r1.card := by
      have h1 : Γ_F ⊆ Γ_lo ∪ Γ_hi ∪ Γ_r1 := fun γ hγ => by
        by_cases hh : γ ∈ Γ_hi
        · simp [hh]
        · have hlo0 : γ ∈ Γ_lo0 := Finset.mem_sdiff.mpr ⟨hγ, hh⟩
          by_cases hr : γ ∈ Γ_r1
          · simp [hr]
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hlo0, hr⟩))
      exact ((Finset.card_le_card h1).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  · -- **MODE 2:** ENX on `(F, Q_in)` + `pureSingCost`!
    obtain ⟨hM, hwe, hchk⟩ := hfail (by decide)
    have hwe_le : we ≤ 400 := by
      have h1 := mul_pred_lt_of_checkFactorFailBox4Weff hchk
      have h2 : (we - 1) * B_in.symCount < 400 * B_in.symCount := lt_of_lt_of_le h1 hBin_need_lt
      have h3 : we - 1 < 400 := (Nat.mul_lt_mul_right hBin_sym_pos).mp h2
      omega
    have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
      rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
    obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
      exists_bank_cut_Weff B_in F hF_gen hM hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
    let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
    have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
      dite_eq_left hZp
    have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
    let Γ_hi := Γ_F.filter fun γ =>
      ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)) ∧ M + 1 ≤ ordF ZP
    let Γ_lo0 := Γ_F \ Γ_hi
    let S_hi := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ M + 1 ≤ ordF ZP
    have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := by
      intro ZP hZP
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
        have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
          unfold toGeneric separant
          ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
          simp
        have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
          (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
        rw [h2] at h1; omega
      have hsepZ : toGeneric (separant F) ∈ ZP :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP
          (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp (by omega)
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
    have hΓ_hi_card : Γ_hi.card ≤ pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out (B_out.shift + 1) (M * (M + 1)) := by
      refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
        hb1 hj3 ht1_ge h3t
        (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          have hS : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩
          exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hS)).le
            (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
        hch_out hc_out_t0 (by omega) (Nat.mul_pos hM (by omega))
        S_hi hS_hi_sub
        (fun γ hγ => by
          obtain ⟨ZP, hZin, hFZ, hZle, hord⟩ := (Finset.mem_filter.mp hγ).2
          exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord⟩, hZle⟩)
        (fun ZP hZin _ => by
          have hZf := Finset.mem_filter.mp hZin
          have hTi := hT_in ZP hZf.1
          have _ : ZP.IsPrime := hTi.1
          have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
          have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
          have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
            have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
              unfold toGeneric separant
              ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]
              simp
            have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
              (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            rw [h2] at h1; omega
          have hcl : ((M * (M + 1) : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
            have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
              (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
            have hle : M * (M + 1) ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) := by
              calc M * (M + 1) = (M + 1) * M := Nat.mul_comm _ _
                _ ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) :=
                    Nat.mul_le_mul hord_hi hsep_ord
            exact (ENat.natCast_le_natCast.mpr hle).trans hmul
          obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
            exists_surface_cut_of_pair B_out hF ht1 hproper_sep hprod_lt_sep hWm hTi.2.2.2.1
          exact ⟨hcl, Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
            fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
    let S_lo := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ M
    have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
      have hZf := Finset.mem_filter.mp hZP
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
      exact Ideal.mem_minimalPrimesFinset.mpr
        (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
    have hlo_enx_res : ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_lo0 ∧
        (Γ_lo0 \ Γ_keep).card ≤
          (enxTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1) c_out
            (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, t1⟩ 133669) (we * (B_out.shift + 1)) +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1) c_out c_out)
            (13824 * we * max 1 (B_out.shift + 1 - 1))) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (308, 129, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1) (308, 129, 0)
            (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437) 1 +
           bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (308, 129, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1)
            (max (max (max b1 j1) (max (j1 + 1) 5) - 1) 4, max (max j1 4 - 2) 4, 0)
            (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437) 1) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1) (308, 129, 0)
            (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437) we +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 1), max j1 4 + 1, 1) (308, 129, 0) (308, 129, 0))
            (13824 * we)) +
          (2 * (1 + 2 * 133672 * (max (max b1 j1) (max (j1 + 1) 5) - 1)) * (max (max b1 j1) (max (j1 + 1) 5) * 308) +
           2 * 133671 * (max (max b1 j1) (max (j1 + 1) 5) * 308)) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437) 1 +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0)
            (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0)) 13824) +
          (bvpTerm (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437).1 (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437).1,
             max (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437).2.1 (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437).2.1,
             max (bjhLiftedCap ⟨max b1 j1, j1, t1⟩ 133437).2.2 (bjhLiftedCap ⟨max (max b1 j1) (j1 + 1), j1 + 1, 1⟩ 133437).2.2) we +
           cdivNat (bjhMixFast (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (B_in.box.b, B_in.box.j, 0)
            (max (max (max b1 j1) (max (j1 + 1) 5)) (max j1 4 + 2), max j1 4 + 2, 1)
            (max (max b1 j1 - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
            (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0)) (13824 * we)) +
          singNiKCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) +
          (2 * (1 + 2 * 133672 * (max (max b1 j1) (max (j1 + 1) 5) - 1)) * (max (max b1 j1) (max (j1 + 1) 5) * max (max b1 j1) (max (j1 + 1) 5)) +
           2 * 133671 * (max (max b1 j1) (max (j1 + 1) 5) * max (max b1 j1) (max (j1 + 1) 5))) +
          max (max b1 j1) (max (j1 + 1) 5) * max (max b1 j1) (max (j1 + 1) 5) + b1 ∧
        ∀ γ ∈ Γ_keep, ∃ W ∈ S_lo, IsKeptSurface B_out W := by
      rcases hQ230_on.2 rfl with hall | ⟨hbp, hreg⟩
      · obtain ⟨Γ_keep, S_keep, _, hks, hSsub, hcard, hSsp, hsp⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_lo0) hm (Finset.sdiff_subset.trans hsub) B_out
          hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
          hQ230_box false BadPairs
          (fun pq hpq => by
            obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
            exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
          (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
          hF hF_ndvd230 (fun γ hγ => hall γ (hsub (Finset.mem_sdiff.mp hγ).1))
          hF_box ht1 hb1 hj3 ht1_ge h3t hb_cap hj_cap
          hF_not_Q hBin_pos hBin_ch hQbox hBin_cap.1 hBin_cap.2 hwe hwe_le true (fun h => absurd h (by decide))
          false S_lo hS_lo_sub ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
          (fun γ hγ => Or.inl (by
            have hγf := Finset.mem_sdiff.mp hγ
            obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
            have hord_le : ordF ZP ≤ M := by
              by_contra hgt; push Not at hgt
              exact hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZin, hFZ, hZle, hgt⟩)
            exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩))
          (fun h => absurd h (by decide))
          (fun ZP hZin => by
            have hZf := Finset.mem_filter.mp hZin
            have hTi := hT_in ZP hZf.1
            have _ : ZP.IsPrime := hTi.1
            have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
            have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
              (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
            have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
            have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
              hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
            exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, fun hq g hg hsep hinv => by
              obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2.2 hq g hg hsep hinv
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
              exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
        simp only [Bool.false_eq_true, ↓reduceIte] at hcard
        exact ⟨Γ_keep, hks, hcard, fun γ hγ => let ⟨W, hW, _⟩ := hsp γ hγ; ⟨W, (Finset.mem_union.mp (hSsub hW)).resolve_right (Finset.notMem_empty _), (hSsp W hW).1⟩⟩
      · have htw_sep : K1_13.TrueWeightLE (separant F) 2000000000 := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad (F, separant F) hbp; exact htw2
        obtain ⟨Γ_keep, S_keep, _, hks, hSsub, hcard, hSsp, hsp⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_lo0) hm (Finset.sdiff_subset.trans hsub) B_out
          hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
          hQ230_box true BadPairs
          (fun pq hpq => by
            obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
            exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
          (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
          hF hF_ndvd230 ⟨hbp, htw_sep, fun γ hγ hs => hreg γ (hsub (Finset.mem_sdiff.mp hγ).1) hs⟩
          hF_box ht1 hb1 hj3 ht1_ge h3t hb_cap hj_cap
          hF_not_Q hBin_pos hBin_ch hQbox hBin_cap.1 hBin_cap.2 hwe hwe_le true (fun h => absurd h (by decide))
          false S_lo hS_lo_sub ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
          (fun γ hγ => Or.inl (by
            have hγf := Finset.mem_sdiff.mp hγ
            obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
            have hord_le : ordF ZP ≤ M := by
              by_contra hgt; push Not at hgt
              exact hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZin, hFZ, hZle, hgt⟩)
            exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩))
          (fun h => absurd h (by decide))
          (fun ZP hZin => by
            have hZf := Finset.mem_filter.mp hZin
            have hTi := hT_in ZP hZf.1
            have _ : ZP.IsPrime := hTi.1
            have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
            have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
              (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
            have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
            have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
              hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
            exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, fun hq g hg hsep hinv => by
              obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2.2 hq g hg hsep hinv
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
              exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
        simp only [Bool.false_eq_true, ↓reduceIte] at hcard
        exact ⟨Γ_keep, hks, hcard, fun γ hγ => let ⟨W, hW, _⟩ := hsp γ hγ; ⟨W, (Finset.mem_union.mp (hSsub hW)).resolve_right (Finset.notMem_empty _), (hSsp W hW).1⟩⟩
    obtain ⟨Γ_keep, _, hlo_enx, hkeep_spec⟩ := hlo_enx_res
    have hkeep_emp : Γ_keep = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ => by
      obtain ⟨W, hWlo, hWk⟩ := hkeep_spec γ hγ
      have hTi := hT_in W (Finset.mem_filter.mp hWlo).1
      exact hTi.2.2.2.1 hWk
    rw [hkeep_emp, Finset.sdiff_empty] at hlo_enx
    have hcbk_eq : (B_in.box.b, B_in.box.j, 0) = bankCap bk_in := by
      rcases hbc : bankCap bk_in with ⟨a, b, c⟩
      have hc0 : c = 0 := by
        have : (bankCap bk_in).2.2 = 0 := by unfold bankCap; split_ifs <;> rfl
        rw [hbc] at this; exact this
      rw [hBin_b, hBin_j, hbc, hc0]
    rw [hcbk_eq] at hlo_enx
    unfold rungZeroAncLeafCost; dsimp only
    simp only [show (2 == 0) = false by decide, show (2 == 3) = false by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hsplit : Γ_F.card ≤ Γ_lo0.card + Γ_hi.card := by
      have h1 : Γ_F ⊆ Γ_lo0 ∪ Γ_hi := fun γ hγ => by
        by_cases hh : γ ∈ Γ_hi
        · exact Finset.mem_union_right _ hh
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hh⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    omega

/-- **100%-Strict `G_230 \ T1 → 8K@60` Single-Factor Handler (`g230_to_8k60_factor_bound_77`):**
    Matches `g230To8k60LeafCost b1 j1 t1 mode` for BOTH `mode = 0` (`PR714@0` cut) and `mode = 1` (`8K@60` cut),
    using ONLY `rung_bvp_core_77` + `pure_sing_bound_77` (ZERO `Weff`, ZERO `IsKeptSurface` on `G_230`)! -/
theorem g230_to_8k60_factor_bound_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K60 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = Koala6978.Jet4.Descent.pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h8K_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h8K_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hnot_8k : ¬ IsKeptFactor B_8K60 (toGen F))
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 86) (hj_cap : j1 ≤ 18)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_8K60 W → ¬ (W ≤ markIdeal (extend (s γ))))
    {mode : ℕ} (hmode : mode ≤ 1)
    (hfail : mode = 0 → Koala6978.Jet4.Subcase2bBudgets.checkBankWeff 0 0 1 1 b0 j0 t0 = true) :
    Γ_F.card ≤ g230To8k60LeafCost b1 j1 t1 mode := by
  classical
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  let Γ_sing := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) = 0
  let Γ_reg := Γ_F.filter fun γ => atJet (separant F) (extend (s γ)) ≠ 0
  -- 1. Bound singular marks `Γ_sing` via `pure_sing_bound_77` (with `c_cut = c8K, l_cut = 61, multW = 1`)!
  let S_sing := (intersectionIdeal F (separant F)).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_8K60 W
  have hrel_sep : IsRelPrime (toGeneric F) (toGeneric (separant F)) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hproper_sep (hass.dvd.trans (had hrq))
  have hsing_card : Γ_sing.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (10667, 4667, 0) 61 1 := by
    refine pure_sing_bound_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t
      (fun γ hγ => hon γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      (c_cut := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl (by decide) le_rfl
      S_sing (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hγF := (Finset.mem_filter.mp hγ).1
        have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
        have hIJ : intersectionIdeal F (separant F) ≤ markIdeal (extend (s γ)) := by
          rw [intersectionIdeal, Ideal.span_le]; intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
          · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (Finset.mem_filter.mp hγ).2
        obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
        have hWht : W.height = 2 :=
          K1_13_6_1_2.pair_height
            (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
            hrel_sep hWm
        exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm,
          fun hk => hnot_out γ hγF W hWm.isPrime hWht hk hWle⟩, hWle⟩)
      (fun W hWin _ => by
        have hWf := Finset.mem_filter.mp hWin
        have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
        obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_8K60 hWf.2
        rw [h8K_box] at hQb; rw [h8K_sh] at hQord
        exact ⟨((cutCycle_bounds_77 hF ht1 hproper_sep).1 W hWm).2.1,
          Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
  -- 2. Extract coprime `Q₁` (`PR714@0` if `mode = 0`, `8K@60` if `mode = 1`) vanishing on ALL `γ ∈ Γ_reg`!
  have hQ₁_ex : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧
      (shape Q₁).b ≤ (if mode == 0 then (4024, 1679, 0) else (10667, 4667, 0)).1 ∧
      (shape Q₁).j ≤ (if mode == 0 then (4024, 1679, 0) else (10667, 4667, 0)).2.1 ∧
      ∀ γ ∈ Γ_reg, atJet Q₁ (extend (s γ)) = 0 := by
    have hcases : mode = 0 ∨ mode = 1 := by omega
    rcases hcases with rfl | rfl
    · have hchk_pr : checkFactorFailBox4Weff B_PR0.box.b B_PR0.box.j B_PR0.box.t b0 j0 t0
          B_PR0.symCount (B_PR0.layerNeed - B_PR0.shift * B_PR0.symCount) 1 1 = true := by
        have h1 := hfail rfl
        unfold Koala6978.Jet4.Subcase2bBudgets.checkBankWeff at h1
        simp only [show (0 == 2) = false by decide, show (0 == 1) = false by decide] at h1
        rw [hPR_box, hPR_sym, hPR_need, hPR_sh]; exact h1
      have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
        rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
      obtain ⟨_, _, Q₁, _, _, _, hQbox, _, hndvd, hQord, _, _, _⟩ :=
        exists_bank_cut_Weff B_PR0 F hF_gen le_rfl le_rfl hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk_pr
      rw [hPR_box] at hQbox; rw [hPR_sh] at hQord
      refine ⟨Q₁, hndvd, by simp [hQbox.1], by simp [hQbox.2.1], fun γ hγ => ?_⟩
      have hγf := Finset.mem_filter.mp hγ
      have hnot2 : ¬ OrderAt F (extend (s γ)) 2 := not_orderAt_two_of_separant_ne_zero hγf.2
      exact atJet_eq_zero_of_orderAt_5d (hQord γ (hsub hγf.1) hnot2) (by omega)
    · obtain ⟨_, _, Q₁, _, _, _, hQbox, hndvd_gen, hQord, _, _⟩ :=
        exists_bank_cut_of_not_kept B_8K60 F hF_gen hnot_8k
      rw [h8K_box] at hQbox; rw [h8K_sh] at hQord
      have hndvd : ¬ F ∣ Q₁ := fun ⟨R, hR⟩ => hndvd_gen ⟨toGen R, by rw [hR, map_mul]⟩
      refine ⟨Q₁, hndvd, by simp [hQbox.1], by simp [hQbox.2.1], fun γ hγ => ?_⟩
      have hγf := Finset.mem_filter.mp hγ
      exact atJet_eq_zero_of_orderAt_5d (hQord γ (hsub hγf.1) hγf.2) (by omega)
  obtain ⟨Q₁, hproper₁, hQ₁b, hQ₁j, hQ₁on⟩ := hQ₁_ex
  have hrel₁ : IsRelPrime (toGeneric F) (toGeneric Q₁) := by
    apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (fun hz => hF.ne_zero
      (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
    intro r hrf hrq hr
    obtain ⟨a, ha, he⟩ := K1_13_7_2_1.comap_span_prime hr hF.ne_zero hrf
    have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
      apply Ideal.mem_span_singleton.mp; rw [← he]; exact Ideal.mem_span_singleton.mpr h
    rcases hF.dvd_iff.mp (had hrf) with hu | hass
    · exact ha.not_isUnit hu
    · exact hproper₁ (hass.dvd.trans (had hrq))
  let c1 : BJHCap := if mode == 0 then (4024, 1679, 0) else (10667, 4667, 0)
  have hch1 : Chamber3 c1 := by dsimp only [c1]; split_ifs <;> exact ⟨by decide, by decide⟩
  have hc1_t0 : c1.2.2 = 0 := by dsimp only [c1]; split_ifs <;> rfl
  let S_reg := (intersectionIdeal F Q₁).minimalPrimesFinset.filter fun W => ¬ IsGeoKeptSurface B_8K60 W
  have hreg_card := rung_bvp_core_77 hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
    hb1 hj3 ht1_ge h3t (fun _ γ hγ => (Finset.mem_filter.mp hγ).2)
    hproper₁ hch1 hc1_t0 ⟨hQ₁b, hQ₁j⟩ (c_out := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl
    (we_in := 1) le_rfl (lZ_out := 61) (by decide) S_reg (Finset.filter_subset _ _)
    (fun γ hγ => by
      have hγF := (Finset.mem_filter.mp hγ).1
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      have hIJ : intersectionIdeal F Q₁ ≤ markIdeal (extend (s γ)) := by
        rw [intersectionIdeal, Ideal.span_le]; intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγF)
        · rw [Set.mem_singleton_iff.mp hx']; exact K1_13_6_1.mem_markIdeal.mpr (hQ₁on γ hγ)
      obtain ⟨W, hWm, hWle⟩ := Ideal.exists_minimalPrimes_le hIJ
      have hWht : W.height = 2 :=
        K1_13_6_1_2.pair_height
          (fun hz0 => hF.ne_zero (K1_13_7_2_1.geometric_injective 4 (by simpa [toGeneric] using hz0)))
          hrel₁ hWm
      exact ⟨W, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hWm,
        fun hk => hnot_out γ hγF W hWm.isPrime hWht hk hWle⟩, hWle⟩)
    (fun W hWin _ => by
      have hWf := Finset.mem_filter.mp hWin
      have hWm := Ideal.mem_minimalPrimesFinset.mp hWf.1
      obtain ⟨Q_Z, hQb, hQnot, hQord⟩ := not_isGeoKeptSurface_cut_rung B_8K60 hWf.2
      rw [h8K_box] at hQb; rw [h8K_sh] at hQord
      exact ⟨((cutCycle_bounds_77 hF ht1 hproper₁).1 W hWm).2.1,
        Q_Z, hQb.1, hQb.2.1, hQnot, fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp hγ).1)⟩)
  simp only [one_mul, mul_one] at hreg_card
  have hsplit : Γ_F.card ≤ Γ_reg.card + Γ_sing.card := by
    have h1 : Γ_F ⊆ Γ_reg ∪ Γ_sing := fun γ hγ => by
      by_cases hs : atJet (separant F) (extend (s γ)) = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hs⟩)
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  unfold g230To8k60LeafCost; dsimp only
  dsimp only [c1, Γ_reg, Γ_sing] at hreg_card hsing_card hsplit
  omega

/-- Decidable check that a `RungNoAncTree` uses ONLY modes `0, 1, 2` (ZERO mode-3 leaves). -/
def treeNoMode3 : RungNoAncTree → Bool
  | .empty => true
  | .leaf mode _ _ _ => decide (mode ≤ 2)
  | .splitB _ lo hi => treeNoMode3 lo && treeNoMode3 hi
  | .splitJ _ lo hi => treeNoMode3 lo && treeNoMode3 hi
  | .splitT _ lo hi => treeNoMode3 lo && treeNoMode3 hi

/-- Soundness of `checkRungZeroAncTree` refined with `treeNoMode3 tr = true` (`mode ≤ 2` directly!). -/
theorem checkRungZeroAncTree_sound_noMode3 {Wmax rate bk_in sh_in : ℕ} {c_out : BJHCap}
    {lZ_out : ℕ} {mode0Only : Bool} (tr : RungNoAncTree) (hnm3 : treeNoMode3 tr = true) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ Wmax →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          mode ≤ 2 ∧
          (mode0Only = true → mode = 0) ∧
          (mode ≠ 0 → bk = bk_in ∧ 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk_in sh_in M we tb0 tj0 tt0 = true) ∧
          rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk; omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk
    have hm2 : mode ≤ 2 := by simpa [treeNoMode3] using hnm3
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (Wmax - 7 * tj0)
    set tj1 := min j1 ((Wmax - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have hbox : tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ t0 ≤ t ∧ t ≤ tt1 :=
      ⟨by omega, by omega, by omega, by omega, ht0, by omega⟩
    have hl := checkRungZeroAncLeaf_sound hchk hbox.1 hbox.2.2.1
    exact ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      hm2, hl.2.1, fun h0 => hl.2.2.1 h0 (by omega), hl.2.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : b ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : j ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    by_cases hle : t ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Helper: `InBox (shape (P ^ 2)) ⟨2 * b, 2 * j, 2 * t⟩` when `InBox (shape P) ⟨b, j, t⟩`. -/
private theorem shape_sq_le_rung {P : Row 4} {b j t : ℕ} (hP : InBox (shape P) ⟨b, j, t⟩) :
    (shape (P ^ 2)).b ≤ 2 * b ∧ (shape (P ^ 2)).j ≤ 2 * j := by
  by_cases h0 : P = 0
  · subst h0; simp [shape, indexDegree]
  · have hPgen : toGen P ≠ 0 := fun hz => h0 (Koala6978.Jet4.Subcase2b.toGen_injective (hz.trans (map_zero _).symm))
    have hmul := shape4_mul_eq (k := GenericField) hPgen hPgen
    rw [← map_mul, ← sq, Koala6978.Jet4.Subcase2b.shape4_toGen, Koala6978.Jet4.Subcase2b.shape4_toGen] at hmul
    have h1 := hP.1; have h2 := hP.2.1; dsimp only at h1 h2
    exact ⟨by omega, by omega⟩

/-- Helper: `pure_sing_bound_77` with per-surface mark subsets `Γ_W` (via `bkk_4cut_bvp_5D_gen_sub`). -/
private theorem pure_sing_bound_77_sub {w_msg : I → K} {Γ Γ_sing : Finset K} {s : K → Polynomial K}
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
    (Γ_W : Ideal GeoJets → Finset K)
    (hΓW_sub : ∀ W ∈ Surfaces_in, Γ_W W ⊆ Γ_sing)
    (hSurf_cov : ∀ γ ∈ Γ_sing, ∃ W ∈ Surfaces_in, γ ∈ Γ_W W ∧ W ≤ markIdeal (extend (s γ)))
    (hW_cut : ∀ W (hWin : W ∈ Surfaces_in), (∃ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ))) →
      (multW : ℕ∞) ≤ cycleLength (intersectionIdeal f (separant f)) W
        (Ideal.mem_minimalPrimesFinset.mp (hSurf_sub hWin)).isPrime ∧
      ∃ Q_W : Row 4, (shape Q_W).b ≤ c_cut.1 ∧ (shape Q_W).j ≤ c_cut.2.1 ∧ toGeneric Q_W ∉ W ∧
        ∀ γ ∈ Γ_W W, W ≤ markIdeal (extend (s γ)) → OrderAt Q_W (extend (s γ)) l_cut) :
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
    have hproper_sep : ¬ f ∣ separant f := not_dvd_separant_of_irred hf ht1 (lt_of_le_of_lt (hf_box.2.2.trans (by omega : t1 ≤ j1)) hj_lt)
    have hmS : Messages6977 w_msg Γ_sing s := hm.mono hsub
    have hb := bkk_4cut_bvp_5D_gen_sub hmS f (separant f) hf ht1 hproper_sep hch0 hch_sep hch2 hch_cut hch4 hch0 hch_cut
      hc2_coords hf_all hsep_all Surfaces_in hSurf_sub Γ_W hΓW_sub hSurf_cov true true true (Nat.mul_pos hmultW hl_cut) hmultW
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
          · have hcl_C4 := cycleLength_cut_ge_of_vanishesTo hWp hQnot (Ideal.mem_minimalPrimesFinset.mp hC4m) hvan
            have hC4p := (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime
            have hWleC4 : W ≤ C4 := le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le
            have hfC4 : toGeneric f ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inl rfl)))
            have hsepC4 : toGeneric (separant f) ∈ C4 := hWleC4 ((Ideal.mem_minimalPrimesFinset.mp hWm).le (Ideal.subset_span (Or.inr rfl)))
            refine ⟨l_cut, hl_cut, hcl_C4, Or.inl ⟨le_rfl, ?_⟩⟩
            have hC4hit_W : ∃ γ ∈ Γ_W W, C4 ≤ markIdeal (extend (s γ)) := hC4hit
            rcases sing_prime_dichotomy (hmS.mono (hΓW_sub W hWin)) hf hf_box ht1 (by omega) hj_lt hj3t1 C4 hC4p hC4hit_W hfC4 hsepC4 with
              ⟨γ₀, hγ₀, huniq⟩ | ⟨ht2, k, hk1, hk2, hskC, hsk1_not⟩ | ⟨_, q_C, hqb, hqj, hqC, hsep_lf_not, _⟩
            · exact Or.inl ⟨rfl, γ₀, hγ₀, huniq⟩
            · have ht1_2 : 2 ≤ t1 := ht2.trans hf_box.2.2
              have hg_box : InBox (shape (separant^[k] f)) p_s1 := by
                have h1 := shape_iter_separant_le hf_box k
                exact ⟨h1.1.trans (by dsimp only [p_s1, pb]; omega), h1.2.1.trans (by dsimp only [p_s1]; omega),
                  h1.2.2.trans (by dsimp only [p_s1]; omega)⟩
              have hbvp_s1 : ∀ x y m, m ∈ (bvpPoly 133442 (separant^[k] f) 133437 x y).support → Allowed3 c4_j m := by
                have hc4_eq : c4_s1 = bjhLiftedCap p_s1 133437 := if_pos ht1_2
                exact fun x y => bvpPoly_allowed3_mono_r hp_s1 (by dsimp only [p_s1]; omega) hg_box (by omega : 133442 ≤ 133437 + 5)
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
            · have hlf_box : InBox (shape (lowerFlow q_C)) p_s2 := by
                have h1 := shape_lowerFlow_le hb1 (by omega : 2 ≤ j1) hqb hqj
                exact ⟨h1.1.trans (by dsimp only [p_s2, pb]; omega), h1.2.1, h1.2.2⟩
              by_cases hlfC : toGeneric (lowerFlow q_C) ∈ C4
              · have hbvp_s2 : ∀ x y m, m ∈ (bvpPoly 133442 (lowerFlow q_C) 133437 x y).support → Allowed3 c4_j m :=
                  fun x y => bvpPoly_allowed3_mono_r hp_s2 le_rfl hlf_box (by omega : 133442 ≤ 133437 + 5)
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
              · right; right; left; refine ⟨toGeneric (lowerFlow q_C), hlfC, fun m hm => ?_, fun γ hγ hC4M =>
                  K1_13_6_1.mem_markIdeal.mpr (atJet_lowerFlow_eq_zero_r (K1_13_6_1.mem_markIdeal.mp (hC4M hqC)))⟩
                have h0 := row4_allowed3_of_box hlf_box m hm
                have hc4s2_ge : p_s2.b ≤ c4_s2.1 ∧ p_s2.j ≤ c4_s2.2.1 := by
                  unfold c4_s2 bjhLiftedCap; dsimp only
                  have hJ : p_s2.j ≤ 4 + 133437 * (p_s2.j - 2) := by dsimp only [p_s2]; omega
                  have hB : p_s2.b ≤ max (1 + 133437 * (p_s2.b - 1)) (4 + 133437 * (p_s2.j - 2)) :=
                    (by dsimp only [p_s2]; omega : p_s2.b ≤ 1 + 133437 * (p_s2.b - 1)).trans (le_max_left _ _)
                  exact ⟨hB, hJ⟩
                exact allowed3_mono (hc4s2_ge.1.trans (le_max_right _ _)) (hc4s2_ge.2.trans (le_max_right _ _)) (Nat.zero_le _) h0
          · unfold VanishesTo at hvan; push Not at hvan
            obtain ⟨β, hβ_lt, hβ_not⟩ := hvan
            refine ⟨1, le_rfl, K1_13_6_3_6.length_pos (Ideal.mem_minimalPrimesFinset.mp hC4m).isPrime (Ideal.mem_minimalPrimesFinset.mp hC4m).le,
              Or.inr ⟨rfl, by omega, hasseDeriv β (toGeneric Q_W), hβ_not, ?_, fun γ hγ hC4M => ?_⟩⟩
            · have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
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
                  exact Finset.sup_le fun m hm =>
                    (by simp : m 3 ≤ (m + β) 3).trans (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm))
              intro m hm; rw [← hc_eq]; exact row4_allowed3_of_box hbox m hm
            · have hWM : W ≤ markIdeal (extend (s γ)) := (le_sup_left.trans (Ideal.mem_minimalPrimesFinset.mp hC4m).le).trans hC4M
              have hhd : toGeneric (hasseDeriv β Q_W) = hasseDeriv β (toGeneric Q_W) := by
                ext u; unfold toGeneric; rw [MvPolynomial.coeff_map, coeff_hasseDeriv,
                  coeff_hasseDeriv, MvPolynomial.coeff_map, map_mul]; congr 1; simp [Finsupp.prod]
              rw [← hhd]; apply K1_13_6_1.mem_markIdeal.mpr
              apply atJet_eq_zero_of_orderAt_5d (r := l_cut - multiOrder β) _ (Nat.sub_pos_of_lt hβ_lt)
              intro m hm
              have hcomm : K1_13.shiftJet (hasseDeriv β Q_W) (extend (s γ)) = hasseDeriv β (K1_13.shiftJet Q_W (extend (s γ))) :=
                shiftPoly_hasseDeriv (K1_13.jet (extend (s γ))) β Q_W
              rw [hcomm, MvPolynomial.mem_support_iff, coeff_hasseDeriv] at hm
              have hmb : m + β ∈ (K1_13.shiftJet Q_W (extend (s γ))).support :=
                MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, mul_zero])
              have hord := hQord γ hγ hWM (m + β) hmb
              unfold multiOrder at hord ⊢
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hord; omega)
    unfold pureSingCost bvpTerm; dsimp only; rw [hflag, ite_eq_right Bool.false_ne_true]
    simp only [↓reduceIte, errors6977, incidenceGap6977] at hb ⊢
    rw [show 13824 * multW * l_cut = 13824 * (multW * l_cut) by ring]
    exact hb

/-- **Mode-2 Kept-Surface Split (`rung_mode2_split_77`):**
    Runs Mode 2 on `T_in` WITHOUT requiring `¬ IsKeptSurface B_out ZP` (`B_out.shift = 1, c_out = (32160, 13920, 0)`),
    charging the EXACT SAME `rungZeroAncLeafCost b1 j1 t1 2 bk_in M we c_out 2` budget (`0` extra cost!)
    and returning `Γ_keep ⊆ Γ_F` where EVERY `γ ∈ Γ_keep` lies on a `W ∈ T_in` with `IsKeptSurface B_out W`,
    `toGeneric Q_230 ∈ W`, and a regular-invariant-noncontinued witness `g : Row 4` (`InBox ⟨b1, j1, t1⟩`)! -/
theorem rung_mode2_split_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_in B_out : Bank4Data Γ s) (bk_in : ℕ)
    (hBin_b : B_in.box.b = (bankCap bk_in).1) (hBin_j : B_in.box.j = (bankCap bk_in).2.1)
    (hBin_ch : B_in.box.j ≤ B_in.box.b) (hBin_pos : 1 ≤ B_in.box.b ∧ 1 ≤ B_in.box.j)
    (hBin_cap : B_in.box.b ≤ 35000 ∧ B_in.box.j ≤ 15000)
    (hBin_sym_pos : 0 < B_in.symCount)
    (hBin_need_lt : B_in.layerNeed - B_in.shift * B_in.symCount ≤ 400 * B_in.symCount)
    {c_out : BJHCap} (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_lo : 2300 ≤ c_out.1 ∧ 400 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift = 1)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (regOnly : Bool)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hF_ndvd230 : ¬ F ∣ Q_230)
    (hQ230_on : if regOnly then (F, separant F) ∈ BadPairs ∧ K1_13.TrueWeightLE (separant F) 2000000000 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → atJet Q_230 (extend (s γ)) = 0
      else ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 1143) (hj_cap : j1 ≤ 163)
    (T_in : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_in, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_in ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3)))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    {M we : ℕ} (hM : 1 ≤ M) (hwe : 1 ≤ we)
    (hchk : checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
      (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true ∨
      ((∀ r ∈ Finset.Icc 1 B_in.maxOrder, 596 < r → B_in.d r = 0) ∧
      Koala6978.Jet4.Subcase2bBoxUb.cutCheck (596 - B_in.shift) B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
      (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true)) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)) (gOf : Ideal GeoJets → Row 4),
      Γ_keep ⊆ Γ_F ∧ S_keep ⊆ T_in ∧
      (Γ_F \ Γ_keep).card ≤ rungZeroAncLeafCost b1 j1 t1 2 bk_in M we c_out (B_out.shift + 1) ∧
      (∀ W ∈ S_keep, toGeneric F ∈ W ∧ IsKeptSurface B_out W ∧
        (∃ Q_d : Row 4, ¬ F ∣ Q_d ∧ (shape F).b * (shape Q_d).b < K1.p ∧ (intersectionIdeal F Q_d).IsMinimalPrime W) ∧
        InBox (shape (gOf W)) ⟨b1, j1, t1⟩ ∧ toGeneric (gOf W) ∈ W ∧ toGeneric (separant (gOf W)) ∉ W ∧
        Invariant (gOf W) W ∧ toGeneric (K1_13_6.membershipTest (gOf W)) ∉ W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) ∧
        atJet (separant (gOf W)) (extend (s γ)) ≠ 0 ∧
        ∀ C : K1_13_6_3.JetIdeal,
          (divisorIdeal W (K1_13_6.membershipTest (gOf W))).IsMinimalPrime C → Invariant (gOf W) C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hprod_lt_sep : (shape F).b * (shape (separant F)).b < K1.p := by
    have h1 : (shape F).b ≤ 1143 := hF_box.1.trans hb_cap
    have h2 : (shape (separant F)).b ≤ 1143 := by have hs := (shape_separant_le hF_box).1; dsimp only at hs; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨ZP, _, hFZ, hZle⟩ := hcov γ hγ; exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
  have hwe_le : we ≤ 400 := by
    have h1 : (we - 1) * B_in.symCount < B_in.layerNeed - B_in.shift * B_in.symCount := by
      rcases hchk with h | ⟨_,h⟩
      · exact mul_pred_lt_of_checkFactorFailBox4Weff h
      · unfold Koala6978.Jet4.Subcase2bBoxUb.cutCheck at h
        simp only [show M ≠ 0 by omega, show we ≠ 0 by omega, decide_false, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact lt_of_le_of_lt (Nat.le_add_right _ _) h.2
    have h2 : (we - 1) * B_in.symCount < 400 * B_in.symCount := lt_of_lt_of_le h1 hBin_need_lt
    have h3 : we - 1 < 400 := (Nat.mul_lt_mul_right hBin_sym_pos).mp h2
    omega
  have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
  obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
    Koala6978.Jet4.Subcase2bSing.exists_bank_cut_split B_in F hF_gen hM hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
  let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
  have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
    dite_eq_left hZp
  have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  let S_hi := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ M + 1 ≤ ordF ZP
  have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
      have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
        unfold toGeneric separant; ext m
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
      have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
        (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
      rw [h2] at h1; omega
    have hsepZ : toGeneric (separant F) ∈ ZP :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp (by omega)
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
  let HasK (ZP : Ideal GeoJets) : Prop :=
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ ZP ∧ toGeneric (separant (separant^[k] F)) ∉ ZP
  let kHi (ZP : Ideal GeoJets) : ℕ := if h : HasK ZP then Classical.choose h else 0
  let IsHiCut (ZP : Ideal GeoJets) (γ : K) : Prop :=
    ¬ IsKeptSurface B_out ZP ∨ (regOnly = false ∧ toGeneric Q_230 ∉ ZP) ∨
    (HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ)) = 0)
  let Γ_hi_cut := Γ_F.filter fun γ => ∃ ZP ∈ S_hi, ZP ≤ markIdeal (extend (s γ)) ∧ IsHiCut ZP γ
  let Γ_rest := Γ_F \ Γ_hi_cut
  let Γ_W_hi (ZP : Ideal GeoJets) : Finset K := Γ_hi_cut.filter fun γ => IsHiCut ZP γ
  have hΓ_hi_card : Γ_hi_cut.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) c_out (B_out.shift + 1) (M * (M + 1)) := by
    refine pure_sing_bound_77_sub hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, _⟩ := (Finset.mem_filter.mp hγ).2
        exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZhi)).le
          (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
      hch_out hc_out_t0 (by omega) (Nat.mul_pos hM (by omega))
      S_hi hS_hi_sub Γ_W_hi (fun _ _ => Finset.filter_subset _ _)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, hcut⟩ := (Finset.mem_filter.mp hγ).2
        exact ⟨ZP, hZhi, Finset.mem_filter.mpr ⟨hγ, hcut⟩, hZle⟩)
      (fun ZP hZin hWhit => by
        have hZf := Finset.mem_filter.mp hZin
        have hTi := hT_in ZP hZf.1
        have _ : ZP.IsPrime := hTi.1
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
        have hord_hi : M + 1 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
        have hsep_ord : M ≤ orderAtPrime ZP (toGeneric (separant F)) := by
          have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
            unfold toGeneric separant; ext m
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
          have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
            (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          rw [h2] at h1; omega
        have hcl : ((M * (M + 1) : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
          have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
            (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          have hle : M * (M + 1) ≤ orderAtPrime ZP (toGeneric F) * orderAtPrime ZP (toGeneric (separant F)) := by
            calc M * (M + 1) = (M + 1) * M := Nat.mul_comm _ _
              _ ≤ _ := Nat.mul_le_mul hord_hi hsep_ord
          exact (ENat.natCast_le_natCast.mpr hle).trans hmul
        refine ⟨hcl, ?_⟩
        by_cases hnk : ¬ IsKeptSurface B_out ZP
        · obtain ⟨_, Q_Z, hQb, hQnot, hQord⟩ :=
            exists_surface_cut_of_pair B_out hF ht1 hproper_sep hprod_lt_sep hWm hnk
          exact ⟨Q_Z, hBout_b ▸ hQb.1, hBout_j ▸ hQb.2.1, hQnot,
            fun γ hγ _ => hQord γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)⟩
        · by_cases h230 : regOnly = false ∧ toGeneric Q_230 ∉ ZP
          · have hsq := shape_sq_le_rung hQ230_box
            have hQall : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0 := by
              have h := hQ230_on; simp only [h230.1, Bool.false_eq_true, ↓reduceIte] at h; exact h
            refine ⟨Q_230 ^ 2, hsq.1.trans (by omega), hsq.2.trans (by omega),
              fun hm => h230.2 (hTi.1.mem_of_pow_mem 2 (by unfold toGeneric at hm; rwa [map_pow] at hm)),
              fun γ hγ _ => ?_⟩
            rw [hBout_sh, sq]
            exact Koala6978.Jet4.Subcase2bCase2a.orderAt_mul_row
              (orderAt_one_of_atJet_zero (hQall γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)))
              (orderAt_one_of_atJet_zero (hQall γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)))
          · push Not at hnk
            obtain ⟨γ₀, hγ₀, _⟩ := hWhit
            have hcut₀ : HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ₀)) = 0 := by
              rcases (Finset.mem_filter.mp hγ₀).2 with h1 | h2 | h3
              · exact absurd hnk h1
              · exact absurd h2 h230
              · exact h3
            have hk_spec := Classical.choose_spec hcut₀.1
            have hkeq : kHi ZP = Classical.choose hcut₀.1 := dite_eq_left hcut₀.1
            have hsh_k := shape_separant_le (shape_iter_separant_le hF_box (kHi ZP))
            have hsq := shape_sq_le_rung hsh_k
            have hnot_k : toGeneric (separant (separant^[kHi ZP] F)) ∉ ZP := by rw [hkeq]; exact hk_spec.2.2.2
            refine ⟨(separant (separant^[kHi ZP] F)) ^ 2, hsq.1.trans (by omega), hsq.2.trans (by omega),
              fun hm => hnot_k (hTi.1.mem_of_pow_mem 2 (by unfold toGeneric at hm; rwa [map_pow] at hm)),
              fun γ hγ _ => ?_⟩
            have hsep0 : atJet (separant (separant^[kHi ZP] F)) (extend (s γ)) = 0 := by
              rcases (Finset.mem_filter.mp hγ).2 with h1 | h2 | h3
              · exact absurd hnk h1
              · exact absurd h2 h230
              · exact h3.2
            rw [hBout_sh, sq]
            exact Koala6978.Jet4.Subcase2bCase2a.orderAt_mul_row
              (orderAt_one_of_atJet_zero hsep0) (orderAt_one_of_atJet_zero hsep0))
  -- Now run `rung_enx_mode_core_77` on `Γ_rest` with `S_lo` AND `S_hi_rem`!
  let S_lo := T_in.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ M
  let S_hi_rem := S_hi.filter fun ZP => IsKeptSurface B_out ZP ∧ (regOnly = true ∨ toGeneric Q_230 ∈ ZP)
  have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
    have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
  have hS_hi_rem_sub : S_hi_rem ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset :=
    (Finset.filter_subset _ _).trans hS_hi_sub
  obtain ⟨Γ_keep, S_keep, gOf, hkeep_sub, hSsub, hrest_card, hSsp, hkeep_spec⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_rest)
    (c_out := c_out) hm
    (Finset.sdiff_subset.trans hsub) B_out
    hBout_b hBout_j hch_out hc_out_t0 ⟨by omega, by omega⟩ hc_out_b hc_out_j (by omega)
    hQ230_box regOnly BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
    hF hF_ndvd230 (by
      cases hr : regOnly
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hQ230_on ⊢
        exact fun γ hγ => hQ230_on γ (hsub (Finset.mem_sdiff.mp hγ).1)
      · simp only [hr, ↓reduceIte] at hQ230_on ⊢
        exact ⟨hQ230_on.1, hQ230_on.2.1, fun γ hγ hs => hQ230_on.2.2 γ (hsub (Finset.mem_sdiff.mp hγ).1) hs⟩)
    hF_box ht1 hb1 hj3 ht1_ge h3t hb_cap hj_cap
    hF_not_Q hBin_pos hBin_ch hQbox hBin_cap.1 hBin_cap.2 hwe hwe_le true (fun h => absurd h (by decide))
    false S_lo hS_lo_sub S_hi_rem hS_hi_rem_sub
    (fun W hW => by
      have hWf := Finset.mem_filter.mp hW
      have hWhi := Finset.mem_filter.mp hWf.1
      have hWm_sep := Ideal.mem_minimalPrimesFinset.mp (hS_hi_rem_sub hW)
      refine ⟨hWf.2.1, ?_, ?_⟩
      · rcases hWf.2.2 with hr | hq
        · have hbp : (F, separant F) ∈ BadPairs := by have h := hQ230_on; simp only [hr, ↓reduceIte] at h; exact h.1
          exact Or.inr ⟨hr, hbp, hWm_sep.le (Ideal.subset_span (Or.inr (Set.mem_singleton _)))⟩
        · exact Or.inl hq
      · intro g hg hsep hinv
        rcases hWf.2.2 with hr | hq
        · have h := hQ230_on; simp only [hr, ↓reduceIte] at h
          exact ⟨(F, separant F), h.1, hWm_sep.le, Or.inl h.2.1⟩
        · exact (hT_in W hWhi.1).2.2.2 hq g hg hsep hinv)
    (fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
      by_cases hord_le : ordF ZP ≤ M
      · exact Or.inl ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩
      · have hZhi : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, by omega⟩
        have hncut : ¬ IsHiCut ZP γ := fun hc =>
          hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZhi, hZle, hc⟩)
        have hkeep : IsKeptSurface B_out ZP := by_contra fun h => hncut (Or.inl h)
        have h230 : regOnly = true ∨ toGeneric Q_230 ∈ ZP := by
          cases hr : regOnly
          · right; by_contra h; exact hncut (Or.inr (Or.inl ⟨hr, h⟩))
          · left; rfl
        refine Or.inr ⟨ZP, Finset.mem_filter.mpr ⟨hZhi, hkeep, h230⟩, hZle, fun hk h0 => ?_⟩
        apply hncut; right; right
        have hkeq : kHi ZP = Classical.choose hk := dite_eq_left hk
        exact ⟨hk, hkeq ▸ h0⟩)
    (fun h => absurd h (by decide))
    (fun ZP hZin => by
      have hZf := Finset.mem_filter.mp hZin
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ M := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
      have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
        hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
      exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, hTi.2.2.2⟩)
  have hcbk_eq : (B_in.box.b, B_in.box.j, 0) = bankCap bk_in := by
    rcases hbc : bankCap bk_in with ⟨a, b, c⟩
    have hc0 : c = 0 := by
      have : (bankCap bk_in).2.2 = 0 := by unfold bankCap; split_ifs <;> rfl
      rw [hbc] at this; exact this
    rw [hBin_b, hBin_j, hbc, hc0]
  rw [hcbk_eq] at hrest_card
  simp only [Bool.false_eq_true, ↓reduceIte] at hrest_card
  refine ⟨Γ_keep, S_keep, gOf, hkeep_sub.trans Finset.sdiff_subset, ?_, ?_, ?_, hkeep_spec⟩
  · intro W hW
    rcases Finset.mem_union.mp (hSsub hW) with hWlo | hWhi
    · exact (Finset.mem_filter.mp hWlo).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hWhi).1).1
  · have hcov_bad : Γ_F \ Γ_keep ⊆ (Γ_rest \ Γ_keep) ∪ Γ_hi_cut := fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      by_cases hh : γ ∈ Γ_hi_cut
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hγf.1, hh⟩, hγf.2⟩)
    have hsplit := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
    unfold rungZeroAncLeafCost; dsimp only
    simp only [show (2 == 0) = false by decide, show (2 == 3) = false by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro W hW
    obtain ⟨hWk, _, hg_box, hgW, hsepgW, hinvg, hmtg⟩ := hSsp W hW
    rcases Finset.mem_union.mp (hSsub hW) with hWlo | hWhi
    · have hWf := Finset.mem_filter.mp hWlo
      have hprod_in : (shape F).b * (shape Q_in).b < K1.p :=
        (Nat.mul_le_mul (hF_box.1.trans hb_cap) (hQbox.1.trans hBin_cap.1)).trans_lt (by decide)
      exact ⟨hWf.2.1, hWk, ⟨Q_in, hF_not_Q, hprod_in, Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hWlo)⟩,
        hg_box, hgW, hsepgW, hinvg, hmtg⟩
    · have hWf := Finset.mem_filter.mp (Finset.mem_filter.mp hWhi).1
      exact ⟨hWf.2.1, hWk, ⟨separant F, hproper_sep, hprod_lt_sep, Ideal.mem_minimalPrimesFinset.mp (hS_hi_rem_sub hWhi)⟩,
        hg_box, hgW, hsepgW, hinvg, hmtg⟩

/-- **Pure Non-Main Kept-Surface Split (`rung_nonmain_keep_split_77`):**
    For the 7 tiny `mode = 0` boxes (`b1 ≤ 73, j1 ≤ 13, t1 ≤ 4`) on `T_24K1` (`B_in = B_out = B_24K1, M = 1, we = 337`),
    splits `Γ_F` (marks on `T_24K1`) into `Γ_keep` (regular-invariant-noncontinued with `Q_230 ∈ W`) and `Γ_F \ Γ_keep`
    with ZERO `enx + z_out` cost (`skipMain = true`) and tiny `pureSingCost(..., c230, 1, 2)` on `S_hi`! -/
theorem rung_nonmain_keep_split_77 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_24K1 : Bank4Data Γ s)
    (hB_b : B_24K1.box.b = 32160) (hB_j : B_24K1.box.j = 13920) (hB_sh : B_24K1.shift = 1)
    (hB_sym_pos : 0 < B_24K1.symCount)
    (hB_need_lt : B_24K1.layerNeed - B_24K1.shift * B_24K1.symCount ≤ 400 * B_24K1.symCount)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F)) (hF_ndvd230 : ¬ F ∣ Q_230)
    {b0 b1 j0 j1 t0 t1 : ℕ}
    (hF_box : InBox (shape F) ⟨b1, j1, t1⟩) (hF_lo : b0 ≤ (shape F).b ∧ j0 ≤ (shape F).j ∧ t0 ≤ (shape F).t)
    (ht1 : 1 ≤ (shape F).t)
    (hb1 : 1 ≤ b1) (hj3 : 3 ≤ j1) (ht1_ge : 1 ≤ t1) (h3t : 3 * t1 ≤ j1)
    (hb_cap : b1 ≤ 308) (hj_cap : j1 ≤ 129)
    (T_24K1 : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_24K1, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K1 ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_24K1, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    {we : ℕ} (hwe : 1 ≤ we)
    (hchk : checkFactorFailBox4Weff B_24K1.box.b B_24K1.box.j B_24K1.box.t b0 j0 t0 B_24K1.symCount
      (B_24K1.layerNeed - B_24K1.shift * B_24K1.symCount) 1 we = true) :
    let pb := max b1 j1; let bf := max pb (max (j1 + 1) 5); let jf := max j1 4
    let c0 : BJHCap := (bf, jf, 0)
    let c1 : BJHCap := (32160, 13920, 0)
    let c0_sep : BJHCap := (max (pb - 1) (max (j1 - 3) 4), max (j1 - 3) 4, 0)
    let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
    let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
    let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
    let c230 : BJHCap := (308, 129, 0)
    let c4b : BJHCap := bjhLiftedCap ⟨pb, j1, t1⟩ 133437
    let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (j1 + 1), j1 + 1, 1⟩ 133437
    let c4_u : BJHCap := (max c4b.1 c4_s2.1, max c4b.2.1 c4_s2.2.1, max c4b.2.2 c4_s2.2.2)
    ∃ Γ_keep : Finset K, Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤
        (bvpTerm c0 c230 c2 c230 c4b 1 + bvpTerm c0 c230 c2 c3p c4b 1) +
        (bvpTerm c0 c1 c2 c230 c4b we + cdivNat (bjhMixFast c0 c1 c2 c230 c230) (13824 * we)) +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * 308) + 2 * 133671 * (bf * 308)) +
        (bvpTerm c0 c0_sep c2_s c2_s c4_s2 1 + cdivNat (bjhMixFast c0 c0_sep c2_s c2_s c0) 13824) +
        (bvpTerm c0 c1 c2_s c0_sep c4_u we + cdivNat (bjhMixFast c0 c1 c2_s c0_sep c0) (13824 * we)) +
        singNiKCost b1 j1 t1 c0 +
        (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
        bf * bf + b1 + pureSingCost b1 j1 t1 c0 c230 1 2 ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ T_24K1, toGeneric F ∈ W ∧ IsKeptSurface B_24K1 W ∧ toGeneric Q_230 ∈ W ∧
        W ≤ markIdeal (extend (s γ)) ∧
        ∃ g : Row 4, InBox (shape g) ⟨b1, j1, t1⟩ ∧ toGeneric g ∈ W ∧ toGeneric (separant g) ∉ W ∧
          Invariant g W ∧ toGeneric (K1_13_6.membershipTest g) ∉ W ∧ atJet (separant g) (extend (s γ)) ≠ 0 ∧
          ∀ C : K1_13_6_3.JetIdeal,
            (divisorIdeal W (K1_13_6.membershipTest g)).IsMinimalPrime C → Invariant g C → ¬ C ≤ markIdeal (extend (s γ)) := by
  classical
  dsimp only
  have hK1p_big : 2000000000 < K1.p := by decide
  have hj_lt : j1 < K1.p := by omega
  have ht_lt : t1 < K1.p := by omega
  have hproper_sep : ¬ F ∣ separant F := not_dvd_separant_of_irred hF ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  have hF_on : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
    obtain ⟨ZP, _, hFZ, hZle⟩ := hcov γ hγ; exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
  have hwe_le : we ≤ 400 := by
    have h1 := mul_pred_lt_of_checkFactorFailBox4Weff hchk
    have h2 : (we - 1) * B_24K1.symCount < 400 * B_24K1.symCount := lt_of_lt_of_le h1 hB_need_lt
    have h3 : we - 1 < 400 := (Nat.mul_lt_mul_right hB_sym_pos).mp h2
    omega
  have hF_sh4 : b0 ≤ (shape4 (toGen F)).b ∧ j0 ≤ (shape4 (toGen F)).j ∧ t0 ≤ (shape4 (toGen F)).t := by
    rw [Koala6978.Jet4.Subcase2b.shape4_toGen F]; exact hF_lo
  obtain ⟨r, k, Q_in, hr, _, hQ0, hQbox, hF_not_Q_gen, hF_not_Q, _, _, _, hQ_kept⟩ :=
    exists_bank_cut_Weff B_24K1 F hF_gen le_rfl hwe hF_sh4.1 hF_sh4.2.1 hF_sh4.2.2 hchk
  let ordF (ZP : Ideal GeoJets) : ℕ := if h : ZP.IsPrime then @orderAtPrime ZP h (toGeneric F) else 0
  have hordF_eq (ZP : Ideal GeoJets) (hZp : ZP.IsPrime) : ordF ZP = @orderAtPrime ZP hZp (toGeneric F) :=
    dite_eq_left hZp
  have hsep_ne0 : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 (lt_of_le_of_lt hF_box.2.2 ht_lt)
  let S_hi := T_24K1.filter fun ZP => toGeneric F ∈ ZP ∧ 2 ≤ ordF ZP
  have hS_hi_sub : S_hi ⊆ (intersectionIdeal F (separant F)).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_hi : 2 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hsep_ord : 1 ≤ orderAtPrime ZP (toGeneric (separant F)) := by
      have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
        unfold toGeneric separant; ext m
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
      have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
        (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
      rw [h2] at h1; omega
    have hsepZ : toGeneric (separant F) ∈ ZP :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)).mp hsep_ord
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hproper_sep hTi.1 hTi.2.1 hZf.2.1 hsepZ)
  let HasK (ZP : Ideal GeoJets) : Prop :=
    ∃ k, 1 ≤ k ∧ k < (shape F).t ∧ toGeneric (separant^[k] F) ∈ ZP ∧ toGeneric (separant (separant^[k] F)) ∉ ZP
  let kHi (ZP : Ideal GeoJets) : ℕ := if h : HasK ZP then Classical.choose h else 0
  let IsHiCut (ZP : Ideal GeoJets) (γ : K) : Prop :=
    toGeneric Q_230 ∉ ZP ∨ (HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ)) = 0)
  let Γ_hi_cut := Γ_F.filter fun γ => ∃ ZP ∈ S_hi, ZP ≤ markIdeal (extend (s γ)) ∧ IsHiCut ZP γ
  let Γ_rest := Γ_F \ Γ_hi_cut
  let Γ_W_hi (ZP : Ideal GeoJets) : Finset K := Γ_hi_cut.filter fun γ => IsHiCut ZP γ
  have hΓ_hi_card : Γ_hi_cut.card ≤
      pureSingCost b1 j1 t1 (max (max b1 j1) (max (j1 + 1) 5), max j1 4, 0) (308, 129, 0) 1 2 := by
    refine pure_sing_bound_77_sub hm ((Finset.filter_subset _ _).trans hsub) hF hF_box ht1 hj_lt
      hb1 hj3 ht1_ge h3t (fun γ hγ => hF_on γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, _⟩ := (Finset.mem_filter.mp hγ).2
        exact K1_13_6_1.mem_markIdeal.mp (hZle ((Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZhi)).le
          (Ideal.subset_span (Or.inr (Set.mem_singleton _))))))
      ⟨by decide, by decide⟩ rfl le_rfl (by decide)
      S_hi hS_hi_sub Γ_W_hi (fun _ _ => Finset.filter_subset _ _)
      (fun γ hγ => by
        obtain ⟨ZP, hZhi, hZle, hcut⟩ := (Finset.mem_filter.mp hγ).2
        exact ⟨ZP, hZhi, Finset.mem_filter.mpr ⟨hγ, hcut⟩, hZle⟩)
      (fun ZP hZin hWhit => by
        have hZf := Finset.mem_filter.mp hZin
        have hTi := hT_in ZP hZf.1
        have _ : ZP.IsPrime := hTi.1
        have hWm := Ideal.mem_minimalPrimesFinset.mp (hS_hi_sub hZin)
        have hord_hi : 2 ≤ orderAtPrime ZP (toGeneric F) := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
        have hsep_ord : 1 ≤ orderAtPrime ZP (toGeneric (separant F)) := by
          have h2 : MvPolynomial.pderiv (3 : Fin 4) (toGeneric F) = toGeneric (separant F) := by
            unfold toGeneric separant; ext m
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]; simp
          have h1 := orderAtPrime_pderiv_ge ZP (3 : Fin 4) (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)
            (by rw [h2]; exact K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          rw [h2] at h1; omega
        have hcl : ((2 : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal F (separant F)) ZP hWm.isPrime := by
          have hmul := cycleLength_ge_mul_orderAtPrime ZP hWm.isPrime hTi.2.1 F (separant F)
            (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hsep_ne0)
          exact (ENat.natCast_le_natCast.mpr (by calc 2 = 2 * 1 := rfl
            _ ≤ _ := Nat.mul_le_mul hord_hi hsep_ord)).trans hmul
        refine ⟨hcl, ?_⟩
        by_cases h230 : toGeneric Q_230 ∉ ZP
        · exact ⟨Q_230, hQ230_box.1, hQ230_box.2.1, h230,
            fun γ hγ _ => orderAt_one_of_atJet_zero (hQ230_on γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1))⟩
        · push Not at h230
          obtain ⟨γ₀, hγ₀, _⟩ := hWhit
          have hcut₀ : HasK ZP ∧ atJet (separant (separant^[kHi ZP] F)) (extend (s γ₀)) = 0 :=
            (Finset.mem_filter.mp hγ₀).2.resolve_left (not_not.mpr h230)
          have hk_spec := Classical.choose_spec hcut₀.1
          have hkeq : kHi ZP = Classical.choose hcut₀.1 := dite_eq_left hcut₀.1
          have hsh_k := shape_separant_le (shape_iter_separant_le hF_box (kHi ZP))
          have hnot_k : toGeneric (separant (separant^[kHi ZP] F)) ∉ ZP := by rw [hkeq]; exact hk_spec.2.2.2
          have hkb : (shape (separant (separant^[kHi ZP] F))).b ≤ 308 := by
            have h1 := hsh_k.1; dsimp only at h1; omega
          have hkj : (shape (separant (separant^[kHi ZP] F))).j ≤ 129 := by
            have h1 := hsh_k.2.1; dsimp only at h1; omega
          refine ⟨separant (separant^[kHi ZP] F), hkb, hkj,
            hnot_k, fun γ hγ _ =>
              orderAt_one_of_atJet_zero ((Finset.mem_filter.mp hγ).2.resolve_left (not_not.mpr h230)).2⟩)
  let S_lo := T_24K1.filter fun ZP => toGeneric F ∈ ZP ∧ ordF ZP ≤ 1
  let S_hi_rem := S_hi.filter fun ZP => toGeneric Q_230 ∈ ZP
  have hS_lo_sub : S_lo ⊆ (intersectionIdeal F Q_in).minimalPrimesFinset := fun ZP hZP => by
    have hZf := Finset.mem_filter.mp hZP
    have hTi := hT_in ZP hZf.1
    have _ : ZP.IsPrime := hTi.1
    have hord_le : orderAtPrime ZP (toGeneric F) ≤ 1 := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
    have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
      (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
    have hQ_inZ := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).1
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hF_not_Q hTi.1 hTi.2.1 hZf.2.1 hQ_inZ)
  obtain ⟨Γ_keep, S_keep, gOf, hkeep_sub, hSsub, hrest_card, hSsp, hkeep_spec⟩ := rung_enx_mode_core_77 (Γ_lo := Γ_rest)
    (c_out := (32160, 13920, 0)) hm
    (Finset.sdiff_subset.trans hsub) B_24K1
    hB_b hB_j ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) (by omega)
    hQ230_box false BadPairs
    (fun pq hpq => by
      obtain ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hBad pq hpq
      exact ⟨b_a, j_a, t_a, h1, h2, h3, h4, h5, h6, h7, h8, fun m hm => (h9 m hm).trans (by norm_num)⟩)
    (fun γ hγ => hnot_g2 γ (Finset.mem_sdiff.mp hγ).1)
    hF hF_ndvd230 (fun γ hγ => hQ230_on γ (hsub (Finset.mem_sdiff.mp hγ).1))
    hF_box ht1 hb1 hj3 ht1_ge h3t (by omega) (by omega)
    hF_not_Q ⟨by omega, by omega⟩ (by omega) hQbox (by omega) (by omega) hwe hwe_le true (fun h => absurd h (by decide))
    true S_lo hS_lo_sub S_hi_rem ((Finset.filter_subset _ _).trans hS_hi_sub)
    (fun W hW => by
      have hWf := Finset.mem_filter.mp hW
      have hWhi := Finset.mem_filter.mp hWf.1
      have hTi := hT_in W hWhi.1
      exact ⟨hTi.2.2.1, Or.inl hWf.2, fun g hg hsep hinv => by
        obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2 hWf.2 g hg hsep hinv
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
        exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
    (fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγf.1
      by_cases hord_le : ordF ZP ≤ 1
      · exact Or.inl ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hFZ, hord_le⟩, hZle⟩
      · have hZhi : ZP ∈ S_hi := Finset.mem_filter.mpr ⟨hZin, hFZ, by omega⟩
        have hncut : ¬ IsHiCut ZP γ := fun hc =>
          hγf.2 (Finset.mem_filter.mpr ⟨hγf.1, ZP, hZhi, hZle, hc⟩)
        have h230 : toGeneric Q_230 ∈ ZP := by_contra fun h => hncut (Or.inl h)
        refine Or.inr ⟨ZP, Finset.mem_filter.mpr ⟨hZhi, h230⟩, hZle, fun hk h0 => ?_⟩
        apply hncut; right
        have hkeq : kHi ZP = Classical.choose hk := dite_eq_left hk
        exact ⟨hk, hkeq ▸ h0⟩)
    (fun _ W hW => (hT_in W (Finset.mem_filter.mp hW).1).2.2.1)
    (fun ZP hZin => by
      have hZf := Finset.mem_filter.mp hZin
      have hTi := hT_in ZP hZf.1
      have _ : ZP.IsPrime := hTi.1
      have hord_le : orderAtPrime ZP (toGeneric F) ≤ 1 := by have h := hZf.2.2; rwa [hordF_eq ZP hTi.1] at h
      have hord1 : 1 ≤ orderAtPrime ZP (toGeneric F) :=
        (Koala6978.Jet4.Descent.orderAtPrime_ge_one_iff ZP (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero)).mpr hZf.2.1
      have hwe_le' := (hQ_kept ZP hTi.2.1 hTi.2.2.1 hord1 hord_le).2
      have hmul := cycleLength_ge_mul_orderAtPrime ZP (Ideal.mem_minimalPrimesFinset.mp (hS_lo_sub hZin)).isPrime
        hTi.2.1 F Q_in (K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero) (K1_13_6_3_6.toGeneric_ne_zero hQ0)
      exact ⟨(ENat.natCast_le_natCast.mpr hwe_le').trans hmul, fun hq g hg hsep hinv => by
        obtain ⟨pq, hpq, hle⟩ := hTi.2.2.2 hq g hg hsep hinv
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htw2⟩ := hBad pq hpq
        exact ⟨pq, hpq, hle, Or.inl htw2⟩⟩)
  rw [hB_b, hB_j] at hrest_card
  simp only [↓reduceIte, zero_add] at hrest_card
  refine ⟨Γ_keep, hkeep_sub.trans Finset.sdiff_subset, ?_, ?_⟩
  · have hcov_bad : Γ_F \ Γ_keep ⊆ (Γ_rest \ Γ_keep) ∪ Γ_hi_cut := fun γ hγ => by
      have hγf := Finset.mem_sdiff.mp hγ
      by_cases hh : γ ∈ Γ_hi_cut
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hγf.1, hh⟩, hγf.2⟩)
    have hsplit := (Finset.card_le_card hcov_bad).trans (Finset.card_union_le _ _)
    omega
  · intro γ hγ
    obtain ⟨W, hWs, hWle, hsep, hnos⟩ := hkeep_spec γ hγ
    obtain ⟨hWk, hW230, hg_box, hgW, hsepgW, hinvg, hmtg⟩ := hSsp W hWs
    have hW230' : toGeneric Q_230 ∈ W := hW230.resolve_right (by simp)
    rcases Finset.mem_union.mp (hSsub hWs) with hWlo | hWhi
    · have hWf := Finset.mem_filter.mp hWlo
      exact ⟨W, hWf.1, hWf.2.1, hWk, hW230', hWle, gOf W, hg_box, hgW, hsepgW, hinvg, hmtg, hsep, hnos⟩
    · have hWf := Finset.mem_filter.mp (Finset.mem_filter.mp hWhi).1
      exact ⟨W, hWf.1, hWf.2.1, hWk, hW230', hWle, gOf W, hg_box, hgW, hsepgW, hinvg, hmtg, hsep, hnos⟩

end
end Koala6978.Jet4.Subcase2bSingRung
