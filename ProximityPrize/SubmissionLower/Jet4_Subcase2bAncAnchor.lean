import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryCore2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncRow3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

/-!
# `Anchor66` (`m = 66` Row-5 Anchor) Bound for Operation Mog-6976 (`Jet4_Subcase2bAncAnchor`)

Factors `P_anc : Row 5` from `anchor66_exists_xdeg` (`B ≤ 90, J ≤ 43, H ≤ 8`) in `GeoJets5`:
- `h ≥ 1` factors `f`:
  - Regular marks (`atJet (leadRow4 f) ≠ 0`): `case2a_factor_bound_77` (`≤ case2aRegCost60 90 j_f h_f`),
  - Lead marks (`atJet (leadRow4 f) = 0`): factor `leadRow4 f` (`b ≤ b_f - h_f, j ≤ j_f - 4*h_f`) in `GenJets`.
- `h = 0` factors `f`: lower directly to `Row 4`.
- Every resulting `Row 4` factor `F`:
  - `t = 0`: `row2_factor_bound_30` or `row3_oneshot_bound_77` + `row3_anchor66_ok_a/b/c` (`≤ 30 B * W17(F)`),
  - `t ≥ 1, ¬ G_230`: `anchor66_row4_ng_bound_76` (`≤ 32 B * W17(F)`),
  - `t ≥ 1, G_230 ∩ Pers24B`: `anchor66_row4_g230_pers_bound_76` (`≤ 56 B * W17(F) = 30 B + 26 B` deduped via `G230_p`),
  - `t ≥ 1, G_230 \ Pers24B`: `anchor66_row4_g230_np_bound_76` (`≤ 155 B * W17(F) = 30 B + 125 B` deduped via `G230_np`).

Final bound (`anchor66_bound_76`):
`Γ_in.card ≤ 79,750,000,000,000 + 26,000,000,000 * W17(G230_p) + 125,000,000,000 * W17(G230_np)`.
-/

namespace Koala6978.Jet4.Subcase2bAncAnchor

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal)
open Koala6978.Jet4 (Row5 GeoJets5 toGenericField5 evalGeneric5 polyToGeneric polyToGeneric_injective
  toGenericField5_injective support_toGenericField5 totalDegree_toGenericField5
  evalGeneric5_toGenericField5 atJet_eq_zero_iff_evalGeneric5)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77 liftRow4To5)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen
  clearDenom_irred_genToRow4)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor genToGeo_toGen)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface leadRow4 leadRow4_ne_zero leadRow4_bounds
  case2a_factor_bound_77 anchor66_exists_xdeg)
open Koala6978.Jet4.Subcase2bBudgets (case2aRegCost60)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncRow3 (row2_factor_bound_30 row3_oneshot_bound_77)
open Koala6978.Jet4.Subcase2bAncillaryDefs (row3_anchor66_ok_a row3_anchor66_ok_b row3_anchor66_ok_c)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (anchor66_row4_ng_bound_76 anchor66_row4_g230_pers_bound_76
  anchor66_row4_g230_np_bound_76)
open scoped BigOperators Classical

private theorem case2a60w_h1_ok :
    (List.range 44).all (fun j =>
      if 4 ≤ j then
        decide (case2aRegCost60 90 j 1 + 30000000000 * 7 * (j - 4) ≤
          30000000000 * 1 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h2_ok :
    (List.range 44).all (fun j =>
      if 8 ≤ j then
        decide (case2aRegCost60 90 j 2 + 30000000000 * 7 * (j - 8) ≤
          30000000000 * 2 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h3_ok :
    (List.range 44).all (fun j =>
      if 12 ≤ j then
        decide (case2aRegCost60 90 j 3 + 30000000000 * 7 * (j - 12) ≤
          30000000000 * 3 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h4_ok :
    (List.range 44).all (fun j =>
      if 16 ≤ j then
        decide (case2aRegCost60 90 j 4 + 30000000000 * 7 * (j - 16) ≤
          30000000000 * 4 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h5_ok :
    (List.range 44).all (fun j =>
      if 20 ≤ j then
        decide (case2aRegCost60 90 j 5 + 30000000000 * 7 * (j - 20) ≤
          30000000000 * 5 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h6_ok :
    (List.range 44).all (fun j =>
      if 24 ≤ j then
        decide (case2aRegCost60 90 j 6 + 30000000000 * 7 * (j - 24) ≤
          30000000000 * 6 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h7_ok :
    (List.range 44).all (fun j =>
      if 28 ≤ j then
        decide (case2aRegCost60 90 j 7 + 30000000000 * 7 * (j - 28) ≤
          30000000000 * 7 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_h8_ok :
    (List.range 44).all (fun j =>
      if 32 ≤ j then
        decide (case2aRegCost60 90 j 8 + 30000000000 * 7 * (j - 32) ≤
          30000000000 * 8 + 2350000000000 * j)
      else true) = true := by
  decide +kernel

private theorem case2a60w_and_lead_bound_chk :
    ∀ h, 1 ≤ h → h ≤ 8 → ∀ j, 4 * h ≤ j → j ≤ 43 → ∀ b, h ≤ b → b ≤ 90 →
      case2aRegCost60 90 j h + 30000000000 * ((b - h) + 7 * (j - 4 * h)) ≤
        30000000000 * b + 2350000000000 * j := by
  intro h hh1 hh8 j hjlo hjhi b hblo hbhi
  have h1 : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := List.all_eq_true.mp case2a60w_h1_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h2_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h3_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h4_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h5_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h6_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h7_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega
  · have := List.all_eq_true.mp case2a60w_h8_ok j (List.mem_range.mpr (by omega))
    simp only [hjlo, ↓reduceIte, decide_eq_true_eq] at this; omega

private theorem anchor66_total_bound60w :
    30000000000 * 90 + 2350000000000 * 43 ≤ 104000000000000 := by
  decide


/-! ### Section 1: `GeoJets5` Clearing Denominators & Additive Degree/Index Lemmas -/

private def idxDeg5 (g : GeoJets5) : ℕ :=
  g.weightedTotalDegree (fun i : Fin 5 => i.val)

private theorem idxDeg5_toGenericField5 (f : Row 5) :
    idxDeg5 (toGenericField5 f) = indexDegree f := by
  unfold idxDeg5 MvPolynomial.weightedTotalDegree indexDegree
  rw [support_toGenericField5]
  refine Finset.sup_congr rfl fun m _ => ?_
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul, Nat.mul_comm]

private theorem degreeOf4_toGenericField5 (f : Row 5) :
    (toGenericField5 f).degreeOf 4 = f.degreeOf 4 := by
  simp only [MvPolynomial.degreeOf_eq_sup, support_toGenericField5]

private theorem idxDeg5_mul_eq {g₁ g₂ : GeoJets5} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) :
    idxDeg5 (g₁ * g₂) = idxDeg5 g₁ + idxDeg5 g₂ :=
  MvPolynomial.weightedTotalDegree_mul (fun i : Fin 5 => i.val) g₁ g₂ h1 h2

private theorem totalDegree_mul_eq_gen5 {g₁ g₂ : GeoJets5} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) :
    (g₁ * g₂).totalDegree = g₁.totalDegree + g₂.totalDegree := by
  rw [← MvPolynomial.weightedTotalDegree_one g₁, ← MvPolynomial.weightedTotalDegree_one g₂,
    ← MvPolynomial.weightedTotalDegree_one (g₁ * g₂)]
  exact MvPolynomial.weightedTotalDegree_mul (1 : Fin 5 → ℕ) g₁ g₂ h1 h2

private theorem clearDenom_gen5ToRow5 {g : GeoJets5} (hg : Irreducible g) :
    ∃ (f : Row 5) (c : Polynomial Geom), c ≠ 0 ∧
      toGenericField5 f = MvPolynomial.C (polyToGeneric c) * g ∧
      Irreducible (toGenericField5 f) ∧
      f.totalDegree = g.totalDegree ∧ indexDegree f = idxDeg5 g ∧ f.degreeOf 4 = g.degreeOf 4 := by
  classical
  let denM (m : Fin 5 →₀ ℕ) : Polynomial Geom :=
    (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))).2.1
  have hden0 (m : Fin 5 →₀ ℕ) : denM m ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp
      (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))).2.2
  let c : Polynomial Geom := ∏ m ∈ g.support, denM m
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden0 m
  have hnum (m : Fin 5 →₀ ℕ) : ∃ a : Polynomial Geom, polyToGeneric a = polyToGeneric c * g.coeff m := by
    by_cases hm : m ∈ g.support
    · let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))
      have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m))
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem denM hm
      refine ⟨q * pr.1, ?_⟩
      dsimp only [c]; rw [map_mul, hq, map_mul, mul_comm (polyToGeneric (denM m)), mul_assoc]
      have hsp : polyToGeneric (denM m) * g.coeff m = polyToGeneric pr.1 := by
        rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
      rw [hsp]
    · refine ⟨0, ?_⟩; rw [map_zero, MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  choose a ha using hnum
  let f : Row 5 := ∑ m ∈ g.support, MvPolynomial.monomial m (a m)
  have hf_eq : toGenericField5 f = MvPolynomial.C (polyToGeneric c) * g := by
    apply MvPolynomial.ext; intro m
    simp only [toGenericField5, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, f, MvPolynomial.coeff_sum]
    rw [map_sum]
    by_cases hm : m ∈ g.support
    · rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]; exact ha m
      · intro u _ hum; rw [MvPolynomial.coeff_monomial, ite_eq_right hum, map_zero]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero (fun u hu => by
            rw [MvPolynomial.coeff_monomial, ite_eq_right (by rintro rfl; exact hm hu), map_zero]),
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  have hc_ne : polyToGeneric c ≠ 0 := fun h => hc0 (polyToGeneric_injective (h.trans (map_zero _).symm))
  have hCu : IsUnit (MvPolynomial.C (polyToGeneric c) : GeoJets5) := (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
  have hf_irr : Irreducible (toGenericField5 f) := by
    have hass : Associated g (toGenericField5 f) := ⟨hCu.unit, by rw [hf_eq, mul_comm]; rfl⟩
    exact hass.irreducible hg
  have hsupp_eq : (toGenericField5 f).support = g.support := by
    ext m; simp only [MvPolynomial.mem_support_iff, hf_eq, MvPolynomial.coeff_C_mul, mul_ne_zero_iff, and_iff_right_iff_imp]
    intro _; exact hc_ne
  refine ⟨f, c, hc0, hf_eq, hf_irr, ?_, ?_, ?_⟩
  · rw [← totalDegree_toGenericField5, MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp_eq]
  · rw [← idxDeg5_toGenericField5]; unfold idxDeg5 MvPolynomial.weightedTotalDegree; rw [hsupp_eq]
  · rw [← degreeOf4_toGenericField5, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hsupp_eq]

private theorem coeff4_of_deg4_zero (f : Row 5) (h4 : f.degreeOf 4 = 0) :
    ∃ f4 : Row 4, liftRow4To5 f4 = f ∧
      (shape f4).b = f.totalDegree ∧ (shape f4).j = indexDegree f := by
  classical
  let f4 : Row 4 := ∑ m ∈ f.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin 4 => m i.castSucc) (f.coeff m)
  have hlift : liftRow4To5 f4 = f := by
    unfold liftRow4To5 f4
    rw [map_sum]; conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm4 : m 4 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup] at h4
      exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4) hm).trans_eq h4)
    rw [MvPolynomial.rename_monomial]
    apply congrArg (fun u => MvPolynomial.monomial u (f.coeff m))
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)).trans hm4.symm
    · rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Fin.castSucc_injective 4 |>.ne hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
  refine ⟨f4, hlift, ?_, ?_⟩
  · rw [← hlift]; unfold liftRow4To5 shape; dsimp only
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4),
      Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  · rw [← hlift]; unfold liftRow4To5 shape indexDegree; dsimp only
    rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4), Finset.sup_image]
    refine Finset.sup_congr rfl fun u _ => ?_
    dsimp only [Function.comp_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)]; rfl

private theorem atJet_liftRow4To5_eq (f4 : Row 4) (S : Polynomial Geom) :
    atJet (liftRow4To5 f4) S = atJet f4 S := by
  unfold atJet liftRow4To5
  rw [MvPolynomial.eval_rename]
  rfl

private theorem eval_toGen_eq_polyToGeneric_atJet (P : Row 4) (S : Polynomial Geom) :
    MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen P) =
      polyToGeneric (atJet P S) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [toGen, atJet, polyToGeneric]
  | add p q ihp ihq => simp only [atJet, map_add, ihp, ihq]
  | mul_X p i ih =>
    have h1 : atJet (p * MvPolynomial.X i) S = atJet p S * K1_13.jet S i := by simp [atJet]
    rw [h1, map_mul, map_mul, map_mul, ← ih]; simp [toGen]

private theorem shape_eq_of_associated_toGen {F G : Row 4}
    (hF0 : F ≠ 0) (_hG0 : G ≠ 0) (hass : Associated (toGen F) (toGen G)) :
    shape F = shape G := by
  obtain ⟨u, hu⟩ := hass
  have hu0 : (u : GenJets) ≠ 0 := u.ne_zero
  have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
    have hinv := shape4_mul_eq (k := GenericField) hu0 u⁻¹.ne_zero
    rw [Units.mul_inv] at hinv
    have h1sh : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
      have h1 : (1 : GenJets) = toGen 1 := (map_one toGen).symm
      rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
    rw [h1sh] at hinv
    rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩
    rw [ha] at hinv; dsimp only at hinv
    have hb0 : ub = 0 := by omega
    have hj0 : uj = 0 := by omega
    have ht0 : ut = 0 := by omega
    subst hb0 hj0 ht0; rfl
  have hm := shape4_mul_eq (k := GenericField)
    (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm))) hu0
  rw [hu, shape4_toGen, shape4_toGen, hu_sh] at hm
  rcases h1 : shape F with ⟨fb, fj, ft⟩
  rcases h2 : shape G with ⟨gb, gj, gt⟩
  rw [h1, h2] at hm; dsimp only at hm
  have hbeq : fb = gb := by omega
  have hjeq : fj = gj := by omega
  have hteq : ft = gt := by omega
  subst hbeq hjeq hteq; rfl

private theorem atJet_eq_zero_iff_of_associated_toGen {F G : Row 4}
    (hass : Associated (toGen F) (toGen G)) (S : Polynomial Geom) :
    atJet F S = 0 ↔ atJet G S = 0 := by
  have hev : ∀ P : Row 4, atJet P S = 0 ↔
      MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen P) = 0 := fun P => by
    rw [eval_toGen_eq_polyToGeneric_atJet]
    exact ⟨fun h => by rw [h, map_zero], fun h => polyToGeneric_injective (h.trans (map_zero _).symm)⟩
  rw [hev F, hev G]
  obtain ⟨u, hu⟩ := hass
  constructor
  · intro hF; rw [← hu, map_mul, hF, zero_mul]
  · intro hG
    have h1 : toGen F = toGen G * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, map_mul, hG, zero_mul]

/-! ### Section 2: Factoring any nonzero `Row 4` polynomial into irreducible `Row 4` factors -/

private theorem factor_row4_gen {Q : Row 4} (hQ0 : Q ≠ 0) :
    ∃ fs : List (Row 4),
      (∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b) ∧
      (fs.map fun F => (shape F).b).sum ≤ (shape Q).b ∧
      (fs.map fun F => (shape F).j).sum ≤ (shape Q).j ∧
      ∀ S : Polynomial Geom, atJet Q S = 0 → ∃ F ∈ fs, atJet F S = 0 := by
  classical
  have hQg0 : toGen Q ≠ 0 := fun h => hQ0 (toGen_injective (h.trans (map_zero _).symm))
  let gs : List GenJets := (UniqueFactorizationMonoid.factors (toGen Q)).toList
  have hgs_irr : ∀ g ∈ gs, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hgs_prod : Associated gs.prod (toGen Q) := by
    rw [Multiset.prod_toList]; exact UniqueFactorizationMonoid.factors_prod hQg0
  have hclear (g : GenJets) : ∃ F : Row 4, Irreducible g →
      Irreducible F ∧ Irreducible (toGen F) ∧ Associated (toGen F) g := by
    by_cases hg : Irreducible g
    · obtain ⟨F, u, hF_irr, hu0, hFeq, _, _⟩ := clearDenom_irred_genToRow4 hg
      have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hass : Associated g (toGen F) := ⟨hCu.unit, by rw [hFeq, mul_comm]; rfl⟩
      exact ⟨F, fun _ => ⟨hF_irr, hass.irreducible hg, hass.symm⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose mkF hmkF using hclear
  let fs : List (Row 4) := gs.map mkF
  have hfs_spec : ∀ F ∈ fs, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b := by
    intro F hF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hF
    have hsp := hmkF g (hgs_irr g hg)
    have hb1 : 1 ≤ (shape (mkF g)).b := by
      by_contra h0; push Not at h0
      have htd : (toGen (mkF g)).totalDegree = 0 := by
        change (shape4 (toGen (mkF g))).b = 0; rw [shape4_toGen]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : (toGen (mkF g)).coeff 0 ≠ 0 := fun h => hsp.2.1.ne_zero (by rw [hC, h, map_zero])
      exact hsp.2.1.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    exact ⟨hsp.1, hsp.2.1, hb1⟩
  have hshape_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen 1 := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hprod_shape : ∀ ls : List GenJets, (∀ g ∈ ls, Irreducible g) →
      ls.prod ≠ 0 ∧
      (ls.map fun g => (shape4 g).b).sum = (shape4 ls.prod).b ∧
      (ls.map fun g => (shape4 g).j).sum = (shape4 ls.prod).j := by
    intro ls; induction ls with
    | nil => intro _; simp [hshape_one]
    | cons a tl ih =>
      intro hi
      have ha := hi a List.mem_cons_self
      obtain ⟨ht0, htb, htj⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      rw [List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have hm := shape4_mul_eq (k := GenericField) ha.ne_zero ht0
      exact ⟨mul_ne_zero ha.ne_zero ht0, by omega, by omega⟩
  have hshape_ass : ∀ {a b : GenJets}, a ≠ 0 → b ≠ 0 → Associated a b → shape4 a = shape4 b := by
    intro a b ha hb ⟨u, hu⟩
    have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
      have hinv := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv, hshape_one] at hinv
      rcases hx : shape4 (u : GenJets) with ⟨ub, uj, ut⟩
      rw [hx] at hinv; dsimp only at hinv
      have h1 : ub = 0 := by omega
      have h2 : uj = 0 := by omega
      have h3 : ut = 0 := by omega
      subst h1 h2 h3; rfl
    have hm := shape4_mul_eq (k := GenericField) ha u.ne_zero
    rw [hu, hu_sh] at hm
    rcases h1 : shape4 a with ⟨ab, aj, at_⟩; rcases h2 : shape4 b with ⟨bb, bj, bt⟩
    rw [h1, h2] at hm; dsimp only at hm
    have hb_eq : ab = bb := by omega
    have hj_eq : aj = bj := by omega
    have ht_eq : at_ = bt := by omega
    subst hb_eq hj_eq ht_eq; rfl
  obtain ⟨hgs_ne0, hgs_b, hgs_j⟩ := hprod_shape gs hgs_irr
  have hsh_prod := hshape_ass hgs_ne0 hQg0 hgs_prod
  rw [shape4_toGen] at hsh_prod
  have hfs_b : (fs.map fun F => (shape F).b).sum = (shape Q).b := by
    dsimp only [fs]; rw [List.map_map, ← hsh_prod, ← hgs_b]
    congr 1; refine List.map_congr_left fun g hg => ?_
    have hsp := hmkF g (hgs_irr g hg)
    have heq := hshape_ass hsp.2.1.ne_zero (hgs_irr g hg).ne_zero hsp.2.2
    rw [shape4_toGen] at heq; exact congrArg Shape.b heq
  have hfs_j : (fs.map fun F => (shape F).j).sum = (shape Q).j := by
    dsimp only [fs]; rw [List.map_map, ← hsh_prod, ← hgs_j]
    congr 1; refine List.map_congr_left fun g hg => ?_
    have hsp := hmkF g (hgs_irr g hg)
    have heq := hshape_ass hsp.2.1.ne_zero (hgs_irr g hg).ne_zero hsp.2.2
    rw [shape4_toGen] at heq; exact congrArg Shape.j heq
  refine ⟨fs, hfs_spec, le_of_eq hfs_b, le_of_eq hfs_j, fun S hQS => ?_⟩
  have hevQ : MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen Q) = 0 := by
    rw [eval_toGen_eq_polyToGeneric_atJet, hQS, map_zero]
  obtain ⟨u, hu⟩ := hgs_prod
  have hev_prod : MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) gs.prod = 0 := by
    have h1 : gs.prod = toGen Q * (u⁻¹ : GenJetsˣ) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, map_mul, hevQ, zero_mul]
  rw [map_list_prod] at hev_prod
  have h0mem : (0 : GenericField) ∈ gs.map (MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i))) :=
    List.prod_eq_zero_iff.mp hev_prod
  obtain ⟨g, hg, hg0⟩ := List.mem_map.mp h0mem
  have hsp := hmkF g (hgs_irr g hg)
  obtain ⟨v, hv⟩ := hsp.2.2.symm
  refine ⟨mkF g, List.mem_map_of_mem hg, ?_⟩
  have hevF : MvPolynomial.eval (fun i : Fin 4 => polyToGeneric (K1_13.jet S i)) (toGen (mkF g)) = 0 := by
    rw [← hv, map_mul, hg0, zero_mul]
  rw [eval_toGen_eq_polyToGeneric_atJet] at hevF
  exact polyToGeneric_injective (hevF.trans (map_zero _).symm)

/-! ### Section 3: Main `Anchor66` Theorem (`anchor66_bound_76`) -/

theorem anchor66_bound_76 {w : I → K} {Γ Γ_in : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (hsub : Γ_in ⊆ Γ)
    (B_230 B_PR0 B_8K60 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10538935) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 55)
    (Q_PR41 : Row 4) (hQPR0 : Q_PR41 ≠ 0)
    (hQPRbox : InBox (shape Q_PR41) ExpandedPrimary6970.primaryBox)
    (hQPRord : ∀ γ ∈ Γ, OrderAt Q_PR41 (extend (s γ)) 40)
    (G230_p G230_np : Finset (Row 4))
    (hGp_pw : ∀ G₁ ∈ G230_p, ∀ G₂ ∈ G230_p, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂))
    (hGnp_pw : ∀ G₁ ∈ G230_np, ∀ G₂ ∈ G230_np, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂))
    (hGp_spec : ∀ G ∈ G230_p, Irreducible G ∧ Irreducible (toGen G) ∧ 1 ≤ (shape G).t ∧
      isPers24BShape2b (shape G).b (shape G).j (shape G).t = true)
    (hGnp_spec : ∀ G ∈ G230_np, Irreducible G ∧ Irreducible (toGen G) ∧ 1 ≤ (shape G).t ∧
      isPers24BShape2b (shape G).b (shape G).j (shape G).t = false ∧ IsKeptFactor B_230 (toGen G))
    (hG230_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) →
      (∃ G ∈ G230_p, Associated (toGen F) (toGen G)) ∨ (∃ G ∈ G230_np, Associated (toGen F) (toGen G)))
    (havoid_pers : ∀ F_gen : GenJets, Irreducible F_gen → IsKeptFactor B_8K60 F_gen →
      ∀ γ ∈ Γ_in, genToGeo F_gen ∉ markIdeal (extend (s γ)))
    (havoid_PR : ∀ F_gen : GenJets, Irreducible F_gen → 1 ≤ (shape4 F_gen).t → IsKeptFactor B_PR0 F_gen →
      ∀ γ ∈ Γ_in, genToGeo F_gen ∉ markIdeal (extend (s γ)))
    (havoid_T60 : ∀ ZP : Ideal GeoJets, ZP.IsPrime → ZP.height ≤ 2 → IsGeoKeptSurface B_8K60 ZP →
      ∀ γ ∈ Γ_in, ¬ ZP ≤ markIdeal (extend (s γ))) :
    Γ_in.card ≤ 110000000000000 +
      45000000000 * (∑ G ∈ G230_p, ((shape G).b + 7 * (shape G).j)) +
      180000000000 * (∑ G ∈ G230_np, ((shape G).b + 7 * (shape G).j)) := by
  classical
  -- Step 1: Obtain `P_anc : Row 5` (`B ≤ 90, J ≤ 43, H ≤ 8`) vanishing on all `γ ∈ Γ`.
  obtain ⟨P_anc, hP0, hPb88, hPj41, hPh8, _, hPon⟩ := anchor66_exists_xdeg hm
  have hPg0 : toGenericField5 P_anc ≠ 0 := fun h => hP0 (toGenericField5_injective (h.trans (map_zero _).symm))
  -- Step 2: Factor `toGenericField5 P_anc` in UFD `GeoJets5` and clear denominators to `fs5 : List (Row 5)`.
  let gs5 : List GeoJets5 := (UniqueFactorizationMonoid.factors (toGenericField5 P_anc)).toList
  have hgs5_irr : ∀ g ∈ gs5, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hgs5_prod : Associated gs5.prod (toGenericField5 P_anc) := by
    rw [Multiset.prod_toList]; exact UniqueFactorizationMonoid.factors_prod hPg0
  have hmk5 (g : GeoJets5) : ∃ f : Row 5, Irreducible g →
      Irreducible (toGenericField5 f) ∧ Associated (toGenericField5 f) g ∧
      f.totalDegree = g.totalDegree ∧ indexDegree f = idxDeg5 g ∧ f.degreeOf 4 = g.degreeOf 4 := by
    by_cases hg : Irreducible g
    · obtain ⟨f, c, hc0, hfeq, hfirr, hfb, hfj, hfh⟩ := clearDenom_gen5ToRow5 hg
      have hc_ne : polyToGeneric c ≠ 0 := fun h => hc0 (polyToGeneric_injective (h.trans (map_zero _).symm))
      have hu : IsUnit (MvPolynomial.C (polyToGeneric c) : GeoJets5) := (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
      have hass : Associated g (toGenericField5 f) := ⟨hu.unit, by rw [hfeq, mul_comm]; rfl⟩
      exact ⟨f, fun _ => ⟨hfirr, hass.symm, hfb, hfj, hfh⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose mk5 hmk5_spec using hmk5
  let fs5 : List (Row 5) := gs5.map mk5
  -- Degree/index sums over `fs5`!
  have hdeg_one5 : (1 : GeoJets5).totalDegree = 0 ∧ idxDeg5 1 = 0 ∧ (1 : GeoJets5).degreeOf 4 = 0 := by
    refine ⟨MvPolynomial.totalDegree_one, ?_, MvPolynomial.degreeOf_one (4 : Fin 5)⟩
    have h1 : (1 : GeoJets5) = toGenericField5 1 := (map_one _).symm
    rw [h1, idxDeg5_toGenericField5]; simp [indexDegree]
  have hdeg_ass5 : ∀ {a b : GeoJets5}, a ≠ 0 → b ≠ 0 → Associated a b →
      a.totalDegree = b.totalDegree ∧ idxDeg5 a = idxDeg5 b ∧ a.degreeOf 4 = b.degreeOf 4 := by
    intro a b ha hb ⟨u, hu⟩
    have hu_deg : (u : GeoJets5).totalDegree = 0 ∧ idxDeg5 (u : GeoJets5) = 0 ∧ (u : GeoJets5).degreeOf 4 = 0 := by
      have h1 := totalDegree_mul_eq_gen5 u.ne_zero u⁻¹.ne_zero
      have h2 := idxDeg5_mul_eq u.ne_zero u⁻¹.ne_zero
      have h3 := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) u.ne_zero u⁻¹.ne_zero
      rw [Units.mul_inv] at h1 h2 h3
      rw [hdeg_one5.1] at h1; rw [hdeg_one5.2.1] at h2; rw [hdeg_one5.2.2] at h3
      exact ⟨by omega, by omega, by omega⟩
    have h1 := totalDegree_mul_eq_gen5 ha u.ne_zero
    have h2 := idxDeg5_mul_eq ha u.ne_zero
    have h3 := MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) ha u.ne_zero
    rw [hu, hu_deg.1] at h1; rw [hu, hu_deg.2.1] at h2; rw [hu, hu_deg.2.2] at h3
    exact ⟨by omega, by omega, by omega⟩
  have hprod_sum5 : ∀ ls : List GeoJets5, (∀ g ∈ ls, Irreducible g) →
      ls.prod ≠ 0 ∧
      (ls.map fun g => g.totalDegree).sum = ls.prod.totalDegree ∧
      (ls.map fun g => idxDeg5 g).sum = idxDeg5 ls.prod ∧
      (ls.map fun g => g.degreeOf 4).sum = ls.prod.degreeOf 4 := by
    intro ls; induction ls with
    | nil => intro _; simp [hdeg_one5]
    | cons a tl ih =>
      intro hi
      have ha := hi a List.mem_cons_self
      obtain ⟨ht0, htb, htj, hth⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
      rw [List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        totalDegree_mul_eq_gen5 ha.ne_zero ht0, idxDeg5_mul_eq ha.ne_zero ht0,
        MvPolynomial.degreeOf_mul_eq (n := (4 : Fin 5)) ha.ne_zero ht0]
      exact ⟨mul_ne_zero ha.ne_zero ht0, by omega, by omega, by omega⟩
  obtain ⟨hgs5_ne0, hgs5_b, hgs5_j, hgs5_h⟩ := hprod_sum5 gs5 hgs5_irr
  have hsh5_eq := hdeg_ass5 hgs5_ne0 hPg0 hgs5_prod
  rw [totalDegree_toGenericField5, idxDeg5_toGenericField5, degreeOf4_toGenericField5] at hsh5_eq
  have hfs5_sum_b : (fs5.map fun f => f.totalDegree).sum ≤ 90 := by
    dsimp only [fs5]; rw [List.map_map]
    have heq : (gs5.map ((fun f : Row 5 => f.totalDegree) ∘ mk5)) = gs5.map (fun g => g.totalDegree) :=
      List.map_congr_left fun g hg => (hmk5_spec g (hgs5_irr g hg)).2.2.1
    rw [heq, hgs5_b, hsh5_eq.1]; exact hPb88
  have hfs5_sum_j : (fs5.map fun f => indexDegree f).sum ≤ 43 := by
    dsimp only [fs5]; rw [List.map_map]
    have heq : (gs5.map ((fun f : Row 5 => indexDegree f) ∘ mk5)) = gs5.map idxDeg5 :=
      List.map_congr_left fun g hg => (hmk5_spec g (hgs5_irr g hg)).2.2.2.1
    rw [heq, hgs5_j, hsh5_eq.2.1]; exact hPj41
  have hfs5_sum_h : (fs5.map fun f => f.degreeOf 4).sum ≤ 8 := by
    dsimp only [fs5]; rw [List.map_map]
    have heq : (gs5.map ((fun f : Row 5 => f.degreeOf 4) ∘ mk5)) = gs5.map (fun g => g.degreeOf 4) :=
      List.map_congr_left fun g hg => (hmk5_spec g (hgs5_irr g hg)).2.2.2.2
    rw [heq, hgs5_h, hsh5_eq.2.2]; exact hPh8
  have hfs5_irr : ∀ f ∈ fs5, Irreducible (toGenericField5 f) := by
    intro f hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf; exact (hmk5_spec g (hgs5_irr g hg)).1
  have hfs5_cov : ∀ γ ∈ Γ_in, ∃ f ∈ fs5, atJet f (extend (s γ)) = 0 := by
    intro γ hγ
    have hP0_γ : evalGeneric5 (extend (s γ)) (toGenericField5 P_anc) = 0 :=
      (atJet_eq_zero_iff_evalGeneric5 P_anc (extend (s γ))).mp (hPon γ (hsub hγ))
    obtain ⟨u, hu⟩ := hgs5_prod
    have hprod0 : evalGeneric5 (extend (s γ)) gs5.prod = 0 := by
      have h1 : gs5.prod = toGenericField5 P_anc * (u⁻¹ : GeoJets5ˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1, map_mul, hP0_γ, zero_mul]
    rw [map_list_prod] at hprod0
    have h0mem : (0 : GenericField) ∈ gs5.map (evalGeneric5 (extend (s γ))) :=
      List.prod_eq_zero_iff.mp hprod0
    obtain ⟨g, hg, hg0⟩ := List.mem_map.mp h0mem
    refine ⟨mk5 g, List.mem_map_of_mem hg, (atJet_eq_zero_iff_evalGeneric5 _ _).mpr ?_⟩
    obtain ⟨v, hv⟩ := (hmk5_spec g (hgs5_irr g hg)).2.1.symm
    rw [← hv, map_mul, hg0, zero_mul]
  -- Step 3: For every `f ∈ fs5`, build its associated `Row 4` factor list (`leadRow4 f` if `h ≥ 1`, else `f4`)!
  have hrow4_of_f (f : Row 5) : ∃ r4 : List (Row 4),
      f ∈ fs5 →
        (∀ F ∈ r4, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b) ∧
        (r4.map fun F => (shape F).b).sum ≤ f.totalDegree - f.degreeOf 4 ∧
        (r4.map fun F => (shape F).j).sum ≤ indexDegree f - 4 * f.degreeOf 4 ∧
        ((f.degreeOf 4 = 0 → ∀ γ ∈ Γ_in, atJet f (extend (s γ)) = 0 → ∃ F ∈ r4, atJet F (extend (s γ)) = 0) ∧
         (1 ≤ f.degreeOf 4 → ∀ γ ∈ Γ_in, atJet (leadRow4 f) (extend (s γ)) = 0 → ∃ F ∈ r4, atJet F (extend (s γ)) = 0)) := by
    by_cases hf : f ∈ fs5
    · have hf0 : f ≠ 0 := fun h0 => (hfs5_irr f hf).ne_zero (by rw [h0, map_zero])
      by_cases hh0 : f.degreeOf 4 = 0
      · obtain ⟨f4, hlift, hb4, hj4⟩ := coeff4_of_deg4_zero f hh0
        have hf40 : f4 ≠ 0 := fun h0 => hf0 (by rw [← hlift, h0]; exact map_zero _)
        obtain ⟨r4, hr4_spec, hr4_b, hr4_j, hr4_cov⟩ := factor_row4_gen hf40
        refine ⟨r4, fun _ => ⟨hr4_spec, ?_, ?_, ?_, fun hh1 => by omega⟩⟩
        · rw [hh0, Nat.sub_zero, ← hb4]; exact hr4_b
        · rw [hh0, Nat.mul_zero, Nat.sub_zero, ← hj4]; exact hr4_j
        · intro _ γ _ hfat
          rw [← hlift, atJet_liftRow4To5_eq] at hfat
          exact hr4_cov (extend (s γ)) hfat
      · have hL0 : leadRow4 f ≠ 0 := leadRow4_ne_zero hf0
        have hLb := leadRow4_bounds f
        obtain ⟨r4, hr4_spec, hr4_b, hr4_j, hr4_cov⟩ := factor_row4_gen hL0
        refine ⟨r4, fun _ => ⟨hr4_spec, hr4_b.trans hLb.1, hr4_j.trans hLb.2, fun h0 => (hh0 h0).elim,
          fun _ γ _ hLat => hr4_cov (extend (s γ)) hLat⟩⟩
    · exact ⟨[], fun h => (hf h).elim⟩
  choose r4Of hr4Of_spec using hrow4_of_f
  let Row4Facs : List (Row 4) := (fs5.map r4Of).flatten
  have hRow4_spec : ∀ F ∈ Row4Facs, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b ∧
      (shape F).b ≤ 90 ∧ (shape F).j ≤ 43 := by
    intro F hF
    obtain ⟨ls, hls, hFls⟩ := List.mem_flatten.mp hF
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hls
    have hsp := hr4Of_spec f hf
    have hF1 := hsp.1 F hFls
    have hFb_le : (shape F).b ≤ (r4Of f |>.map fun x => (shape x).b).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hFls)
    have hFj_le : (shape F).j ≤ (r4Of f |>.map fun x => (shape x).j).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hFls)
    have hfb_le : f.totalDegree ≤ 90 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_b
    have hfj_le : indexDegree f ≤ 43 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_j
    exact ⟨hF1.1, hF1.2.1, hF1.2.2, (hFb_le.trans hsp.2.1).trans (by omega), (hFj_le.trans hsp.2.2.1).trans (by omega)⟩
  -- Step 4: Partition `Row4Facs` into `NonG`, `InG_p`, `InG_np` and collect `Used_p ⊆ G230_p`, `Used_np ⊆ G230_np`!
  let w17 (F : Row 4) : ℕ := (shape F).b + 7 * (shape F).j
  let NonG : List (Row 4) := Row4Facs.filter fun F => decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F))
  let InG_p : List (Row 4) := Row4Facs.filter fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let InG_np : List (Row 4) := Row4Facs.filter fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
  have hpart_w17 : (NonG.map w17).sum + (InG_p.map w17).sum + (InG_np.map w17).sum = (Row4Facs.map w17).sum := by
    have haux : ∀ ls : List (Row 4),
        ((ls.filter fun F => decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F))).map w17).sum +
        ((ls.filter fun F => decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
            isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)).map w17).sum +
        ((ls.filter fun F => decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
            isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)).map w17).sum =
        (ls.map w17).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons F tl ih =>
        by_cases h1 : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)
        · have hc1 : decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)) = true := decide_eq_true h1
          have hc2 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) = false :=
            decide_eq_false (by intro hc; rcases h1 with h | h; omega; exact h hc.2.1)
          have hc3 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = false) = false :=
            decide_eq_false (by intro hc; rcases h1 with h | h; omega; exact h hc.2.1)
          simp only [List.filter_cons, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true,
            List.map_cons, List.sum_cons]
          omega
        · push Not at h1
          have hc1 : decide ((shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)) = false :=
            decide_eq_false (by intro h; rcases h with h | h; exact h1.1 h; exact h h1.2)
          cases hp : isPers24BShape2b (shape F).b (shape F).j (shape F).t
          · have hc2 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) = false :=
              decide_eq_false (by simp [hp])
            have hc3 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = false) = true :=
              decide_eq_true ⟨by omega, h1.2, hp⟩
            simp only [List.filter_cons, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons]
            omega
          · have hc2 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = true) = true :=
              decide_eq_true ⟨by omega, h1.2, hp⟩
            have hc3 : decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧
                isPers24BShape2b (shape F).b (shape F).j (shape F).t = false) = false :=
              decide_eq_false (by simp [hp])
            simp only [List.filter_cons, hc1, hc2, hc3, ↓reduceIte, Bool.false_eq_true,
              List.map_cons, List.sum_cons]
            omega
    exact haux Row4Facs
  let Used_p : Finset (Row 4) := G230_p.filter fun G => ∃ F ∈ InG_p, Associated (toGen F) (toGen G)
  let Used_np : Finset (Row 4) := G230_np.filter fun G => ∃ F ∈ InG_np, Associated (toGen F) (toGen G)
  -- Injection `Used_p → InG_p.toFinset` preserving `w17`!
  have hUsed_p_le : (∑ G ∈ Used_p, w17 G) ≤ (InG_p.map w17).sum := by
    have hex : ∀ G ∈ Used_p, ∃ F ∈ InG_p.toFinset, Associated (toGen F) (toGen G) ∧ w17 F = w17 G := fun G hG => by
      obtain ⟨F, hF, hass⟩ := (Finset.mem_filter.mp hG).2
      have hFsp := hRow4_spec F (List.mem_of_mem_filter hF)
      have hGsp := hGp_spec G (Finset.mem_filter.mp hG).1
      have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero hGsp.1.ne_zero hass
      exact ⟨F, List.mem_toFinset.mpr hF, hass, by unfold w17; rw [hsh]⟩
    let φ : Row 4 → Row 4 := fun G => if h : G ∈ Used_p then Classical.choose (hex G h) else G
    have hφ_mem : ∀ G ∈ Used_p, φ G ∈ InG_p.toFinset := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).1
    have hφ_w : ∀ G ∈ Used_p, w17 (φ G) = w17 G := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).2.2
    have hφ_inj : Set.InjOn φ Used_p := fun G₁ h1 G₂ h2 heq => by
      have h1' : G₁ ∈ Used_p := Finset.mem_coe.mp h1
      have h2' : G₂ ∈ Used_p := Finset.mem_coe.mp h2
      by_contra hne
      have ha1 : Associated (toGen (φ G₁)) (toGen G₁) := by
        dsimp only [φ]; rw [dite_eq_left h1']; exact (Classical.choose_spec (hex G₁ h1')).2.1
      have ha2 : Associated (toGen (φ G₂)) (toGen G₂) := by
        dsimp only [φ]; rw [dite_eq_left h2']; exact (Classical.choose_spec (hex G₂ h2')).2.1
      rw [heq] at ha1
      exact hGp_pw G₁ (Finset.mem_filter.mp h1').1 G₂ (Finset.mem_filter.mp h2').1 hne (ha1.symm.trans ha2)
    have hsum_img : ∑ G ∈ Used_p, w17 G = ∑ F ∈ Used_p.image φ, w17 F := by
      rw [Finset.sum_image hφ_inj]; exact Finset.sum_congr rfl fun G hG => (hφ_w G hG).symm
    have hsub_img : Used_p.image φ ⊆ InG_p.toFinset := fun F hF => by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF; exact hφ_mem G hG
    have htoFin_le : ∀ ls : List (Row 4), (∑ F ∈ ls.toFinset, w17 F) ≤ (ls.map w17).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    exact hsum_img.le.trans ((Finset.sum_le_sum_of_subset hsub_img).trans (htoFin_le InG_p))
  have hUsed_np_le : (∑ G ∈ Used_np, w17 G) ≤ (InG_np.map w17).sum := by
    have hex : ∀ G ∈ Used_np, ∃ F ∈ InG_np.toFinset, Associated (toGen F) (toGen G) ∧ w17 F = w17 G := fun G hG => by
      obtain ⟨F, hF, hass⟩ := (Finset.mem_filter.mp hG).2
      have hFsp := hRow4_spec F (List.mem_of_mem_filter hF)
      have hGsp := hGnp_spec G (Finset.mem_filter.mp hG).1
      have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero hGsp.1.ne_zero hass
      exact ⟨F, List.mem_toFinset.mpr hF, hass, by unfold w17; rw [hsh]⟩
    let φ : Row 4 → Row 4 := fun G => if h : G ∈ Used_np then Classical.choose (hex G h) else G
    have hφ_mem : ∀ G ∈ Used_np, φ G ∈ InG_np.toFinset := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).1
    have hφ_w : ∀ G ∈ Used_np, w17 (φ G) = w17 G := fun G hG => by
      dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).2.2
    have hφ_inj : Set.InjOn φ Used_np := fun G₁ h1 G₂ h2 heq => by
      have h1' : G₁ ∈ Used_np := Finset.mem_coe.mp h1
      have h2' : G₂ ∈ Used_np := Finset.mem_coe.mp h2
      by_contra hne
      have ha1 : Associated (toGen (φ G₁)) (toGen G₁) := by
        dsimp only [φ]; rw [dite_eq_left h1']; exact (Classical.choose_spec (hex G₁ h1')).2.1
      have ha2 : Associated (toGen (φ G₂)) (toGen G₂) := by
        dsimp only [φ]; rw [dite_eq_left h2']; exact (Classical.choose_spec (hex G₂ h2')).2.1
      rw [heq] at ha1
      exact hGnp_pw G₁ (Finset.mem_filter.mp h1').1 G₂ (Finset.mem_filter.mp h2').1 hne (ha1.symm.trans ha2)
    have hsum_img : ∑ G ∈ Used_np, w17 G = ∑ F ∈ Used_np.image φ, w17 F := by
      rw [Finset.sum_image hφ_inj]; exact Finset.sum_congr rfl fun G hG => (hφ_w G hG).symm
    have hsub_img : Used_np.image φ ⊆ InG_np.toFinset := fun F hF => by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF; exact hφ_mem G hG
    have htoFin_le : ∀ ls : List (Row 4), (∑ F ∈ ls.toFinset, w17 F) ≤ (ls.map w17).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    exact hsum_img.le.trans ((Finset.sum_le_sum_of_subset hsub_img).trans (htoFin_le InG_np))
  -- Step 5: Define the 4 covering mark sets for `Γ_in`!
  let Γ_reg5 (f : Row 5) : Finset K :=
    if 1 ≤ f.degreeOf 4 then Γ_in.filter fun γ => atJet f (extend (s γ)) = 0 ∧ atJet (leadRow4 f) (extend (s γ)) ≠ 0
    else ∅
  let Γ_on (F : Row 4) : Finset K := Γ_in.filter fun γ => atJet F (extend (s γ)) = 0
  have hcov_in : Γ_in ⊆ fs5.toFinset.biUnion Γ_reg5 ∪ NonG.toFinset.biUnion Γ_on ∪
      Used_p.biUnion Γ_on ∪ Used_np.biUnion Γ_on := by
    intro γ hγ
    obtain ⟨f, hf, hfat⟩ := hfs5_cov γ hγ
    by_cases hh0 : f.degreeOf 4 = 0
    · obtain ⟨F, hFr4, hFat⟩ := (hr4Of_spec f hf).2.2.2.1 hh0 γ hγ hfat
      have hFrow4 : F ∈ Row4Facs := List.mem_flatten.mpr ⟨r4Of f, List.mem_map_of_mem hf, hFr4⟩
      by_cases hng : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hFrow4, decide_eq_true hng⟩),
            Finset.mem_filter.mpr ⟨hγ, hFat⟩⟩)))
      · push Not at hng
        have hFsp := hRow4_spec F hFrow4
        rcases hG230_cov F hFsp.1 hFsp.2.1 (by omega) hng.2 with ⟨G, hGp, hass⟩ | ⟨G, hGnp, hass⟩
        · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGp_spec G hGp).1.ne_zero hass
          have hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            rw [hsh]; exact (hGp_spec G hGp).2.2.2
          have hFin : F ∈ InG_p := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hpers⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGp, F, hFin, hass⟩,
              Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩))
        · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGnp_spec G hGnp).1.ne_zero hass
          have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
            rw [hsh]; exact (hGnp_spec G hGnp).2.2.2.1
          have hFin : F ∈ InG_np := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hnp⟩⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGnp, F, hFin, hass⟩,
              Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩)
    · have hh1 : 1 ≤ f.degreeOf 4 := by omega
      by_cases hlead0 : atJet (leadRow4 f) (extend (s γ)) = 0
      · obtain ⟨F, hFr4, hFat⟩ := (hr4Of_spec f hf).2.2.2.2 hh1 γ hγ hlead0
        have hFrow4 : F ∈ Row4Facs := List.mem_flatten.mpr ⟨r4Of f, List.mem_map_of_mem hf, hFr4⟩
        by_cases hng : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hFrow4, decide_eq_true hng⟩),
              Finset.mem_filter.mpr ⟨hγ, hFat⟩⟩)))
        · push Not at hng
          have hFsp := hRow4_spec F hFrow4
          rcases hG230_cov F hFsp.1 hFsp.2.1 (by omega) hng.2 with ⟨G, hGp, hass⟩ | ⟨G, hGnp, hass⟩
          · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGp_spec G hGp).1.ne_zero hass
            have hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
              rw [hsh]; exact (hGp_spec G hGp).2.2.2
            have hFin : F ∈ InG_p := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hpers⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGp, F, hFin, hass⟩,
                Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩))
          · have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero (hGnp_spec G hGnp).1.ne_zero hass
            have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
              rw [hsh]; exact (hGnp_spec G hGnp).2.2.2.1
            have hFin : F ∈ InG_np := List.mem_filter.mpr ⟨hFrow4, decide_eq_true ⟨by omega, hng.2, hnp⟩⟩
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGnp, F, hFin, hass⟩,
                Finset.mem_filter.mpr ⟨hγ, (atJet_eq_zero_iff_of_associated_toGen hass _).mp hFat⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
            by dsimp only [Γ_reg5]; rw [ite_eq_left hh1]; exact Finset.mem_filter.mpr ⟨hγ, hfat, hlead0⟩⟩)))
  -- Step 6: Per-factor bounds!
  have h4h_of_f : ∀ f ∈ fs5, 4 * f.degreeOf 4 ≤ indexDegree f := fun f hf => by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr
      (fun h0 => (hfs5_irr f hf).ne_zero (by rw [h0, map_zero]))
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup f.support hne (fun u : Fin 5 →₀ ℕ => u 4)
    rw [← MvPolynomial.degreeOf_eq_sup] at hmeq
    have hle := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u.sum fun i c => i.val * c) hm
    rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_five] at hle
    have h0v : (0 : Fin 5).val = 0 := rfl
    have h1v : (1 : Fin 5).val = 1 := rfl
    have h2v : (2 : Fin 5).val = 2 := rfl
    have h3v : (3 : Fin 5).val = 3 := rfl
    have h4v : (4 : Fin 5).val = 4 := rfl
    rw [h0v, h1v, h2v, h3v, h4v] at hle
    change 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 ≤ indexDegree f at hle
    omega
  -- 6a: `Γ_reg5 f` via `case2a_factor_bound_77`!
  have hreg5_bound : ∀ f ∈ fs5, (Γ_reg5 f).card ≤
      if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0 := by
    intro f hf
    dsimp only [Γ_reg5]
    split_ifs with hh1
    · have hf_sub : (Γ_in.filter fun γ => atJet f (extend (s γ)) = 0 ∧ atJet (leadRow4 f) (extend (s γ)) ≠ 0) ⊆ Γ_in :=
        Finset.filter_subset _ _
      have hfb : f.totalDegree ≤ 90 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_b
      have hfj : indexDegree f ≤ 43 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_j
      have hfh : f.degreeOf 4 ≤ 8 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_h
      let B_sub : Bank4Data (Γ_in.filter fun γ => atJet f (extend (s γ)) = 0 ∧ atJet (leadRow4 f) (extend (s γ)) ≠ 0) s :=
        { box := B_8K60.box, box_ch := B_8K60.box_ch, cols := B_8K60.cols, maxOrder := B_8K60.maxOrder,
          symCount := B_8K60.symCount, layerNeed := B_8K60.layerNeed, shift := B_8K60.shift,
          hshift_lt := B_8K60.hshift_lt, d := B_8K60.d, U := B_8K60.U, hcols_box := B_8K60.hcols_box,
          hsum := B_8K60.hsum, hd_le := B_8K60.hd_le, hfin := B_8K60.hfin,
          hsupp := B_8K60.hsupp,
          hclear := fun r hr P hPU hP0 => by
            obtain ⟨Q, hQ0, hQs, hQc, hQo⟩ := B_8K60.hclear r hr P hPU hP0
            exact ⟨Q, hQ0, hQs, hQc, fun γ hγ => hQo γ (hsub (hf_sub hγ))⟩ }
      exact case2a_factor_bound_77 (hm.mono (hf_sub.trans hsub)) B_sub h60_box h60_sh
        Q_PR41 hQPR0 hQPRbox (fun γ hγ => hQPRord γ (hsub (hf_sub hγ)))
        f (hfs5_irr f hf) hh1 (by omega) hfb le_rfl (h4h_of_f f hf)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2.1)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2.2)
        (fun F_gen hFg hk γ hγ => havoid_pers F_gen hFg hk γ (hf_sub hγ))
        (fun ZP hZp hZht hgeo γ hγ => havoid_T60 ZP hZp hZht hgeo γ (hf_sub hγ))
    · simp
  -- 6b: `NonG` factors (`≤ 32 B * w17 F`)!
  have hNonG_bound : ∀ F ∈ NonG, (Γ_on F).card ≤ 45000000000 * w17 F := by
    intro F hF
    have hFrow := List.mem_of_mem_filter hF
    have hFsp := hRow4_spec F hFrow
    have hFcond : (shape F).t = 0 ∨ ¬ IsKeptFactor B_230 (toGen F) := of_decide_eq_true (List.mem_filter.mp hF).2
    have hΓF_sub : Γ_on F ⊆ Γ := (Finset.filter_subset _ _).trans hsub
    have hΓF_on : ∀ γ ∈ Γ_on F, atJet F (extend (s γ)) = 0 := fun γ hγ => (Finset.mem_filter.mp hγ).2
    by_cases ht0 : (shape F).t = 0
    · by_cases hd2 : F.degreeOf 2 = 0
      · have h30 := row2_factor_bound_30 hm hΓF_sub hFsp.1 hFsp.2.1 ht0 hd2 hFsp.2.2.2.1 hFsp.2.2.2.2 hΓF_on
        exact h30.trans (Nat.mul_le_mul_right _ (by decide))
      · have hj2 : 2 ≤ (shape F).j := by
          have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hFsp.1.ne_zero
          obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
          rw [← MvPolynomial.degreeOf_eq_sup] at hmeq
          have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun i c => i.val * c) hm
          rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
          have h0v : (0 : Fin 4).val = 0 := rfl
          have h1v : (1 : Fin 4).val = 1 := rfl
          have h2v : (2 : Fin 4).val = 2 := rfl
          have h3v : (3 : Fin 4).val = 3 := rfl
          rw [h0v, h1v, h2v, h3v] at hle
          change 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 ≤ (shape F).j at hle; omega
        have hrun : ∀ j1 : ℕ, (shape F).j ≤ j1 → j1 ≤ 43 → 2 ≤ j1 →
            (Γ_on F).card ≤ Koala6978.Jet4.Subcase2bAncAuxDefs.row3OneShotCost 90 j1 (10667, 4667, 0) 56 := fun j1 hj1 hj1_41 hj1_2 => by
          obtain ⟨Γ_k, hks, hcard, hcov⟩ := row3_oneshot_bound_77 hm hΓF_sub B_8K60 B_8K60
            (c_out := (10667, 4667, 0)) ⟨by decide, by decide⟩ rfl
            (by rw [h60_box]) (by rw [h60_box]) (by rw [h60_box]) (by rw [h60_box])
            (lZ := 56) (by decide) (by rw [h60_sh]) (by rw [h60_sh])
            hFsp.1 hFsp.2.1 ht0 (by omega) hFsp.2.2.2.1 hj1 (by decide) (by omega) hj1_2 hΓF_on
          have hemp : Γ_k = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
            obtain ⟨W, hWp, hWht, hW60, _, hWle⟩ := hcov γ hγ
            exact havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ (hks hγ)) hWle
          rw [hemp, Finset.sdiff_empty] at hcard; exact hcard
        have h30 : (Γ_on F).card ≤ 30000000000 * w17 F := by
          unfold w17
          by_cases hj5 : (shape F).j ≤ 5
          · exact (hrun 5 hj5 (by decide) (by decide)).trans (row3_anchor66_ok_a.trans (Nat.mul_le_mul_left _ (by omega)))
          · by_cases hj15 : (shape F).j ≤ 15
            · exact (hrun 15 hj15 (by decide) (by decide)).trans (row3_anchor66_ok_b.trans (Nat.mul_le_mul_left _ (by omega)))
            · exact (hrun 43 hFsp.2.2.2.2 (by decide) (by decide)).trans (row3_anchor66_ok_c.trans (Nat.mul_le_mul_left _ (by omega)))
        exact h30.trans (Nat.mul_le_mul_right _ (by decide))
    · have hnot230 : ¬ IsKeptFactor B_230 (toGen F) := hFcond.resolve_left ht0
      exact anchor66_row4_ng_bound_76 hm hΓF_sub B_230 B_8K60 h230_box h230_sh h60_box h60_sh
        hFsp.1 hFsp.2.1 hnot230 (by omega) hFsp.2.2.2.1 hFsp.2.2.2.2 hΓF_on
        (fun γ hγ W hWp hWht hW60 => havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ hγ))
  -- 6c: `Used_p` factors (`≤ 56 B * w17 G`)!
  have hUsed_p_bound : ∀ G ∈ Used_p, (Γ_on G).card ≤ 75000000000 * w17 G := by
    intro G hG
    have hGm := Finset.mem_filter.mp hG
    have hGsp := hGp_spec G hGm.1
    by_cases hne : (Γ_on G).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hne
      have hnotPR : ¬ IsKeptFactor B_PR0 (toGen G) := fun hkPR => by
        have hmem : genToGeo (toGen G) ∈ markIdeal (extend (s γ₀)) := by
          rw [genToGeo_toGen, K1_13_6_1.mem_markIdeal]; exact (Finset.mem_filter.mp hγ₀).2
        exact havoid_PR (toGen G) hGsp.2.1 (by rw [shape4_toGen]; exact hGsp.2.2.1) hkPR γ₀ (Finset.filter_subset _ _ hγ₀) hmem
      exact anchor66_row4_g230_pers_bound_76 hm ((Finset.filter_subset _ _).trans hsub)
        B_PR0 B_8K60 hPR_box hPR_sym hPR_need hPR_sh h60_box h60_sh
        hGsp.1 hGsp.2.1 hGsp.2.2.1 hGsp.2.2.2 hnotPR
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun γ hγ W hWp hWht hW60 => havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ hγ))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- 6d: `Used_np` factors (`≤ 155 B * w17 G`)!
  have hUsed_np_bound : ∀ G ∈ Used_np, (Γ_on G).card ≤ 210000000000 * w17 G := by
    intro G hG
    have hGm := Finset.mem_filter.mp hG
    have hGsp := hGnp_spec G hGm.1
    obtain ⟨F, hFin, hass⟩ := hGm.2
    have hFsp := hRow4_spec F (List.mem_of_mem_filter hFin)
    have hsh := shape_eq_of_associated_toGen hFsp.1.ne_zero hGsp.1.ne_zero hass
    have hGb88 : (shape G).b ≤ 90 := hsh ▸ hFsp.2.2.2.1
    by_cases hne : (Γ_on G).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hne
      have hnotPR : ¬ IsKeptFactor B_PR0 (toGen G) := fun hkPR => by
        have hmem : genToGeo (toGen G) ∈ markIdeal (extend (s γ₀)) := by
          rw [genToGeo_toGen, K1_13_6_1.mem_markIdeal]; exact (Finset.mem_filter.mp hγ₀).2
        exact havoid_PR (toGen G) hGsp.2.1 (by rw [shape4_toGen]; exact hGsp.2.2.1) hkPR γ₀ (Finset.filter_subset _ _ hγ₀) hmem
      exact anchor66_row4_g230_np_bound_76 hm ((Finset.filter_subset _ _).trans hsub)
        B_230 B_PR0 B_8K60 h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh h60_box h60_sh
        hGsp.1 hGsp.2.1 hGsp.2.2.1 hGb88 hGsp.2.2.2.2 hGsp.2.2.2.1 hnotPR
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun γ hγ W hWp hWht hW60 => havoid_T60 W hWp (le_of_eq hWht) hW60 γ (Finset.filter_subset _ _ hγ))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- Step 7: Combine ALL 4 sums via `case2a60w_and_lead_bound_chk` + `anchor66_total_bound60w`!
  have h1_card : (fs5.toFinset.biUnion Γ_reg5).card ≤
      (fs5.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0).sum := by
    have htoFin : ∀ ls : List (Row 5), (∑ f ∈ ls.toFinset,
        (if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0)) ≤
        (ls.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    calc (fs5.toFinset.biUnion Γ_reg5).card
        ≤ ∑ f ∈ fs5.toFinset, (Γ_reg5 f).card := Finset.card_biUnion_le
      _ ≤ ∑ f ∈ fs5.toFinset, (if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0) :=
            Finset.sum_le_sum fun f hf => hreg5_bound f (List.mem_toFinset.mp hf)
      _ ≤ _ := htoFin fs5
  have h2_card : (NonG.toFinset.biUnion Γ_on).card ≤ 45000000000 * (NonG.map w17).sum := by
    have htoFin : ∀ ls : List (Row 4), (∑ F ∈ ls.toFinset, w17 F) ≤ (ls.map w17).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]; omega
    calc (NonG.toFinset.biUnion Γ_on).card
        ≤ ∑ F ∈ NonG.toFinset, (Γ_on F).card := Finset.card_biUnion_le
      _ ≤ ∑ F ∈ NonG.toFinset, 45000000000 * w17 F :=
            Finset.sum_le_sum fun F hF => hNonG_bound F (List.mem_toFinset.mp hF)
      _ = 45000000000 * ∑ F ∈ NonG.toFinset, w17 F := (Finset.mul_sum _ _ _).symm
      _ ≤ 45000000000 * (NonG.map w17).sum := Nat.mul_le_mul_left _ (htoFin NonG)
  have h3_card : (Used_p.biUnion Γ_on).card ≤ 75000000000 * ∑ G ∈ Used_p, w17 G := by
    calc (Used_p.biUnion Γ_on).card
        ≤ ∑ G ∈ Used_p, (Γ_on G).card := Finset.card_biUnion_le
      _ ≤ ∑ G ∈ Used_p, 75000000000 * w17 G := Finset.sum_le_sum hUsed_p_bound
      _ = 75000000000 * ∑ G ∈ Used_p, w17 G := (Finset.mul_sum _ _ _).symm
  have h4_card : (Used_np.biUnion Γ_on).card ≤ 210000000000 * ∑ G ∈ Used_np, w17 G := by
    calc (Used_np.biUnion Γ_on).card
        ≤ ∑ G ∈ Used_np, (Γ_on G).card := Finset.card_biUnion_le
      _ ≤ ∑ G ∈ Used_np, 210000000000 * w17 G := Finset.sum_le_sum hUsed_np_bound
      _ = 210000000000 * ∑ G ∈ Used_np, w17 G := (Finset.mul_sum _ _ _).symm
  -- Base `case2a + 30 B * W17(Row4Facs) ≤ 79.000 T`!
  have hRow4_w17_eq : (Row4Facs.map w17).sum = (fs5.map fun f => ((r4Of f).map w17).sum).sum := by
    dsimp only [Row4Facs]; rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl
  have hw17_split : ∀ rs : List (Row 4), (rs.map w17).sum =
      (rs.map fun F => (shape F).b).sum + 7 * (rs.map fun F => (shape F).j).sum := fun rs => by
    induction rs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      dsimp only [w17]; ring
  have hbase_per : ∀ f ∈ fs5,
      (if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0) +
      30000000000 * ((r4Of f).map w17).sum ≤
      30000000000 * f.totalDegree + 2350000000000 * indexDegree f := by
    intro f hf
    have hsp := hr4Of_spec f hf
    have hfb : f.totalDegree ≤ 90 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_b
    have hfj : indexDegree f ≤ 43 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_j
    have hfh : f.degreeOf 4 ≤ 8 := (List.le_sum_of_mem (List.mem_map_of_mem hf)).trans hfs5_sum_h
    have hw_r4 : ((r4Of f).map w17).sum ≤ (f.totalDegree - f.degreeOf 4) + 7 * (indexDegree f - 4 * f.degreeOf 4) := by
      rw [hw17_split]; omega
    split_ifs with hh1
    · have hbh : f.degreeOf 4 ≤ f.totalDegree := f.degreeOf_le_totalDegree 4
      have hchk := case2a60w_and_lead_bound_chk (f.degreeOf 4) hh1 hfh (indexDegree f) (h4h_of_f f hf) hfj f.totalDegree hbh hfb
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw_r4) _).trans hchk
    · omega
  have hbase_sum : (fs5.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0).sum +
      30000000000 * (Row4Facs.map w17).sum ≤ 104000000000000 := by
    rw [hRow4_w17_eq]
    have haux : ∀ ls : List (Row 5), (∀ f ∈ ls, f ∈ fs5) →
        (ls.map fun f => if 1 ≤ f.degreeOf 4 then case2aRegCost60 90 (indexDegree f) (f.degreeOf 4) else 0).sum +
        30000000000 * (ls.map fun f => ((r4Of f).map w17).sum).sum ≤
        30000000000 * (ls.map fun f => f.totalDegree).sum + 2350000000000 * (ls.map fun f => indexDegree f).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        have h1 := hbase_per a (hmem a List.mem_cons_self)
        have h2 := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons] at h2 ⊢
        omega
    have h1 := haux fs5 (fun _ h => h)
    have h2 : 30000000000 * (fs5.map fun f => f.totalDegree).sum + 2350000000000 * (fs5.map fun f => indexDegree f).sum ≤
        30000000000 * 90 + 2350000000000 * 43 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hfs5_sum_b) (Nat.mul_le_mul_left _ hfs5_sum_j)
    exact (h1.trans h2).trans anchor66_total_bound60w
  have hRow4_w17_391 : (Row4Facs.map w17).sum ≤ 391 := by
    rw [hRow4_w17_eq]
    have haux : ∀ ls : List (Row 5), (∀ f ∈ ls, f ∈ fs5) →
        (ls.map fun f => ((r4Of f).map w17).sum).sum ≤
        (ls.map fun f => f.totalDegree).sum + 7 * (ls.map fun f => indexDegree f).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        have hsp := hr4Of_spec a (hmem a List.mem_cons_self)
        have ha : ((r4Of a).map w17).sum ≤ a.totalDegree + 7 * indexDegree a := by
          rw [hw17_split]; omega
        have h2 := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega
    exact (haux fs5 (fun _ h => h)).trans (by omega)
  have hNonG_391 : (NonG.map w17).sum ≤ 391 := by omega
  have hUp_sub : ∑ G ∈ Used_p, w17 G ≤ ∑ G ∈ G230_p, w17 G :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hUnp_sub : ∑ G ∈ Used_np, w17 G ≤ ∑ G ∈ G230_np, w17 G :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htot1 := (Finset.card_le_card hcov_in).trans (Finset.card_union_le _ _)
  have htot2 := Finset.card_union_le (fs5.toFinset.biUnion Γ_reg5 ∪ NonG.toFinset.biUnion Γ_on) (Used_p.biUnion Γ_on)
  have htot3 := Finset.card_union_le (fs5.toFinset.biUnion Γ_reg5) (NonG.toFinset.biUnion Γ_on)
  change Γ_in.card ≤ 110000000000000 + 45000000000 * (∑ G ∈ G230_p, w17 G) + 180000000000 * (∑ G ∈ G230_np, w17 G)
  omega

end
end Koala6978.Jet4.Subcase2bAncAnchor
