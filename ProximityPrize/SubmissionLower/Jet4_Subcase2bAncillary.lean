import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976_Tw
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBank230
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLead
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAnchor
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncRungs
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCase2C24B
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

/-!
# Complete Ancillary + Peeling + Ladder Assembly for Operation Mog-6976 (`Jet4_Subcase2bAncillary`)

Closes the full `h ≤ 2331`, `A = 179,633` ancillary descent bound:
- **`Γ_anc.card ≤ 1,224,000,000,000,000`**,
- Exports `(T1, Γ₁, T2, Γ₂, V)` satisfying ALL preconditions of
  `Jet4_Subcase2bPool24k.subcase2b_global_pool_bound_24k_caseA/B`!
-/

namespace Koala6978.Jet4.Subcase2bAncillary

noncomputable section

open Finset MvPolynomial
open K1 (I K node)
open K1_13 (Geom Row Shape InBox extend shape atJet OrderAt)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal markIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Row4Bank8000 (primaryBox8000 jetColumns8000 maxOrder8000 symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (primaryBox24000 jetColumns24000 maxOrder24000 symCount24000
  layerNeed24000 cutoff24000 BankRow24000)
open Koala6978.Jet4.Row4Bank24000_6976 (agreement6976 bankDegree6976_2350 maxOrder24000_6976
  layerNeed24000_6976)
open Koala6978.Jet4.Row4Bank24000_6976_Tw (row4_24000_generic_layers_76_2350_tw)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight MemSymbolicPower)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t
  symPowSubmodule)
open Koala6978.Jet4.Subcase2bSound24k (jetSubmodule24000)
open Koala6978.Jet4.Subcase2bSound24k_V4 (NEED_SHIFT1_6976)
open Koala6978.Jet4.Subcase2bCertBase (CAP_UNIT capW8000)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen GoodSurface2b
  clearDenom_irred_genToRow4 isPersPR714Shape2b height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface GenBankRow77
  generic_basis_layers_77 pr714_basis_layers_77 row4_8000_basis_layers_77
  trueWeight_of_genBankRow exists_pr40_row genToGeo_toGen)
open Koala6978.Jet4.Subcase2bBank230 (primaryBox230 maxOrder230 symCount230
  layerNeed230 sourceRank230 row4_230_primary_rank_77 bank230_77)
open Koala6978.Jet4.Subcase2bCase2a (orderAt_C_mul_row orderAt_finset_sum_row)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont globalDim2Cont_card_le atJet_eq_zero_of_orderAt_5d)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b needL24K)
open Koala6978.Jet4.Subcase2bAncLead (isPersPR714_imp_24B dvd_row4_of_toGen_dvd
  bad_pers_pow_24k_dvd gamma_lead_24k_bound_77)
open Koala6978.Jet4.Subcase2bAncAux (isKeptSurface_of_geoKept_of_box exists_liftChain_t1
  isPers24B_of_kept_PR0 trueWeight_of_dvd_row4 trueWeight_separant_of_le
  exists_basis_cut_of_not_kept_tw badPairs_of_Q230)
open Koala6978.Jet4.Subcase2bAncillaryCore (kept_g230_prod_w17_le kept_pr0_prod_w17_le
  kept_p8k60_factor_shape kept_p8k60_prod_w17_le g230_dispatch_p8k60)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (kept_p8k30_prod_w17_le g230_dispatch_p30_to22)
open Koala6978.Jet4.Subcase2bAncRow3 (isKeptSurface_of_geoKept_univ row2_factor_bound_77
  row2_factor_bound_30 row3_R1_bound_77)
open Koala6978.Jet4.Subcase2bAncAnchor (anchor66_bound_76)
open Koala6978.Jet4.Subcase2bGood2bDispatch (mem_pow3_of_pow_mul_mem_U_of_kept
  g230_dispatch_pr0_good2b g230_dispatch_k200_good2b)
open Koala6978.Jet4.Subcase2bAncRungs (rung1_dispatch_76 rung2_dispatch_76
  seq_peel_good2b rung3_dispatch_76)
open Koala6978.Jet4.Case2C (totalPrice78)
open Koala6978.Jet4.Subcase2bCase2C24B (case2C_tw_totalPrice78)
open scoped BigOperators Classical

/-! ### Section 1: `24K@15 → Pers24B`, Factor Extraction, Bank Builders, & Simple Sequential Peeler -/

private theorem sum_toFinset_le_list_map_sum {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private theorem sum_toFinset_eq_list_map_sum_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, List.map_cons, List.sum_cons,
      Finset.sum_insert (by rw [List.mem_toFinset]; exact hnd.1), ih hnd.2]

private theorem sum_image_le_nat {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (g : β → ℕ) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ t.image f
    · rw [Finset.insert_eq_of_mem hmem]; omega
    · rw [Finset.sum_insert hmem]; omega

private theorem sum_biUnion_le_nat {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (g : β → ℕ) :
    ∑ y ∈ s.biUnion t, g y ≤ ∑ x ∈ s, ∑ y ∈ t x, g y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ y ∈ t a ∪ u.biUnion t, g y ≤ (∑ y ∈ t a, g y) + ∑ y ∈ u.biUnion t, g y := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := g); omega
    omega

private theorem list_map_b_le_w17 (l : List (Row 4)) :
    (l.map fun F => (shape F).b).sum ≤ (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : (shape a).b ≤ linWeight 1 7 0 (shape a) := by unfold linWeight; omega
    omega

private theorem list_map_b_le_80_of_w17 (l : List (Row 4)) (hl : ∀ F ∈ l, 1 ≤ (shape F).t)
    (hw : (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 81) : (l.map fun F => (shape F).b).sum ≤ 80 := by
  cases l with
  | nil => simp
  | cons a tl =>
    have htl := list_map_b_le_w17 tl
    have ha1 := hl a (by simp)
    have h3 : 3 * (shape a).t ≤ (shape a).j := by
      have := shape4_three_t_le_j (toGen a); rwa [shape4_toGen] at this
    simp only [List.map_cons, List.sum_cons] at hw ⊢
    have hlw : linWeight 1 7 0 (shape a) = (shape a).b + 7 * (shape a).j := by unfold linWeight; omega
    omega

private theorem shape_eq_of_associated_toGen_anc {A B : Row 4} (hA0 : A ≠ 0) (_hB0 : B ≠ 0)
    (hass : Associated (toGen A) (toGen B)) : shape A = shape B := by
  obtain ⟨u, hu⟩ := hass
  have h1 : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have : (1 : GenJets) = toGen 1 := (map_one toGen).symm
    rw [this, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
    have hm := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, h1] at hm
    rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩; rw [ha] at hm; dsimp only at hm
    have h1' : ub = 0 := by omega
    have h2' : uj = 0 := by omega
    have h3' : ut = 0 := by omega
    subst h1' h2' h3'; rfl
  have hm := shape4_mul_eq (k := GenericField)
    (fun h => hA0 (toGen_injective (h.trans (map_zero _).symm))) u.ne_zero
  rw [hu, hu_sh, shape4_toGen, shape4_toGen] at hm
  rcases ha : shape A with ⟨ab, aj, at_⟩; rcases hb : shape B with ⟨bb, bj, bt⟩
  rw [ha, hb] at hm; dsimp only at hm
  have h1' : ab = bb := by omega
  have h2' : aj = bj := by omega
  have h3' : at_ = bt := by omega
  subst h1' h2' h3'; rfl

private theorem pairwise_not_assoc_forall {l : List (Row 4)}
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B)) :
    ∀ G₁ ∈ l.toFinset, ∀ G₂ ∈ l.toFinset, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂) := by
  induction l with
  | nil => intro _ h; simp at h
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpw
    intro G₁ h1 G₂ h2 hne
    rw [List.toFinset_cons, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hpw.1 G₂ (List.mem_toFinset.mp h2')
    · exact fun ha => hpw.1 G₁ (List.mem_toFinset.mp h1') ha.symm
    · exact ih hpw.2 G₁ h1' G₂ h2' hne

private theorem k24_28_j11_kill :
    checkFactorFailBox4 32160 13920 4320 4 11 1 symCount24000 layerNeed24000_6976 15 = true := by decide +kernel

private theorem k24_28_maxB_ok :
    (List.range 8).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 32160 13920 4320 (maxPersistentB24B j + 1) j 1 symCount24000
        layerNeed24000_6976 15) = true := by decide +kernel

private theorem isPers24B_of_kept_24K28 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K28 B_24K60 : Bank4Data Γ s)
    (h28_box : B_24K28.box = ⟨32160, 13920, 4320⟩) (h28_sym : B_24K28.symCount = symCount24000)
    (h28_need : B_24K28.layerNeed = layerNeed24000_6976) (h28_sh : B_24K28.shift = 15)
    (h60_sh : B_24K60.shift = 19) (h_same_U : ∀ r, B_24K60.U r = B_24K28.U r)
    (h_same_max : B_24K60.maxOrder = B_24K28.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept28 : IsKeptFactor B_24K28 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj10 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K28 (toGen F) hF.ne_zero (b := 4) (j := 11) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h28_box, h28_sym, h28_need, h28_sh]; exact k24_28_j11_kill) hkept28
  have hb_le : (shape F).b ≤ maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_28_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K28 (toGen F) hF.ne_zero
      (b := maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h28_box, h28_sym, h28_need, h28_sh]; exact hchk) hkept28
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, hj10⟩, hb_le⟩
  · intro r hr P hPU
    have hr28 : r ∈ Finset.Icc (B_24K28.shift + 1) B_24K28.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept28 r hr28 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K28.shift)).trans hd

private theorem irred_toGen_of_irred_row4 {F : Row 4} (hF : Irreducible F) (hb1 : 1 ≤ (shape F).b) :
    Irreducible (toGen F) := by
  have hFg0 : toGen F ≠ 0 := fun h => hF.ne_zero (toGen_injective (h.trans (map_zero _).symm))
  have hnu : ¬ IsUnit (toGen F) := by
    intro hu; obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv0 : v ≠ 0 := fun h => one_ne_zero (by rw [← hv, h, mul_zero])
    have hm := shape4_mul_eq (k := GenericField) hFg0 hv0
    rw [hv, shape4_toGen] at hm
    have h1b : (shape4 (1 : GenJets)).b = 0 := by simp [shape4]
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hFg0
  obtain ⟨G, u, hG_irr, hu0, hGeq, _, _⟩ := clearDenom_irred_genToRow4 hg_irr
  have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
  have hass_gG : Associated g (toGen G) := ⟨hCu.unit, by rw [hGeq, mul_comm]; rfl⟩
  have hG_dvd_F_gen : toGen G ∣ toGen F := hass_gG.symm.dvd.trans hg_dvd
  -- Clear denominator of quotient in `GenericField` to get `C c * F = G * H` in UFD `Row 4`:
  obtain ⟨q, hq⟩ := hG_dvd_F_gen
  let denOf (e : K1_13_2_2.JetExp) : Polynomial Geom :=
    (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (q.coeff e))).2.1
  have hden0 (e : K1_13_2_2.JetExp) : denOf e ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
      (nonZeroDivisors (Polynomial Geom)) (q.coeff e))).2.2
  let c : Polynomial Geom := ∏ e ∈ q.support, denOf e
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hden0 e
  have hnum (e : K1_13_2_2.JetExp) (he : e ∈ q.support) :
      ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
        algebraMap (Polynomial Geom) GenericField c * q.coeff e := by
    let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (q.coeff e))
    have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (q.coeff e))
    have hd : algebraMap (Polynomial Geom) GenericField (denOf e) * q.coeff e =
        algebraMap (Polynomial Geom) GenericField pr.1 := by
      rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
    obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem denOf he
    refine ⟨w * pr.1, ?_⟩
    have hc_eq : c = denOf e * w := hw
    rw [map_mul, hc_eq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf e)), mul_assoc, hd]
  choose a ha using hnum
  let H : Row 4 := ∑ e ∈ q.support, MvPolynomial.monomial e (if h : e ∈ q.support then a e h else 0)
  have hHq : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * q = toGen H := by
    apply MvPolynomial.ext; intro e; rw [MvPolynomial.coeff_C_mul]
    change algebraMap (Polynomial Geom) GenericField c * q.coeff e =
      algebraMap (Polynomial Geom) GenericField (H.coeff e)
    by_cases he : e ∈ q.support
    · have hHe : H.coeff e = a e he := by
        dsimp only [H]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dite_eq_left he]
        · intro b _ hbe; rw [MvPolynomial.coeff_monomial, ite_eq_right hbe]
        · intro h; exact (h he).elim
      rw [hHe, ha e he]
    · have hHe : H.coeff e = 0 := by
        dsimp only [H]; rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun b hb => by rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h : b = e => he (h ▸ hb))]
      rw [hHe, map_zero, MvPolynomial.notMem_support_iff.mp he, mul_zero]
  have hrow_eq : MvPolynomial.C c * F = G * H := by
    apply toGen_injective
    rw [map_mul, map_mul, ← hHq,
      show toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) from MvPolynomial.map_C _ _,
      hq]
    ring
  have hGb1 : 1 ≤ (shape G).b := by
    have hG_irr_gen : Irreducible (toGen G) := hass_gG.irreducible hg_irr
    by_contra h0; push Not at h0
    have htd : (toGen G).totalDegree = 0 := by change (shape4 (toGen G)).b = 0; rw [shape4_toGen]; omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hcoeff0 : (toGen G).coeff 0 ≠ 0 := fun h => hG_irr_gen.ne_zero (by rw [hC, h, map_zero])
    exact hG_irr_gen.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hcoeff0).map MvPolynomial.C)
  have hG_ndvd_C : ¬ G ∣ MvPolynomial.C c := by
    rintro ⟨K_r, hKr⟩
    have hKr0 : K_r ≠ 0 := fun h => hc0 (MvPolynomial.C_injective (σ := Fin 4) (R := Polynomial Geom)
      (by rw [hKr, h, mul_zero, map_zero]))
    have hm := shape4_mul_eq (k := GenericField)
      (fun h => hG_irr.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hKr0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hKr, shape4_toGen] at hm
    have hCb : (shape (MvPolynomial.C c : Row 4)).b = 0 := by simp [shape]
    have hGb_eq : (shape4 (toGen G)).b = (shape G).b := by rw [shape4_toGen]
    rw [hCb, hGb_eq] at hm
    omega
  have hG_dvd_F : G ∣ F := (hG_irr.prime.dvd_mul.mp ⟨H, hrow_eq⟩).resolve_left hG_ndvd_C
  have hass_GF : Associated G F := hG_irr.associated_of_dvd hF hG_dvd_F
  exact (hass_gG.trans (hass_GF.map toGen)).irreducible hg_irr

private def dedupAssocAnc : List (Row 4) → List (Row 4)
  | [] => []
  | a :: tl =>
    let rest := dedupAssocAnc tl
    if ∃ b ∈ rest, Associated (toGen a) (toGen b) then rest else a :: rest

private theorem dedupAssocAnc_subset (l : List (Row 4)) : ∀ x ∈ dedupAssocAnc l, x ∈ l := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    intro x hx; unfold dedupAssocAnc at hx; dsimp only at hx
    split_ifs at hx
    · exact List.mem_cons_of_mem a (ih x hx)
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih x hx')

private theorem dedupAssocAnc_pairwise (l : List (Row 4)) :
    (dedupAssocAnc l).Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    unfold dedupAssocAnc; dsimp only
    split_ifs with h
    · exact ih
    · push Not at h; exact List.pairwise_cons.mpr ⟨h, ih⟩

private theorem dedupAssocAnc_covers (l : List (Row 4)) :
    ∀ x ∈ l, ∃ y ∈ dedupAssocAnc l, Associated (toGen x) (toGen y) := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    intro x hx; unfold dedupAssocAnc; dsimp only
    split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h
      · exact ih x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x, List.mem_cons_self, Associated.refl _⟩
      · obtain ⟨y, hy, hass⟩ := ih x hx'
        exact ⟨y, List.mem_cons_of_mem a hy, hass⟩

private theorem extract_kept_factors {Γ : Finset K} {s : K → Polynomial K}
    (B : Bank4Data Γ s) (hpos : B.shift * B.symCount < B.layerNeed) :
    ∃ ls : List (Row 4),
      (∀ F ∈ ls, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b ∧ IsKeptFactor B (toGen F)) ∧
      ls.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) ∧
      ∀ F_gen : GenJets, Irreducible F_gen → IsKeptFactor B F_gen →
        ∃ F ∈ ls, Associated F_gen (toGen F) := by
  classical
  have hex_r : ∃ r₀ ∈ Finset.Icc (B.shift + 1) B.maxOrder, 0 < B.d r₀ := by
    by_contra hno; push Not at hno
    have hsplit : Finset.Icc 1 B.maxOrder ⊆ Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder := by
      intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
    have hle1 : ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r ≤
        (∑ r ∈ Finset.Icc 1 B.shift, B.d r) + ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r := by
      have h1 : ∑ r ∈ Finset.Icc 1 B.maxOrder, B.d r ≤
          ∑ r ∈ Finset.Icc 1 B.shift ∪ Finset.Icc (B.shift + 1) B.maxOrder, B.d r :=
        Finset.sum_le_sum_of_subset hsplit
      have h2 := Finset.sum_union_inter (s₁ := Finset.Icc 1 B.shift)
        (s₂ := Finset.Icc (B.shift + 1) B.maxOrder) (f := B.d)
      omega
    have hhi0 : ∑ r ∈ Finset.Icc (B.shift + 1) B.maxOrder, B.d r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hlo : ∑ r ∈ Finset.Icc 1 B.shift, B.d r ≤ B.shift * B.symCount := by
      calc _ ≤ ∑ _ ∈ Finset.Icc 1 B.shift, B.symCount := Finset.sum_le_sum fun r _ => B.hd_le r
        _ = B.shift * B.symCount := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have hsum := B.hsum; omega
  obtain ⟨r₀, hr₀, hd₀⟩ := hex_r
  have hr₀_1 : r₀ ∈ Finset.Icc 1 B.maxOrder := by
    simp only [Finset.mem_Icc] at hr₀ ⊢; omega
  have hU_ne : B.U r₀ ≠ ⊥ := fun hb => by
    have := B.hfin r₀ hr₀_1; rw [hb, finrank_bot] at this; omega
  obtain ⟨P₀, hP₀U, hP₀_ne⟩ : ∃ P₀ ∈ B.U r₀, P₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hU_ne (eq_bot_iff.mpr fun x hx => hall x hx)
  let gs : List GenJets := (UniqueFactorizationMonoid.factors P₀).toList
  have hgs_irr : ∀ g ∈ gs, Irreducible g := fun g hg =>
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hgs_prod : Associated gs.prod P₀ := by
    rw [Multiset.prod_toList]; exact UniqueFactorizationMonoid.factors_prod hP₀_ne
  have hmk (g : GenJets) : ∃ F : Row 4, Irreducible g →
      Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).b ∧ Associated (toGen F) g := by
    by_cases hg : Irreducible g
    · obtain ⟨F, u, hF_irr, hu0, hFeq, _, _⟩ := clearDenom_irred_genToRow4 hg
      have hCu : IsUnit (MvPolynomial.C u : GenJets) := (isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C
      have hass : Associated g (toGen F) := ⟨hCu.unit, by rw [hFeq, mul_comm]; rfl⟩
      have hFg : Irreducible (toGen F) := hass.irreducible hg
      have hb1 : 1 ≤ (shape F).b := by
        by_contra h0; push Not at h0
        have htd : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => hFg.ne_zero (by rw [hC, h, map_zero])
        exact hFg.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      exact ⟨F, fun _ => ⟨hF_irr, hFg, hb1, hass.symm⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose mkF hmkF using hmk
  let fs_raw : List (Row 4) := (gs.map mkF).filter fun F => decide (IsKeptFactor B (toGen F))
  let ls := dedupAssocAnc fs_raw
  refine ⟨ls, ?_, dedupAssocAnc_pairwise fs_raw, ?_⟩
  · intro F hF
    have hFraw := dedupAssocAnc_subset fs_raw F hF
    have hFf := List.mem_filter.mp hFraw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hFf.1
    have hsp := hmkF g (hgs_irr g hg)
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, of_decide_eq_true hFf.2⟩
  · intro F_gen hF_irr hF_kept
    have hdvd : F_gen ∣ P₀ := (dvd_pow_self F_gen (by have := (Finset.mem_Icc.mp hr₀).1; omega)).trans
      (hF_kept r₀ hr₀ P₀ hP₀U)
    have hdvd_prod : F_gen ∣ gs.prod := hdvd.trans hgs_prod.symm.dvd
    have hex_g : ∃ g ∈ gs, Associated F_gen g := by
      have haux : ∀ l : List GenJets, (∀ g ∈ l, Irreducible g) → F_gen ∣ l.prod → ∃ g ∈ l, Associated F_gen g := by
        intro l; induction l with
        | nil => intro _ hd; exact absurd (isUnit_of_dvd_one hd) hF_irr.not_isUnit
        | cons a tl ih =>
          intro hi hd; rw [List.prod_cons] at hd
          rcases hF_irr.prime.dvd_mul.mp hd with ha | htl
          · exact ⟨a, List.mem_cons_self, hF_irr.associated_of_dvd (hi a List.mem_cons_self) ha⟩
          · obtain ⟨g, hg, hass⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx)) htl
            exact ⟨g, List.mem_cons_of_mem _ hg, hass⟩
      exact haux gs hgs_irr hdvd_prod
    obtain ⟨g, hg, hass_g⟩ := hex_g
    have hmk_sp := hmkF g (hgs_irr g hg)
    have hass_mk : Associated F_gen (toGen (mkF g)) := hass_g.trans hmk_sp.2.2.2.symm
    have hkept_mk : IsKeptFactor B (toGen (mkF g)) := fun r hr P hP =>
      (pow_dvd_pow_of_dvd hass_mk.symm.dvd _).trans (hF_kept r hr P hP)
    have hmem_raw : mkF g ∈ fs_raw :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hg, decide_eq_true hkept_mk⟩
    obtain ⟨F, hF_ls, hass_F⟩ := dedupAssocAnc_covers fs_raw (mkF g) hmem_raw
    exact ⟨F, hF_ls, hass_mk.trans hass_F⟩

private def bankOfGenBasis {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (m : ℕ) (box : Shape) (hch : box.j ≤ box.b ∧ 3 * box.t ≤ box.j)
    (cols : Finset K1_13_2_2.JetExp)
    (hcols : ∀ e ∈ cols, e.sum (fun _ a => a) ≤ box.b ∧ e.sum (fun i a => i.val * a) ≤ box.j ∧ e 3 ≤ box.t)
    (maxOrd symCnt need sh : ℕ) (hsh : sh < maxOrd)
    (d : ℕ → ℕ) (rg : ∀ r, Fin (d r) → Row 4)
    (hsum : need ≤ ∑ r ∈ Finset.Icc 1 maxOrd, d r)
    (hd_le : ∀ r, d r ≤ symCnt)
    (hrest : ∀ r ∈ Finset.Icc 1 maxOrd,
      LinearIndependent GenericField (fun i => toGen (rg r i)) ∧
      (∀ i, GenBankRow77 w m box cols (m * Koala6978.Jet4.Descent.agreement6977 - 1 -
        (r - 1) * Koala6978.Jet4.Descent.pr714Width77) (rg r i)) ∧
      (∀ i, ∀ γ ∈ Γ, OrderAt (rg r i) (extend (s γ)) r)) :
    Bank4Data Γ s :=
  let U : ℕ → Submodule GenericField GenJets := fun r =>
    Submodule.span GenericField (Set.range fun i : Fin (d r) => toGen (rg r i))
  { box := box
    box_ch := hch.1
    cols := cols
    maxOrder := maxOrd
    symCount := symCnt
    layerNeed := need
    shift := sh
    hshift_lt := hsh
    d := d
    U := U
    hcols_box := hcols
    hsum := hsum
    hd_le := hd_le
    hfin := fun r hr => by rw [finrank_span_eq_card (hrest r hr).1, Fintype.card_fin]
    hsupp := fun r hr P hP => by
      refine Submodule.span_induction (p := fun g _ => g.support ⊆ cols)
        (fun g hg => ?_) (by simp)
        (fun _ _ _ _ hx hy => MvPolynomial.support_add.trans (Finset.union_subset hx hy))
        (fun _ _ _ hx => MvPolynomial.support_smul.trans hx) hP
      obtain ⟨i, rfl⟩ := hg
      intro e he
      exact ((hrest r hr).2.1 i).2.2.1 (MvPolynomial.support_map_subset _ _ he)
    hclear := fun r hr P hP hP0 => by
      rw [Submodule.mem_span_range_iff_exists_fun] at hP
      obtain ⟨a, rfl⟩ := hP
      have hex_f (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
          a i = IsLocalization.mk' GenericField num den := by
        obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (a i)
        exact ⟨num, den, h.symm⟩
      choose num den hfrac using hex_f
      let c : Polynomial Geom := ∏ i : Fin (d r), (den i).1
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mem_nonZeroDivisors_iff_ne_zero.mp (den i).2
      let b (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
      have hcb (i : Fin (d r)) :
          algebraMap (Polynomial Geom) GenericField c * a i = algebraMap (Polynomial Geom) GenericField (b i) := by
        rw [hfrac i]
        have hc_eq : c = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
          (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
        rw [hc_eq, map_mul, mul_comm (algebraMap _ _ (den i).1), mul_assoc,
          IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        simp [b, mul_comm]
      let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (b i) * rg r i
      have hQgen : toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) *
          ∑ i : Fin (d r), a i • toGen (rg r i) := by
        unfold toGen Q; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, hcb i]
      have hcalg0 : algebraMap (Polynomial Geom) GenericField c ≠ 0 := fun hz =>
        hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (hz.trans (map_zero _).symm))
      have hQ0 : Q ≠ 0 := fun hz => by
        rw [hz, map_zero] at hQgen
        exact (mul_eq_zero.mp hQgen.symm).elim (fun h => hcalg0 (MvPolynomial.C_eq_zero.mp h)) hP0
      have hQsupp : Q.support = (∑ i : Fin (d r), a i • toGen (rg r i)).support := by
        ext e; rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
        have hcm : (toGen Q).coeff e = algebraMap (Polynomial Geom) GenericField (Q.coeff e) :=
          MvPolynomial.coeff_map _ _ e
        have hcm2 : (toGen Q).coeff e = algebraMap (Polynomial Geom) GenericField c *
            (∑ i : Fin (d r), a i • toGen (rg r i)).coeff e := by rw [hQgen, MvPolynomial.coeff_C_mul]
        constructor
        · intro hq hp
          have : algebraMap (Polynomial Geom) GenericField (Q.coeff e) = 0 := by rw [← hcm, hcm2, hp, mul_zero]
          exact hq (IsFractionRing.injective (Polynomial Geom) GenericField (this.trans (map_zero _).symm))
        · intro hp hq
          have : algebraMap (Polynomial Geom) GenericField c *
              (∑ i : Fin (d r), a i • toGen (rg r i)).coeff e = 0 := by rw [← hcm2, hcm, hq, map_zero]
          exact (mul_eq_zero.mp this).elim hcalg0 hp
      exact ⟨Q, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, fun γ hγ =>
        orderAt_finset_sum_row Finset.univ _ fun i _ => orderAt_C_mul_row (b i) ((hrest r hr).2.2 i γ hγ)⟩ }

private theorem seq_peel_simple {Γ_in : Finset K} {s : K → Polynomial K}
    (fs : List (Row 4)) (P : K → Prop) (cost : Row 4 → ℕ)
    (hstep : ∀ F ∈ fs, ∀ Γ_cur : Finset K, Γ_cur ⊆ Γ_in →
      (∀ γ ∈ Γ_cur, atJet F (extend (s γ)) = 0) →
      ∃ Γ_k : Finset K, Γ_k ⊆ Γ_cur ∧ (Γ_cur \ Γ_k).card ≤ cost F ∧ ∀ γ ∈ Γ_k, P γ) :
    ∃ (Γ_rem Γ_bad Γ_keep : Finset K),
      Γ_rem ⊆ Γ_in ∧ Γ_bad ⊆ Γ_in ∧ Γ_keep ⊆ Γ_in ∧
      Γ_in ⊆ Γ_rem ∪ Γ_bad ∪ Γ_keep ∧
      (∀ γ ∈ Γ_rem, ∀ F ∈ fs, atJet F (extend (s γ)) ≠ 0) ∧
      Γ_bad.card ≤ (fs.map cost).sum ∧
      ∀ γ ∈ Γ_keep, P γ := by
  classical
  induction fs generalizing Γ_in with
  | nil =>
    exact ⟨Γ_in, ∅, ∅, Subset.refl _, Finset.empty_subset _, Finset.empty_subset _,
      by simp, fun _ _ _ h => absurd h List.not_mem_nil, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | cons F tl ih =>
    let Γ_F := Γ_in.filter fun γ => atJet F (extend (s γ)) = 0
    let Γ_next := Γ_in \ Γ_F
    obtain ⟨Γ_k1, hk1_sub, hbad1, hP1⟩ := hstep F List.mem_cons_self Γ_F
      (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    obtain ⟨Γ_rem, Γ_bad2, Γ_k2, hrem_sub, hbad2_sub, hk2_sub, hcov2, hrem_ne, hbad2, hP2⟩ :=
      ih (Γ_in := Γ_next) (fun G hG Γ_cur hcur hon =>
        hstep G (List.mem_cons_of_mem F hG) Γ_cur (hcur.trans Finset.sdiff_subset) hon)
    refine ⟨Γ_rem, (Γ_F \ Γ_k1) ∪ Γ_bad2, Γ_k1 ∪ Γ_k2,
      hrem_sub.trans Finset.sdiff_subset,
      Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (hbad2_sub.trans Finset.sdiff_subset),
      Finset.union_subset (hk1_sub.trans (Finset.filter_subset _ _)) (hk2_sub.trans Finset.sdiff_subset),
      ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      by_cases hF0 : atJet F (extend (s γ)) = 0
      · have hγF : γ ∈ Γ_F := Finset.mem_filter.mpr ⟨hγ, hF0⟩
        by_cases hk : γ ∈ Γ_k1
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hk)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγF, hk⟩)))
      · have hγn : γ ∈ Γ_next := Finset.mem_sdiff.mpr ⟨hγ, fun h => hF0 (Finset.mem_filter.mp h).2⟩
        rcases Finset.mem_union.mp (hcov2 hγn) with hrb | hk2
        · rcases Finset.mem_union.mp hrb with hr | hb2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hb2))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hk2)
    · intro γ hγ G hG
      rcases List.mem_cons.mp hG with rfl | hG'
      · intro h0; exact (Finset.mem_sdiff.mp (hrem_sub hγ)).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hrem_sub hγ), h0⟩)
      · exact hrem_ne γ hγ G hG'
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hbad1 hbad2)
    · intro γ hγ; rcases Finset.mem_union.mp hγ with h1 | h2
      · exact hP1 γ h1
      · exact hP2 γ h2

private theorem globalDim2Cont_union_subset {Γ : Finset K} {s : K → Polynomial K}
    (A B : Finset (Row 4 × Row 4)) :
    GlobalDim2Cont Γ s (A ∪ B) ⊆ GlobalDim2Cont Γ s A ∪ GlobalDim2Cont Γ s B := by
  intro γ hγ
  obtain ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hpq, hmin⟩, hH, hmark⟩ := Finset.mem_filter.mp hγ
  rcases Finset.mem_union.mp hpq with hA | hB
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hA, hmin⟩, hH, hmark⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hB, hmin⟩, hH, hmark⟩)

private theorem globalDim2Cont_mono {Γ : Finset K} {s : K → Polynomial K}
    {A B : Finset (Row 4 × Row 4)} (hAB : A ⊆ B) :
    GlobalDim2Cont Γ s A ⊆ GlobalDim2Cont Γ s B := by
  intro γ hγ
  obtain ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hpq, hmin⟩, hH, hmark⟩ := Finset.mem_filter.mp hγ
  exact Finset.mem_filter.mpr ⟨hγΓ, C, h1, h2, h3, h4, ⟨pq, hAB hpq, hmin⟩, hH, hmark⟩

/-! ### Section 2: `BadPairs` + `BadPairs_24` Construction (`≤ 4.000 T`) -/

private theorem build_BadPairs_24 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (Q_230 : Row 4) (hQ0 : Q_230 ≠ 0) (hQbox : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQxdeg : ∀ m ∈ Q_230.support, (Q_230.coeff m).natDegree ≤ 41393099)
    (B_8K60 B_8K30 B_PR0 B_24K22_76 B_24K28 B_24K60 : Bank4Data Γ s)
    (h8K60_b : B_8K60.box.b = 10667) (h8K60_sh : B_8K60.shift = 55)
    (h8K30_b : B_8K30.box.b = 10667) (h8K30_sh : B_8K30.shift = 25)
    (h8K_same_U : ∀ r, B_8K30.U r = B_8K60.U r) (h8K_same_max : B_8K30.maxOrder = B_8K60.maxOrder)
    (h8K_same_box : B_8K30.box = B_8K60.box) (h8K_same_d : ∀ r, B_8K30.d r = B_8K60.d r)
    (rg8 : ∀ r ∈ Finset.Icc 1 B_8K60.maxOrder, Fin (B_8K60.d r) → Row 4)
    (hspan8 : ∀ r (hr : r ∈ Finset.Icc 1 B_8K60.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg8 r hr i))) = B_8K60.U r)
    (hrg8_props : ∀ r (hr : r ∈ Finset.Icc 1 B_8K60.maxOrder) (i : Fin (B_8K60.d r)),
      rg8 r hr i ≠ 0 ∧ InBox (shape (rg8 r hr i)) B_8K60.box ∧ K1_13.TrueWeightLE (rg8 r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg8 r hr i) (extend (s γ)) r)
    (hPR0_b : B_PR0.box.b = 4024) (hPR0_sh : B_PR0.shift = 0)
    (rgPR : ∀ r ∈ Finset.Icc 1 B_PR0.maxOrder, Fin (B_PR0.d r) → Row 4)
    (hspanPR : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rgPR r hr i))) = B_PR0.U r)
    (hrgPR_props : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder) (i : Fin (B_PR0.d r)),
      rgPR r hr i ≠ 0 ∧ InBox (shape (rgPR r hr i)) B_PR0.box ∧ K1_13.TrueWeightLE (rgPR r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rgPR r hr i) (extend (s γ)) r)
    (h22_sh : B_24K22_76.shift = 7)
    (h28_box : B_24K28.box = ⟨32160, 13920, 4320⟩) (h28_sym : B_24K28.symCount = symCount24000)
    (h28_need : B_24K28.layerNeed = layerNeed24000_6976) (h28_sh : B_24K28.shift = 15)
    (h60_sh : B_24K60.shift = 19)
    (h22_same_U : ∀ r, B_24K22_76.U r = B_24K28.U r) (h22_same_max : B_24K22_76.maxOrder = B_24K28.maxOrder)
    (h60_same_U : ∀ r, B_24K60.U r = B_24K28.U r) (h60_same_max : B_24K60.maxOrder = B_24K28.maxOrder)
    (rg24 : ∀ r ∈ Finset.Icc 1 B_24K28.maxOrder, Fin (B_24K28.d r) → Row 4)
    (hspan24 : ∀ r (hr : r ∈ Finset.Icc 1 B_24K28.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rg24 r hr i))) = B_24K28.U r)
    (hrg24_props : ∀ r (hr : r ∈ Finset.Icc 1 B_24K28.maxOrder) (i : Fin (B_24K28.d r)),
      rg24 r hr i ≠ 0 ∧ InBox (shape (rg24 r hr i)) B_24K28.box ∧ K1_13.TrueWeightLE (rg24 r hr i) 5000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rg24 r hr i) (extend (s γ)) r)
    (PR0_rem : List (Row 4))
    (hPR_spec : ∀ F ∈ PR0_rem, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).t ∧
      (shape F).b ≤ 80 ∧ (shape F).j ≤ 10 ∧ K1_13.TrueWeightLE F 2000000000)
    (hPR_sum_b : (PR0_rem.map fun F => (shape F).b).sum ≤ 80) :
    ∃ (BadPairs BadPairs_24 : Finset (Row 4 × Row 4)) (facs : Finset (Row 4)),
      BadPairs ⊆ BadPairs_24 ∧
      (∀ F ∈ facs, Irreducible F ∧ 1 ≤ (shape F).b ∧ F ∣ Q_230) ∧
      (∀ F ∈ PR0_rem, (F, separant F) ∈ BadPairs) ∧
      (∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
        Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
        t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
        K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000) ∧
      (∀ pq ∈ BadPairs_24, ∃ b_a j_a t_a : ℕ,
        Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
        t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
        K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000) ∧
      (GlobalDim2Cont Γ s BadPairs_24).card ≤ 4010000000000 ∧
      (∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).b → F ∣ Q_230 →
        ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀)) ∧
      (∀ F ∈ facs, 1 ≤ (shape F).t → (F, separant F) ∈ BadPairs ∧ K1_13.TrueWeightLE (separant F) 2000000000) ∧
      (∀ F ∈ facs, 1 ≤ (shape F).t → ¬ IsKeptFactor B_PR0 (toGen F) →
        (F, separant F) ∈ BadPairs ∧
        ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_PR0.box ∧ (F, Q₁) ∈ BadPairs ∧
          ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) 1) ∧
      (∀ ZP : Ideal GeoJets, ZP.IsPrime → ZP.height = 2 → toGeneric Q_230 ∈ ZP →
        ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
          (IsKeptSurface B_8K60 ZP → (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K60 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_8K30 ZP → (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_8K30 ZP → IsKeptSurface B_PR0 ZP →
            (∀ F ∈ facs, 1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → IsKeptFactor B_PR0 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP) ∧
          (IsKeptSurface B_24K22_76 ZP →
            (∀ F ∈ facs, 1 ≤ (shape F).t → isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
              IsKeptFactor B_24K60 (toGen F) → toGeneric F ∉ ZP) →
            ∃ pq ∈ BadPairs_24, intersectionIdeal pq.1 pq.2 ≤ ZP ∧
              (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (ZP.comap genToGeo) ^ 3))) := by
  classical
  have hK1p_big : 10000 < K1.p := by decide
  obtain ⟨BP0, facs, hfacs_sp, hQ_mem_fac, hBP0_ok, hBP0_card, _, hBP0_PR, hBP0_univ⟩ :=
    badPairs_of_Q230 hm Q_230 hQ0 hQbox hQxdeg B_8K60 B_8K30 B_PR0
      h8K60_b h8K60_sh h8K30_b h8K30_sh h8K_same_U h8K_same_max
      rg8 hspan8 hrg8_props h8K_same_box h8K_same_d hPR0_b hPR0_sh rgPR hspanPR hrgPR_props
  -- Helper: `x`-deg & `TrueWeightLE ≤ 2B` for every `F ∈ facs` (`F ∣ Q_230`)
  have hQ_tw : K1_13.TrueWeightLE Q_230 2000000000 := by
    intro m hm_s
    have h1 := hQxdeg m hm_s
    have htot : m.sum (fun _ c => c) ≤ 308 := (MvPolynomial.le_totalDegree hm_s).trans hQbox.1
    have h2 : m.sum (fun i c => (133671 - i.val) * c) ≤ 133671 * 308 := by
      calc m.sum (fun i c => (133671 - i.val) * c)
          ≤ m.sum (fun _ c => 133671 * c) := Finsupp.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 133671 * m.sum (fun _ c => c) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
        _ ≤ 133671 * 308 := Nat.mul_le_mul_left _ htot
    omega
  have hfac_box : ∀ F ∈ facs, InBox (shape F) ⟨308, 129, 43⟩ := fun F hF => by
    obtain ⟨R, hR⟩ := (hfacs_sp F hF).2.2
    have hF0 := (hfacs_sp F hF).1.ne_zero
    have hR0 : R ≠ 0 := fun h => hQ0 (by rw [hR, h, mul_zero])
    have hm := shape4_mul_eq (k := GenericField)
      (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm)))
      (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
    rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hm
    have hQ1 : (shape Q_230).b ≤ 308 := hQbox.1
    have hQ2 : (shape Q_230).j ≤ 129 := hQbox.2.1
    have hQ3 : (shape Q_230).t ≤ 43 := hQbox.2.2
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have hfac_tw : ∀ F ∈ facs, K1_13.TrueWeightLE F 2000000000 := fun F hF =>
    trueWeight_of_dvd_row4 hQ0 (hfacs_sp F hF).2.2 hQ_tw
  have hfac_xdeg : ∀ F ∈ facs, ∀ m ∈ F.support, (F.coeff m).natDegree ≤ 41393099 := fun F hF m hm_s => by
    have h1 := Koala6978.Jet4.Subcase2bAncLead.natDegree_pow_dvd_row4 (k := 1) (by omega) hQ0
      (by simpa using (hfacs_sp F hF).2.2) hQxdeg m hm_s
    simpa using h1
  -- Deduplicate `facs` up to `Associated (toGen ·)` for degree sum `≤ 308`!
  let facs_nd : List (Row 4) := dedupAssocAnc facs.toList
  have hfacs_nd_sub : ∀ F ∈ facs_nd, F ∈ facs := fun F hF => Finset.mem_toList.mp (dedupAssocAnc_subset _ F hF)
  have hfacs_nd_pw : facs_nd.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := dedupAssocAnc_pairwise _
  have hfacs_nd_sum_b : (facs_nd.map fun F => (shape F).b).sum ≤ 308 := by
    have hprod_dvd : (facs_nd.map toGen).prod ∣ toGen Q_230 := by
      have haux : ∀ l : List (Row 4), (∀ F ∈ l, F ∈ facs) →
          l.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) → (l.map toGen).prod ∣ toGen Q_230 := by
        intro l; induction l with
        | nil => intro _ _; simp
        | cons a tl ih =>
          intro hmem hpw; rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.prod_cons]
          have ha_irr : Irreducible (toGen a) :=
            irred_toGen_of_irred_row4 (hfacs_sp a (hmem a List.mem_cons_self)).1 (hfacs_sp a (hmem a List.mem_cons_self)).2.1
          have hda : toGen a ∣ toGen Q_230 := map_dvd toGen (hfacs_sp a (hmem a List.mem_cons_self)).2.2
          have hdtl : (tl.map toGen).prod ∣ toGen Q_230 :=
            ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hpw.2
          have hrel : IsRelPrime (toGen a) (tl.map toGen).prod := by
            have hrel_l : ∀ ls : List (Row 4), (∀ x ∈ ls, IsRelPrime (toGen a) (toGen x)) →
                IsRelPrime (toGen a) (ls.map toGen).prod := by
              intro ls; induction ls with
              | nil => intro _; exact isRelPrime_one_right
              | cons x xs ihx =>
                intro hr; rw [List.map_cons, List.prod_cons]
                exact (hr x List.mem_cons_self).mul_right (ihx fun y hy => hr y (List.mem_cons_of_mem _ hy))
            exact hrel_l tl fun x hx => ha_irr.isRelPrime_iff_not_dvd.mpr fun hd =>
              hpw.1 x hx (ha_irr.associated_of_dvd
                (irred_toGen_of_irred_row4 (hfacs_sp x (hmem x (List.mem_cons_of_mem _ hx))).1
                  (hfacs_sp x (hmem x (List.mem_cons_of_mem _ hx))).2.1) hd)
          exact hrel.mul_dvd hda hdtl
      exact haux facs_nd hfacs_nd_sub hfacs_nd_pw
    have hprod_b : (facs_nd.map toGen).prod ≠ 0 ∧ (shape4 (facs_nd.map toGen).prod).b =
        (facs_nd.map fun F => (shape F).b).sum := by
      have haux : ∀ l : List (Row 4), (∀ F ∈ l, F ∈ facs) →
          (l.map toGen).prod ≠ 0 ∧ (shape4 (l.map toGen).prod).b = (l.map fun F => (shape F).b).sum := by
        intro l; induction l with
        | nil => intro _; simp [shape4]
        | cons a tl ih =>
          intro hm'; obtain ⟨htl0, htlb⟩ := ih (fun x hx => hm' x (List.mem_cons_of_mem _ hx))
          have ha0 : toGen a ≠ 0 := fun h => (hfacs_sp a (hm' a List.mem_cons_self)).1.ne_zero
            (toGen_injective (h.trans (map_zero _).symm))
          rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
          have hmul := shape4_mul_eq (k := GenericField) ha0 htl0
          rw [shape4_toGen] at hmul; exact ⟨mul_ne_zero ha0 htl0, by omega⟩
      exact haux facs_nd hfacs_nd_sub
    obtain ⟨R, hR⟩ := hprod_dvd
    have hR0 : R ≠ 0 := fun h => hQ0 (toGen_injective (by rw [hR, h, mul_zero, map_zero]))
    have hmul := shape4_mul_eq (k := GenericField) hprod_b.1 hR0
    rw [← hR, shape4_toGen] at hmul
    have hQb : (shape Q_230).b ≤ 308 := hQbox.1; omega
  -- 1. `BP_PR0_sep`: `(F, separant F)` for `F ∈ PR0_rem` (`≤ 0.002 T`)
  let BP_PR0_sep : Finset (Row 4 × Row 4) := PR0_rem.toFinset.image fun F => (F, separant F)
  -- Helper: `¬ F ∣ separant F` for irreducible `F` with `1 ≤ t < K1.p`
  have hndvd_sep : ∀ {F : Row 4}, Irreducible F → 1 ≤ (shape F).t → (shape F).t < K1.p → ¬ F ∣ separant F :=
    fun {F} hF ht1 htp hdiv => by
      obtain ⟨q, hq⟩ := hdiv
      have hsep0 : separant F ≠ 0 := by
        have ht_ne : (shape F).t ≠ 0 := by omega
        have he := MvPolynomial.degreeOf_eq_sup (3 : Fin 4) F
        have hne_s : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF.ne_zero
        obtain ⟨m, hm_s, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne_s (fun u : Fin 4 →₀ ℕ => u 3)
        have hm3 : m 3 = (shape F).t := by change m 3 = F.degreeOf 3; rw [he]; exact hm_eq.symm
        intro hz
        have hcf := congrArg (fun P : Row 4 => P.coeff (m - Finsupp.single (3 : Fin 4) 1)) hz
        rw [AddMonoidAlgebra.coeff_zero] at hcf
        change (MvPolynomial.pderiv (3 : Fin 4) F).coeff (m - Finsupp.single (3 : Fin 4) 1) = 0 at hcf
        rw [MvPolynomial.coeff_pderiv] at hcf
        have hadd : m - Finsupp.single (3 : Fin 4) 1 + Finsupp.single (3 : Fin 4) 1 = m := by
          ext i; by_cases hi : i = 3
          · subst hi; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, hm3]; omega
          · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hi)]
            omega
        rw [hadd] at hcf
        have hm3_nat : (m - Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 + 1 = (shape F).t := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hm3]; omega
        have hcast : (((m - Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 : ℕ) : Polynomial Geom) + 1 =
            ((shape F).t : Polynomial Geom) := by rw [← hm3_nat, Nat.cast_add, Nat.cast_one]
        rw [hcast] at hcf
        have hnat_ne : ((shape F).t : Polynomial Geom) ≠ 0 := by
          have _ : CharP Geom K1.p := charP_of_injective_ringHom K1_13.embed.injective K1.p
          have _ : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
          intro h0; exact absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p _).mp h0)) (by omega)
        exact (mul_eq_zero.mp hcf).elim (MvPolynomial.mem_support_iff.mp hm_s) hnat_ne
      have hq0 : q ≠ 0 := fun h => hsep0 (by rw [hq, h, mul_zero])
      have hm := shape4_mul_eq (k := GenericField)
        (fun h => hF.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
        (fun h => hq0 (toGen_injective (h.trans (map_zero _).symm)))
      rw [← map_mul, ← hq, shape4_toGen, shape4_toGen] at hm
      have hsep_t : (shape (separant F)).t ≤ (shape F).t - 1 := by
        change (MvPolynomial.pderiv (3 : Fin 4) F).degreeOf 3 ≤ F.degreeOf 3 - 1
        rw [MvPolynomial.degreeOf_le_iff]; intro m hm_s
        have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
          rw [MvPolynomial.mem_support_iff] at hm_s ⊢
          rw [MvPolynomial.coeff_pderiv] at hm_s
          intro hc; exact hm_s (by rw [hc, zero_mul])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm'
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
      omega
  have hsep_b_le : ∀ F : Row 4, (shape (separant F)).b ≤ (shape F).b := fun F => by
    change (MvPolynomial.pderiv (3 : Fin 4) F).totalDegree ≤ F.totalDegree
    rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun m hm_s => ?_
    have hm' : m + Finsupp.single (3 : Fin 4) 1 ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm_s ⊢
      rw [MvPolynomial.coeff_pderiv] at hm_s; intro hc; exact hm_s (by rw [hc, zero_mul])
    have hle := MvPolynomial.le_totalDegree hm'
    have hsub : m.sum (fun _ c => c) ≤ (m + Finsupp.single (3 : Fin 4) 1).sum (fun _ c => c) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.sum_le_sum fun i _ => Nat.le_add_right _ _
    exact hsub.trans hle
  have hBP_PR0_ok : ∀ pq ∈ BP_PR0_sep, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hpq
    have hsp := hPR_spec F (List.mem_toFinset.mp hF)
    have h3t : 3 * (shape F).t ≤ (shape F).j := by
      have := shape4_three_t_le_j (toGen F); rwa [shape4_toGen] at this
    have hF_t1 : 1 ≤ (shape F).t := hsp.2.2.1
    have hF_j10 : (shape F).j ≤ 10 := hsp.2.2.2.2.1
    refine ⟨(shape F).b, max (shape F).j 4, (shape F).t, hsp.1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      hF_t1, by omega, by omega, by omega, hndvd_sep hsp.1 hF_t1 (by dsimp only; omega),
      hsp.2.2.2.2.2, trueWeight_separant_of_le hsp.2.2.2.2.2⟩
  have hBP_PR0_card : (GlobalDim2Cont Γ s BP_PR0_sep).card ≤ 2000000000 := by
    have hg := globalDim2Cont_card_le hm BP_PR0_sep fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_PR0_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_PR0_sep, (shape pq.1).b * (shape pq.2).b ≤ 80 * 80 := by
      have h1 : ∑ pq ∈ BP_PR0_sep, (shape pq.1).b * (shape pq.2).b ≤
          ∑ F ∈ PR0_rem.toFinset, (shape F).b * (shape (separant F)).b :=
        sum_image_le_nat PR0_rem.toFinset (fun F => (F, separant F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
      have h2 : ∑ F ∈ PR0_rem.toFinset, (shape F).b * (shape (separant F)).b ≤
          (∑ F ∈ PR0_rem.toFinset, (shape F).b) * 80 := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun F hF => Nat.mul_le_mul_left _ <|
          (hsep_b_le F).trans (hPR_spec F (List.mem_toFinset.mp hF)).2.2.2.1
      have h3 : ∑ F ∈ PR0_rem.toFinset, (shape F).b ≤ (PR0_rem.map fun F => (shape F).b).sum :=
        sum_toFinset_le_list_map_sum PR0_rem (fun F => (shape F).b)
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (h3.trans hPR_sum_b)))
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  let BP_facs_sep_nd : Finset (Row 4 × Row 4) :=
    (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t).image fun F => (F, separant F)
  have hBP_fsep_ok : ∀ pq ∈ BP_facs_sep_nd, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨hFl, ht1⟩ := Finset.mem_filter.mp hF
    have hFm := hfacs_nd_sub F (List.mem_toFinset.mp hFl)
    have hFb := hfac_box F hFm
    have hFb1 : (shape F).b ≤ 308 := hFb.1
    have hFj1 : (shape F).j ≤ 129 := hFb.2.1
    have hFt1 : (shape F).t ≤ 43 := hFb.2.2
    refine ⟨(shape F).b, max (shape F).j 4, (shape F).t, (hfacs_sp F hFm).1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      ht1, by omega, by omega, by omega, hndvd_sep (hfacs_sp F hFm).1 ht1 (by dsimp only; omega),
      hfac_tw F hFm, trueWeight_separant_of_le (hfac_tw F hFm)⟩
  have hBP_fsep_card : (GlobalDim2Cont Γ s BP_facs_sep_nd).card ≤ 26000000000 := by
    have hg := globalDim2Cont_card_le hm BP_facs_sep_nd fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_fsep_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_facs_sep_nd, (shape pq.1).b * (shape pq.2).b ≤ 308 * 308 := by
      have h1 := sum_image_le_nat (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t)
        (fun F => (F, separant F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
      have h2 : ∑ F ∈ facs_nd.toFinset.filter (fun F => 1 ≤ (shape F).t), (shape F).b * (shape (separant F)).b ≤
          (∑ F ∈ facs_nd.toFinset, (shape F).b) * 308 := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (Finset.sum_le_sum fun F hF => ?_)
        exact Nat.mul_le_mul_left _ ((hsep_b_le F).trans (hfac_box F (hfacs_nd_sub F (List.mem_toFinset.mp hF))).1)
      have h3 : ∑ F ∈ facs_nd.toFinset, (shape F).b ≤ (facs_nd.map fun F => (shape F).b).sum :=
        sum_toFinset_le_list_map_sum facs_nd (fun F => (shape F).b)
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (h3.trans hfacs_nd_sum_b)))
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  -- 2. `BP_t0_lift`: lift chain for `t = 0` factors in `facs_nd` (`≤ 0.030 T`)
  have hex_lift (F : Row 4) : ∃ S : Finset (Row 4),
      (F ∈ facs_nd ∧ (shape F).t = 0) →
        (∀ H ∈ S, Irreducible H ∧ 1 ≤ (shape H).t ∧ (shape H).b ≤ (shape F).b ∧
          (shape H).j ≤ 3 * (shape H).b ∧ K1_13.TrueWeightLE H 2000000000) ∧
        (∑ H ∈ S, (shape H).b) ≤ (shape F).b ∧
        ∀ ZP : Ideal GeoJets, ZP.IsPrime → toGeneric F ∈ ZP →
          ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
            ∃ H ∈ S, toGeneric H ∈ ZP := by
    by_cases hcond : F ∈ facs_nd ∧ (shape F).t = 0
    · have hFm := hfacs_nd_sub F hcond.1
      obtain ⟨S, hS1, hS2, hS3⟩ := exists_liftChain_t1 308 F (hfacs_sp F hFm).1 (hfacs_sp F hFm).2.1
        (hfac_box F hFm).1 le_rfl (hfac_xdeg F hFm)
      exact ⟨S, fun _ => ⟨hS1, hS2, hS3⟩⟩
    · exact ⟨∅, fun h => (hcond h).elim⟩
  choose liftOf hliftOf using hex_lift
  let BP_t0_lift : Finset (Row 4 × Row 4) :=
    (facs_nd.toFinset.filter fun F => (shape F).t = 0).biUnion fun F => (liftOf F).image fun H => (H, F)
  have hBP_t0_ok : ∀ pq ∈ BP_t0_lift, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := by
    intro pq hpq
    obtain ⟨F, hF, hpair⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hFl, ht0⟩ := Finset.mem_filter.mp hF
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hpair
    have hFm := hfacs_nd_sub F (List.mem_toFinset.mp hFl)
    have hFb := hfac_box F hFm
    have hHsp := (hliftOf F ⟨List.mem_toFinset.mp hFl, ht0⟩).1 H hH
    have hndvd : ¬ H ∣ F := by
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h => (hfacs_sp F hFm).1.ne_zero (by rw [hq, h, mul_zero])
      have hm := shape4_mul_eq (k := GenericField)
        (fun h => hHsp.1.ne_zero (toGen_injective (h.trans (map_zero _).symm)))
        (fun h => hq0 (toGen_injective (h.trans (map_zero _).symm)))
      rw [← map_mul, ← hq, shape4_toGen, shape4_toGen] at hm; omega
    have hFb1 : (shape F).b ≤ 308 := hFb.1
    have hHb1 : (shape H).b ≤ (shape F).b := hHsp.2.2.1
    have hHj1 : (shape H).j ≤ 3 * (shape H).b := hHsp.2.2.2.1
    have hHt_le : (shape H).t ≤ (shape H).b := by
      have := shape4_three_t_le_j (toGen H); rw [shape4_toGen] at this; omega
    refine ⟨(shape H).b, max (shape H).j 4, (shape H).t, hHsp.1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      hHsp.2.1, by omega, by omega, by omega, hndvd, hHsp.2.2.2.2, hfac_tw F hFm⟩
  have hBP_t0_card : (GlobalDim2Cont Γ s BP_t0_lift).card ≤ 26000000000 := by
    have hg := globalDim2Cont_card_le hm BP_t0_lift fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_t0_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_t0_lift, (shape pq.1).b * (shape pq.2).b ≤ 308 * 308 := by
      have hbi : ∑ pq ∈ BP_t0_lift, (shape pq.1).b * (shape pq.2).b ≤
          ∑ F ∈ facs_nd.toFinset.filter (fun F => (shape F).t = 0),
            ∑ pq ∈ (liftOf F).image (fun H => (H, F)), (shape pq.1).b * (shape pq.2).b :=
        sum_biUnion_le_nat _ _ _
      have hper : ∀ F ∈ facs_nd.toFinset.filter (fun F => (shape F).t = 0),
          ∑ pq ∈ (liftOf F).image (fun H => (H, F)), (shape pq.1).b * (shape pq.2).b ≤ (shape F).b * 308 := fun F hF => by
        obtain ⟨hFl, ht0⟩ := Finset.mem_filter.mp hF
        have h1 := sum_image_le_nat (liftOf F) (fun H => (H, F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
        have h2 : ∑ H ∈ liftOf F, (shape H).b * (shape F).b = (∑ H ∈ liftOf F, (shape H).b) * (shape F).b :=
          (Finset.sum_mul ..).symm
        have h3 := (hliftOf F ⟨List.mem_toFinset.mp hFl, ht0⟩).2.1
        have h4 := (hfac_box F (hfacs_nd_sub F (List.mem_toFinset.mp hFl))).1
        exact h1.trans (by rw [h2]; exact (Nat.mul_le_mul_right _ h3).trans (Nat.mul_le_mul_left _ h4))
      have h3 : ∑ F ∈ facs_nd.toFinset, (shape F).b ≤ 308 :=
        (sum_toFinset_le_list_map_sum facs_nd (fun F => (shape F).b)).trans hfacs_nd_sum_b
      calc _ ≤ ∑ F ∈ facs_nd.toFinset.filter (fun F => (shape F).t = 0), (shape F).b * 308 :=
            hbi.trans (Finset.sum_le_sum hper)
        _ ≤ ∑ F ∈ facs_nd.toFinset, (shape F).b * 308 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ F ∈ facs_nd.toFinset, (shape F).b) * 308 := (Finset.sum_mul ..).symm
        _ ≤ 308 * 308 := Nat.mul_le_mul_right _ h3
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  -- 3. `BP_24_cut`: `(F, Q_24 F)` for `F ∈ facs_nd` with `1 ≤ t ∧ ¬ IsKeptFactor B_24K28` (`≤ 2.650 T`)
  have hex_cut28 (F : Row 4) : ∃ r k : ℕ, ∃ Q₁ : Row 4,
      (F ∈ facs_nd ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)) →
        r ∈ Finset.Icc (B_24K28.shift + 1) B_24K28.maxOrder ∧ k < r - B_24K28.shift ∧
        Q₁ ≠ 0 ∧ ¬ F ∣ Q₁ ∧ InBox (shape Q₁) B_24K28.box ∧ K1_13.TrueWeightLE Q₁ 5000000000 ∧
        toGen (F ^ k * Q₁) ∈ B_24K28.U r := by
    by_cases hcond : F ∈ facs_nd ∧ 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)
    · have hFm := hfacs_nd_sub F hcond.1
      have hFg := irred_toGen_of_irred_row4 (hfacs_sp F hFm).1 (hfacs_sp F hFm).2.1
      obtain ⟨r, k, Q₁, hr, hk, hQ₁0, hndvd, hQ₁box, hQ₁tw, _, hQ₁U⟩ :=
        exists_basis_cut_of_not_kept_tw B_24K28 rg24 hspan24 hrg24_props (hfacs_sp F hFm).1 hcond.2.1 hFg hcond.2.2
      exact ⟨r, k, Q₁, fun _ => ⟨hr, hk, hQ₁0, hndvd, hQ₁box, hQ₁tw, hQ₁U⟩⟩
    · exact ⟨0, 0, 1, fun h => (hcond h).elim⟩
  choose r28 k28 Q28 hcut28 using hex_cut28
  let BP_24_cut : Finset (Row 4 × Row 4) :=
    (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)).image fun F => (F, Q28 F)
  have hBP_24cut_ok : ∀ pq ∈ BP_24_cut, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000 := by
    intro pq hpq; obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨hFl, ht1, hnk⟩ := Finset.mem_filter.mp hF
    have hFm := hfacs_nd_sub F (List.mem_toFinset.mp hFl)
    have hFb := hfac_box F hFm
    have hFb1 : (shape F).b ≤ 308 := hFb.1
    have hFj1 : (shape F).j ≤ 129 := hFb.2.1
    have hFt1 : (shape F).t ≤ 43 := hFb.2.2
    have hsp := hcut28 F ⟨List.mem_toFinset.mp hFl, ht1, hnk⟩
    exact ⟨(shape F).b, max (shape F).j 4, (shape F).t, (hfacs_sp F hFm).1, ⟨le_rfl, le_max_left _ _, le_rfl⟩,
      ht1, by omega, by omega, by omega, hsp.2.2.2.1, hfac_tw F hFm, hsp.2.2.2.2.2.1⟩
  have hBP_24cut_card : (GlobalDim2Cont Γ s BP_24_cut).card ≤ 2649000000000 := by
    have hg := globalDim2Cont_card_le hm BP_24_cut fun pq hpq => by
      obtain ⟨_, _, _, h1, _, h2, _, _, _, h3, _, _⟩ := hBP_24cut_ok pq hpq; exact ⟨h1, by omega, h3⟩
    have hsum : ∑ pq ∈ BP_24_cut, (shape pq.1).b * (shape pq.2).b ≤ 308 * 32160 := by
      have h1 := sum_image_le_nat
        (facs_nd.toFinset.filter fun F => 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F))
        (fun F => (F, Q28 F)) (fun pq => (shape pq.1).b * (shape pq.2).b)
      have h2 : ∑ F ∈ facs_nd.toFinset.filter (fun F => 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K28 (toGen F)),
            (shape F).b * (shape (Q28 F)).b ≤ (∑ F ∈ facs_nd.toFinset, (shape F).b) * 32160 := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun F hF => Nat.mul_le_mul_left _ <| by
          obtain ⟨hFl, ht1, hnk⟩ := Finset.mem_filter.mp hF
          have hb := (hcut28 F ⟨List.mem_toFinset.mp hFl, ht1, hnk⟩).2.2.2.2.1.1
          rwa [h28_box] at hb).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      have h3 : ∑ F ∈ facs_nd.toFinset, (shape F).b ≤ 308 :=
        (sum_toFinset_le_list_map_sum facs_nd (fun F => (shape F).b)).trans hfacs_nd_sum_b
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
    exact hg.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)).trans (by norm_num))
  -- Combine `BadPairs := BP0 ∪ BP_PR0_sep ∪ BP_facs_sep_nd` and `BadPairs_24 := BadPairs ∪ BP_t0_lift ∪ BP_24_cut`!
  let BadPairs : Finset (Row 4 × Row 4) := BP0 ∪ BP_PR0_sep ∪ BP_facs_sep_nd
  let BadPairs_24 : Finset (Row 4 × Row 4) := BadPairs ∪ BP_t0_lift ∪ BP_24_cut
  have hBP_sub : BadPairs ⊆ BadPairs_24 := Finset.subset_union_left.trans Finset.subset_union_left
  have hBad_ok : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000 := fun pq hpq => by
    rcases Finset.mem_union.mp hpq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hBP0_ok pq h1
      · exact hBP_PR0_ok pq h2
    · exact hBP_fsep_ok pq h3
  have hBad24_ok : ∀ pq ∈ BadPairs_24, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000 := fun pq hpq => by
    have htw5 : ∀ {Q : Row 4}, K1_13.TrueWeightLE Q 2000000000 → K1_13.TrueWeightLE Q 5000000000 :=
      fun h m hm => (h m hm).trans (by norm_num)
    rcases Finset.mem_union.mp hpq with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hBad_ok pq h1
        exact ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, htw5 a9⟩
      · obtain ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hBP_t0_ok pq h2
        exact ⟨b, j, t, a1, a2, a3, a4, a5, a6, a7, a8, htw5 a9⟩
    · exact hBP_24cut_ok pq h3
  have htot_card : (GlobalDim2Cont Γ s BadPairs_24).card ≤ 4010000000000 := by
    have h1 : (GlobalDim2Cont Γ s BadPairs_24).card ≤
        (GlobalDim2Cont Γ s (BadPairs ∪ BP_t0_lift)).card + (GlobalDim2Cont Γ s BP_24_cut).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) (BadPairs ∪ BP_t0_lift) BP_24_cut)).trans
        (Finset.card_union_le _ _)
    have h2 : (GlobalDim2Cont Γ s (BadPairs ∪ BP_t0_lift)).card ≤
        (GlobalDim2Cont Γ s BadPairs).card + (GlobalDim2Cont Γ s BP_t0_lift).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) BadPairs BP_t0_lift)).trans
        (Finset.card_union_le _ _)
    have h3 : (GlobalDim2Cont Γ s BadPairs).card ≤
        (GlobalDim2Cont Γ s (BP0 ∪ BP_PR0_sep)).card + (GlobalDim2Cont Γ s BP_facs_sep_nd).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) (BP0 ∪ BP_PR0_sep) BP_facs_sep_nd)).trans
        (Finset.card_union_le _ _)
    have h4 : (GlobalDim2Cont Γ s (BP0 ∪ BP_PR0_sep)).card ≤
        (GlobalDim2Cont Γ s BP0).card + (GlobalDim2Cont Γ s BP_PR0_sep).card :=
      (Finset.card_le_card (globalDim2Cont_union_subset (Γ := Γ) (s := s) BP0 BP_PR0_sep)).trans
        (Finset.card_union_le _ _)
    omega
  have hinter_le : ∀ {A B : Row 4} {ZP : Ideal GeoJets}, toGeneric A ∈ ZP → toGeneric B ∈ ZP →
      intersectionIdeal A B ≤ ZP := fun hA hB => by
    rw [intersectionIdeal, Ideal.span_le]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hA
    · rw [Set.mem_singleton_iff.mp hx']; exact hB
  refine ⟨BadPairs, BadPairs_24, facs_nd.toFinset, hBP_sub,
    fun F hF => hfacs_sp F (hfacs_nd_sub F (List.mem_toFinset.mp hF)),
    fun F hF => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨F, List.mem_toFinset.mpr hF, rfl⟩)),
    hBad_ok, hBad24_ok, htot_card, ?_, ?_, ?_, ?_⟩
  · -- `F ∣ Q_230 → ∃ F₀ ∈ facs_nd.toFinset, Associated (toGen F) (toGen F₀)` via Krull height-1 minimal prime!
    intro F hF hFg hb1 hdvd
    have hFgeo_nu : ¬ IsUnit (toGeneric F) := by
      intro hu
      have htd : (toGeneric F).totalDegree = 0 := by
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        have hF0 : toGeneric F ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hF.ne_zero
        have hv0 : v ≠ 0 := fun h => one_ne_zero (by rw [← hv, h, mul_zero])
        have hm := shape4_mul_eq (k := GeoField) hF0 hv0
        rw [hv] at hm; have h1 : (shape4 (1 : GeoJets)).b = 0 := by simp [shape4]
        change (shape4 (toGeneric F)).b = 0; omega
      have h2 := K1_13_6_3_6.totalDegree_toGeneric F
      rw [htd] at h2; change 0 = (shape F).b at h2; omega
    have hne_top : Ideal.span ({toGeneric F} : Set GeoJets) ≠ ⊤ := by
      rwa [ne_eq, Ideal.span_singleton_eq_top]
    have hex_mp : ∃ P : Ideal GeoJets, (Ideal.span ({toGeneric F} : Set GeoJets)).IsMinimalPrime P := by
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({toGeneric F} : Set GeoJets)) hne_top
      obtain ⟨P, hPmin, _⟩ := Ideal.exists_minimalPrimes_le hle
      exact ⟨P, hPmin⟩
    obtain ⟨P, hPmin⟩ := hex_mp
    have _ : P.IsPrime := hPmin.isPrime
    have hFP : toGeneric F ∈ P := hPmin.le (Ideal.subset_span (Set.mem_singleton _))
    have hQP : toGeneric Q_230 ∈ P := by
      obtain ⟨R, hR⟩ := hdvd
      rw [← genToGeo_toGen, hR, map_mul, map_mul, genToGeo_toGen]
      exact P.mul_mem_right _ hFP
    obtain ⟨F₁, hF₁, hF₁P⟩ := hQ_mem_fac P hPmin.isPrime hQP
    have hP_ht : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hPmin
    have hcom_ht : (P.comap genToGeo).height ≤ 1 := by
      rw [height_comap_genToGeo_eq hPmin.isPrime]; exact hP_ht
    have _ : (P.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo P
    have hspan_p : (Ideal.span ({toGen F} : Set GenJets)).IsPrime :=
      (Ideal.span_singleton_prime hFg.ne_zero).mpr hFg.prime
    have _ : (Ideal.span ({toGen F} : Set GenJets)).IsPrime := hspan_p
    have hspan_le : Ideal.span ({toGen F} : Set GenJets) ≤ P.comap genToGeo := by
      rw [Ideal.span_le]; intro x hx; rw [Set.mem_singleton_iff.mp hx]
      change toGen F ∈ Ideal.comap genToGeo P; rw [Ideal.mem_comap, genToGeo_toGen]; exact hFP
    have hcom_eq : P.comap genToGeo = Ideal.span ({toGen F} : Set GenJets) := by
      by_contra hne
      have hlt : Ideal.span ({toGen F} : Set GenJets) < P.comap genToGeo := lt_of_le_of_ne hspan_le (Ne.symm hne)
      have hbot_lt : (⊥ : Ideal GenJets) < Ideal.span ({toGen F} : Set GenJets) :=
        bot_lt_iff_ne_bot.mpr (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hFg.ne_zero)
      have h1 : (⊥ : Ideal GenJets).height < (Ideal.span ({toGen F} : Set GenJets)).height :=
        Ideal.height_strict_mono_of_isPrime hbot_lt
      have h2 : (Ideal.span ({toGen F} : Set GenJets)).height < (P.comap genToGeo).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      have h0 : (⊥ : Ideal GenJets).height = 0 := Ideal.height_eq_zero_iff_eq_bot.mpr rfl
      rw [h0] at h1
      have hge1 : (1 : ℕ∞) ≤ (Ideal.span ({toGen F} : Set GenJets)).height := Order.one_le_iff_pos.mpr h1
      have hge2 : (2 : ℕ∞) ≤ (P.comap genToGeo).height := Order.add_one_le_of_lt (lt_of_le_of_lt hge1 h2)
      exact not_lt_of_ge hge2 (lt_of_le_of_lt hcom_ht (by decide : (1 : ℕ∞) < 2))
    have hF₁_mem : toGen F₁ ∈ Ideal.span ({toGen F} : Set GenJets) := by
      rw [← hcom_eq, Ideal.mem_comap, genToGeo_toGen]; exact hF₁P
    have hdvd_g : toGen F ∣ toGen F₁ := Ideal.mem_span_singleton.mp hF₁_mem
    have hF₁_irr : Irreducible (toGen F₁) := irred_toGen_of_irred_row4 (hfacs_sp F₁ hF₁).1 (hfacs_sp F₁ hF₁).2.1
    have hass1 : Associated (toGen F) (toGen F₁) := hFg.associated_of_dvd hF₁_irr hdvd_g
    obtain ⟨F₀, hF₀, hass2⟩ := dedupAssocAnc_covers facs.toList F₁ (Finset.mem_toList.mpr hF₁)
    exact ⟨F₀, List.mem_toFinset.mpr hF₀, hass1.trans hass2⟩
  · intro F hF ht1
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, ht1⟩, rfl⟩),
      trueWeight_separant_of_le (hfac_tw F (hfacs_nd_sub F (List.mem_toFinset.mp hF)))⟩
  · intro F hF ht1 hnkPR
    obtain ⟨hsep, Q₁, hnd, hQb, hQmem, hQord⟩ := hBP0_PR F (hfacs_nd_sub F (List.mem_toFinset.mp hF)) ht1 hnkPR
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hsep),
      Q₁, hnd, hQb, Finset.mem_union_left _ (Finset.mem_union_left _ hQmem), hQord⟩
  · intro ZP hZp hZht hQZ g hgZ hsep_g hinv_g
    have hfac_transfer : ∀ {F : Row 4}, F ∈ facs → ∃ G ∈ facs_nd.toFinset, Associated (toGen F) (toGen G) := fun {F} hF => by
      obtain ⟨G, hG, hass⟩ := dedupAssocAnc_covers facs.toList F (Finset.mem_toList.mpr hF)
      exact ⟨G, List.mem_toFinset.mpr hG, hass⟩
    have hmem_iff : ∀ {A B : Row 4}, Associated (toGen A) (toGen B) → (toGeneric A ∈ ZP ↔ toGeneric B ∈ ZP) := by
      intro A B ⟨u, hu⟩
      have h1 : toGeneric B = genToGeo (u : GenJets) * toGeneric A := by
        rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm]
      have h2 : toGeneric A = genToGeo (u⁻¹ : GenJetsˣ) * toGeneric B := by
        rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm (genToGeo (toGen A)),
          ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      exact ⟨fun h => h1 ▸ ZP.mul_mem_left _ h, fun h => h2 ▸ ZP.mul_mem_left _ h⟩
    have hsh_eq_ass : ∀ {A B : Row 4}, A ≠ 0 → B ≠ 0 → Associated (toGen A) (toGen B) → shape A = shape B := by
      intro A B hA0 hB0 ⟨u, hu⟩
      have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
        have hm := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
        rw [Units.mul_inv] at hm
        have h1 : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
          have : (1 : GenJets) = toGen 1 := (map_one toGen).symm
          rw [this, shape4_toGen]; simp [shape, K1_13.indexDegree]
        rw [h1] at hm
        rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩; rw [ha] at hm; dsimp only at hm
        have h1' : ub = 0 := by omega
        have h2' : uj = 0 := by omega
        have h3' : ut = 0 := by omega
        subst h1' h2' h3'; rfl
      have hm := shape4_mul_eq (k := GenericField)
        (fun h => hA0 (toGen_injective (h.trans (map_zero _).symm))) u.ne_zero
      rw [hu, hu_sh, shape4_toGen, shape4_toGen] at hm
      rcases ha : shape A with ⟨ab, aj, at_⟩; rcases hb : shape B with ⟨bb, bj, bt⟩
      rw [ha, hb] at hm; dsimp only at hm
      have h1' : ab = bb := by omega
      have h2' : aj = bj := by omega
      have h3' : at_ = bt := by omega
      subst h1' h2' h3'; rfl
    have hkept_ass : ∀ {B : Bank4Data Γ s} {A C : Row 4}, Associated (toGen A) (toGen C) →
        IsKeptFactor B (toGen A) → IsKeptFactor B (toGen C) := fun hass hk r hr P hP =>
      (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (hk r hr P hP)
    have hu := hBP0_univ ZP hZp hZht hQZ g hgZ hsep_g hinv_g
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk60 hno
      obtain ⟨pq, hpq, hle⟩ := hu.1 hk60 fun F hF ht1 hkF => by
        obtain ⟨G, hG, hass⟩ := hfac_transfer hF
        have hsh := hsh_eq_ass (hfacs_sp F hF).1.ne_zero (hfacs_sp G (hfacs_nd_sub G (List.mem_toFinset.mp hG))).1.ne_zero hass
        exact fun hFZ => hno G hG (hsh ▸ ht1) (hkept_ass hass hkF) ((hmem_iff hass).mp hFZ)
      exact ⟨pq, Finset.mem_union_left _ (Finset.mem_union_left _ hpq), hle⟩
    · intro hk30 hno
      obtain ⟨pq, hpq, hle⟩ := hu.2.1 hk30 fun F hF ht1 hkF => by
        obtain ⟨G, hG, hass⟩ := hfac_transfer hF
        have hsh := hsh_eq_ass (hfacs_sp F hF).1.ne_zero (hfacs_sp G (hfacs_nd_sub G (List.mem_toFinset.mp hG))).1.ne_zero hass
        exact fun hFZ => hno G hG (hsh ▸ ht1) (hkept_ass hass hkF) ((hmem_iff hass).mp hFZ)
      exact ⟨pq, Finset.mem_union_left _ (Finset.mem_union_left _ hpq), hle⟩
    · intro hk30 hkPR hno
      obtain ⟨pq, hpq, hle⟩ := hu.2.2 hk30 hkPR fun F hF ht1 hkF30 hkFPR => by
        obtain ⟨G, hG, hass⟩ := hfac_transfer hF
        have hsh := hsh_eq_ass (hfacs_sp F hF).1.ne_zero (hfacs_sp G (hfacs_nd_sub G (List.mem_toFinset.mp hG))).1.ne_zero hass
        exact fun hFZ => hno G hG (hsh ▸ ht1) (hkept_ass hass hkF30) (hkept_ass hass hkFPR) ((hmem_iff hass).mp hFZ)
      exact ⟨pq, Finset.mem_union_left _ (Finset.mem_union_left _ hpq), hle⟩
    · -- Clause 4 (`IsKeptSurface B_24K22_76 ZP`, ZERO `B_8K30`/`B_PR0` needed!):
      intro hk22 hnoT1
      obtain ⟨F₀, hF₀, hF₀Z⟩ := hQ_mem_fac ZP hZp hQZ
      obtain ⟨F, hF_to, hass⟩ := hfac_transfer hF₀
      have hFl : F ∈ facs_nd := List.mem_toFinset.mp hF_to
      have hFm := hfacs_nd_sub F hFl
      have hFZ : toGeneric F ∈ ZP := (hmem_iff hass).mp hF₀Z
      by_cases ht0 : (shape F).t = 0
      · obtain ⟨H, hH, hHZ⟩ := (hliftOf F ⟨hFl, ht0⟩).2.2 ZP hZp hFZ g hgZ hsep_g hinv_g
        refine ⟨(H, F), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_to, ht0⟩, Finset.mem_image.mpr ⟨H, hH, rfl⟩⟩)),
          hinter_le hHZ hFZ, Or.inl (hfac_tw F hFm)⟩
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hsepF : toGeneric (separant F) ∈ ZP
        · refine ⟨(F, separant F), hBP_sub (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_to, ht1⟩, rfl⟩)),
            hinter_le hFZ hsepF, Or.inl (trueWeight_separant_of_le (hfac_tw F hFm))⟩
        · have hFg := irred_toGen_of_irred_row4 (hfacs_sp F hFm).1 (hfacs_sp F hFm).2.1
          have hnk28 : ¬ IsKeptFactor B_24K28 (toGen F) := fun hk28 => by
            obtain ⟨hp, hk60⟩ := isPers24B_of_kept_24K28 B_24K28 B_24K60 h28_box h28_sym h28_need h28_sh
              h60_sh h60_same_U h60_same_max hFg ht1 hk28
            exact hnoT1 F hF_to ht1 hp hk60 hFZ
          have hsp := hcut28 F ⟨hFl, ht1, hnk28⟩
          have hr22 : r28 F ∈ Finset.Icc (B_24K22_76.shift + 1) B_24K22_76.maxOrder := by
            rw [h22_sh, h22_same_max]; have := Finset.mem_Icc.mp hsp.1; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          have hk6 : k28 F + 6 ≤ r28 F - B_24K22_76.shift := by
            have := (Finset.mem_Icc.mp hsp.1).1; have := hsp.2.1; omega
          have hpow3 := mem_pow3_of_pow_mul_mem_U_of_kept hZp hZht hk22 (hfacs_sp F hFm).1.ne_zero
            hsp.2.2.1 hsepF hr22 hk6 (by rw [h22_same_U]; exact hsp.2.2.2.2.2.2)
          have hQ28Z : toGeneric (Q28 F) ∈ ZP := by
            have h1 : toGen (Q28 F) ∈ ZP.comap genToGeo := Ideal.pow_le_self (by decide) hpow3
            rwa [← genToGeo_toGen]
          exact ⟨(F, Q28 F), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨F,
            Finset.mem_filter.mpr ⟨hF_to, ht1, hnk28⟩, rfl⟩), hinter_le hFZ hQ28Z, Or.inr hpow3⟩

/-! ### Section 3: Main Ancillary Descent Bound (`ancillary_bound_76`, `≤ 1,238.000 T`) -/

theorem ancillary_bound_76 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s)
    (hhits : ∀ γ ∈ Γ, ∃ H : Finset I, agreement6976 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j)
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6976_2350)
    (E : Narrow6980.FatEquations)
    (hE : ∀ γ ∈ Γ, atJet E.common (extend (s γ)) = 0 ∨ OrderAt E.residual (extend (s γ)) 13063) :
    ∃ (Γ_anc : Finset K) (T1 : List GenJets) (Γ₁ : GenJets → Finset K)
      (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K)
      (V : ℕ → Submodule GenericField GenJets),
      Γ_anc.card ≤ 3024000000000000 ∧
      Γ ⊆ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂ ∧
      (∀ F ∈ T1, Irreducible F) ∧
      T1.Pairwise (fun F₁ F₂ => ¬ Associated F₁ F₂) ∧
      (∀ F ∈ T1, let sh := shape4 F;
        1 ≤ sh.t ∧ sh.t ≤ 3 ∧ 3 * sh.t ≤ sh.j ∧ sh.j ≤ 10 ∧ 1 ≤ sh.b ∧ sh.b ≤ maxPersistentB24B sh.j) ∧
      (∀ F ∈ T1,
        (Γ₁ F).card ≤ capW8000 (linWeight 1 5 9 (shape4 F)) * CAP_UNIT ∨
          ∃ kf : Fin 9, (Γ₁ F).card ≤ totalPrice78 kf (shape4 F).b (shape4 F).j (shape4 F).t) ∧
      ∃ (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP)),
        (∀ ZP ∈ T2, 2 ≤ (Γ₂ ZP).card) ∧
        (∀ F ∈ T1, ∀ ZP ∈ T2, F ∉ ZP.comap genToGeo) ∧
        (T2 : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
        (∀ R_row : Row 4, Irreducible R_row →
          isPersPR714Shape2b (shape R_row).b (shape R_row).j (shape R_row).t = true →
          capW8000 (linWeight 1 5 9 (shape R_row)) * CAP_UNIT <
            ∑ ZP ∈ T2.filter (fun ZP => toGen R_row ∈ ZP.comap genToGeo), (Γ₂ ZP).card →
          (∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ 538956000) ∧
            ∀ ZP ∈ T2, toGen R_row ∈ ZP.comap genToGeo →
              ∀ γ ∈ Γ₂ ZP, K1_13.OnFactor R_row (extend (s γ))) ∧
        (∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ jetSubmodule24000 GenericField) ∧
        (∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), ∀ F ∈ T1, ∀ f ∈ V r, F ^ (r - 18) ∣ f) ∧
        (∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
          (fun ZP hZP => by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r) ∧
        (NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
          Module.finrank GenericField ↥(V r)) := by
  classical
  -- Helper: column-to-box bounds for `PR`, `8K`, `24K`
  have hcolsPR : ∀ e ∈ ExpandedColumns6970.jetColumns,
      e.sum (fun _ a => a) ≤ 4024 ∧ e.sum (fun i a => i.val * a) ≤ 1679 ∧ e 3 ≤ 500 := by
    intro e he
    have hm := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp he
    have h1 : e.sum (fun _ a => a) = e.weight K1_13_2_2.gradeWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.gradeWeight]
    have h2 : e.sum (fun i a => i.val * a) = e.weight K1_13_2_2.oldWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.oldWeight, mul_comm]
    exact ⟨h1 ▸ hm.1, h2 ▸ hm.2.1, hm.2.2.1⟩
  have hcols8K : ∀ e ∈ jetColumns8000, e.sum (fun _ a => a) ≤ 10667 ∧ e.sum (fun i a => i.val * a) ≤ 4667 ∧ e 3 ≤ 1390 := by
    intro e he
    have hm := Koala6978.Jet4.Row4Bank8000.jetExponents8000_finite.mem_toFinset.mp he
    have h1 : e.sum (fun _ a => a) = e.weight K1_13_2_2.gradeWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.gradeWeight]
    have h2 : e.sum (fun i a => i.val * a) = e.weight K1_13_2_2.oldWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.oldWeight, mul_comm]
    exact ⟨h1 ▸ hm.1, h2 ▸ hm.2.1, hm.2.2.1⟩
  have hcols24K : ∀ e ∈ jetColumns24000, e.sum (fun _ a => a) ≤ 32160 ∧ e.sum (fun i a => i.val * a) ≤ 13920 ∧ e 3 ≤ 4320 := by
    intro e he
    have hm := Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp he
    have h1 : e.sum (fun _ a => a) = e.weight K1_13_2_2.gradeWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.gradeWeight]
    have h2 : e.sum (fun i a => i.val * a) = e.weight K1_13_2_2.oldWeight := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp [K1_13_2_2.oldWeight, mul_comm]
    exact ⟨h1 ▸ hm.1, h2 ▸ hm.2.1, hm.2.2.1⟩
  -- Step 1: Instantiate all 4 primary banks (`230`, `PR`, `8K`, `24K@6976`)!
  let B_230 : Bank4Data Γ s := bank230_77 hm 0 (by decide)
  have h230_gen := generic_basis_layers_77 hm 230 (by decide) primaryBox230 B_230.cols
    sourceRank230 maxOrder230 layerNeed230 (by decide) (by decide) (row4_230_primary_rank_77 w)
  let d230 := h230_gen.choose
  let rg230 := h230_gen.choose_spec.choose
  have hspec230 := h230_gen.choose_spec.choose_spec
  have hex_r230 : ∃ r ∈ Finset.Icc 1 maxOrder230, 0 < d230 r := by
    by_contra hno; push Not at hno
    have h0 : ∑ r ∈ Finset.Icc 1 maxOrder230, d230 r = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
    have hpos : 0 < layerNeed230 := by decide
    have hge : layerNeed230 ≤ ∑ r ∈ Finset.Icc 1 maxOrder230, d230 r := hspec230.1
    omega
  obtain ⟨r230, hr230, hdr230⟩ := hex_r230
  let Q_230 : Row 4 := rg230 r230 ⟨0, hdr230⟩
  have hQ230_ne0 : Q_230 ≠ 0 := fun h0 =>
    (hspec230.2.2 r230 hr230).1.ne_zero ⟨0, hdr230⟩ (by change toGen Q_230 = 0; rw [h0, map_zero])
  have hQ230_bank := (hspec230.2.2 r230 hr230).2.1 ⟨0, hdr230⟩
  have hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩ := hQ230_bank.1
  have hQ230_xdeg : ∀ m ∈ Q_230.support, (Q_230.coeff m).natDegree ≤ 41393099 := fun m hm_s => by
    have h1 := (Nat.le_add_right _ _).trans (hQ230_bank.2.1 m hm_s)
    exact h1.trans ((Nat.sub_le _ _).trans (by decide))
  have hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0 := fun γ hγ =>
    atJet_eq_zero_of_orderAt_5d ((hspec230.2.2 r230 hr230).2.2 ⟨0, hdr230⟩ γ hγ) (Finset.mem_Icc.mp hr230).1
  -- PR bank + `Q_PR41`
  obtain ⟨dPR, rgPR_raw, hsumPR, hdPR_le, hrestPR⟩ := pr714_basis_layers_77 hm
  let B_PR0 : Bank4Data Γ s := bankOfGenBasis 3000 ExpandedPrimary6970.primaryBox (by decide)
    ExpandedColumns6970.jetColumns hcolsPR 11670 427286700047 pr714LayerNeed77 0 (by decide)
    dPR rgPR_raw hsumPR hdPR_le hrestPR
  obtain ⟨Q_PR41, hQPR0, hQPRbox, _, hQPR_tw, hQPRord⟩ := exists_pr40_row hm
  -- `8K` banks (`sh = 0, 25, 55`)
  obtain ⟨d8, rg8_raw, hsum8, hd8_le, hrest8⟩ := row4_8000_basis_layers_77 hm
  let mkB8 (sh : ℕ) (hsh : sh < maxOrder8000) : Bank4Data Γ s :=
    bankOfGenBasis 8000 primaryBox8000 (by decide) jetColumns8000 hcols8K maxOrder8000 symCount8000
      layerNeed8000 sh hsh d8 rg8_raw hsum8 hd8_le hrest8
  let B_8K0 := mkB8 0 (by decide)
  let B_8K30 := mkB8 25 (by decide)
  let B_8K60 := mkB8 55 (by decide)
  -- `24K@6976` banks (`sh = 0, 1, 7, 15, 55, 200`), extended cleanly to `maxOrder24000 = 93354`!
  obtain ⟨d24_0, U24_0, r₀, Q_24K, rg24_0, hsum24_0, hd24_0, ⟨hr₀_366, hr₀_le, hQ24K_ne, hQ24K_bank, hQ24K_mem⟩,
    hspan24_0, hrg24_0, hU24_0⟩ := row4_24000_generic_layers_76_2350_tw hhits hdeg
  let d24 (r : ℕ) : ℕ := if r ≤ maxOrder24000_6976 then d24_0 r else 0
  let U24 (r : ℕ) : Submodule GenericField GenJets := if r ≤ maxOrder24000_6976 then U24_0 r else ⊥
  have hmax24_le : maxOrder24000_6976 ≤ maxOrder24000 := by decide
  have hsum24 : layerNeed24000_6976 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d24 r := by
    refine hsum24_0.trans ?_
    have hsub_icc : Finset.Icc 1 maxOrder24000_6976 ⊆ Finset.Icc 1 maxOrder24000 :=
      Finset.Icc_subset_Icc_right hmax24_le
    calc ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d24_0 r
        = ∑ r ∈ Finset.Icc 1 maxOrder24000_6976, d24 r :=
            Finset.sum_congr rfl fun r hr => by dsimp only [d24]; rw [ite_eq_left (Finset.mem_Icc.mp hr).2]
      _ ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d24 r := Finset.sum_le_sum_of_subset hsub_icc
  have hd24_le : ∀ r, d24 r ≤ symCount24000 := fun r => by
    dsimp only [d24]; split_ifs; exact hd24_0 r; exact Nat.zero_le _
  let mkB24 (sh : ℕ) (hsh : sh < maxOrder24000) : Bank4Data Γ s :=
    { box := primaryBox24000, box_ch := by decide, cols := jetColumns24000,
      maxOrder := maxOrder24000, symCount := symCount24000, layerNeed := layerNeed24000_6976,
      shift := sh, hshift_lt := hsh, d := d24, U := U24, hcols_box := hcols24K,
      hsum := hsum24, hd_le := hd24_le,
      hfin := fun r hr => by
        dsimp only [d24, U24]; by_cases h : r ≤ maxOrder24000_6976
        · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_left h)).trans ?_
          rw [ite_eq_left h]
          exact (hU24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)).1
        · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_right h)).trans ?_
          rw [ite_eq_right h]
          exact finrank_bot GenericField GenJets
      hsupp := fun r hr P hP => by
        dsimp only [U24] at hP; by_cases h : r ≤ maxOrder24000_6976
        · rw [ite_eq_left h] at hP
          exact (hU24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)).2.1 P hP
        · rw [ite_eq_right h] at hP
          have hP0 : P = 0 := by simpa using hP
          rw [hP0, MvPolynomial.support_zero]; exact Finset.empty_subset _
      hclear := fun r hr P hP hP0 => by
        dsimp only [U24] at hP; by_cases h : r ≤ maxOrder24000_6976
        · rw [ite_eq_left h] at hP
          exact (hU24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)).2.2 P hP hP0
        · rw [ite_eq_right h] at hP
          exact absurd (by simpa using hP : P = 0) hP0 }
  let B_24K0 := mkB24 0 (by decide)
  let B_24K1 := mkB24 1 (by decide)
  let B_24K22_76 := mkB24 7 (by decide)
  let B_24K28 := mkB24 15 (by decide)
  let B_24K60 := mkB24 19 (by decide)
  let B_24K200 := mkB24 200 (by decide)
  let rg24 : ∀ r ∈ Finset.Icc 1 maxOrder24000, Fin (d24 r) → Row 4 := fun r hr i =>
    if h : r ≤ maxOrder24000_6976 then
      rg24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩) (i.cast (by dsimp only [d24]; rw [ite_eq_left h]))
    else (by exfalso; have := i.isLt; have h0 : d24 r = 0 := (by dsimp only [d24]; rw [ite_eq_right h]); omega)
  have hspan24 : ∀ r (hr : r ∈ Finset.Icc 1 maxOrder24000),
      Submodule.span GenericField (Set.range fun i => toGen (rg24 r hr i)) = U24 r := fun r hr => by
    by_cases h : r ≤ maxOrder24000_6976
    · have hdeq : d24 r = d24_0 r := by dsimp only [d24]; rw [ite_eq_left h]
      have hrg_eq : Set.range (fun i : Fin (d24 r) => toGen (rg24 r hr i)) =
          Set.range (fun j : Fin (d24_0 r) => toGen (rg24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩) j)) := by
        ext x; constructor
        · rintro ⟨i, rfl⟩; refine ⟨i.cast hdeq, ?_⟩
          dsimp only [rg24]; rw [dite_eq_left h]
        · rintro ⟨j, rfl⟩; refine ⟨j.cast hdeq.symm, ?_⟩
          dsimp only [rg24]; rw [dite_eq_left h]; simp
      rw [hrg_eq]; dsimp only [U24]; rw [ite_eq_left h]
      exact hspan24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)
    · have hd0 : d24 r = 0 := by dsimp only [d24]; rw [ite_eq_right h]
      have hemp : Set.range (fun i : Fin (d24 r) => toGen (rg24 r hr i)) = ∅ := by
        ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i; have := i.isLt; omega
      rw [hemp, Submodule.span_empty]; dsimp only [U24]; rw [ite_eq_right h]
  have hrg24_props : ∀ r (hr : r ∈ Finset.Icc 1 maxOrder24000) (i : Fin (d24 r)),
      rg24 r hr i ≠ 0 ∧ InBox (shape (rg24 r hr i)) primaryBox24000 ∧
      K1_13.TrueWeightLE (rg24 r hr i) 5000000000 ∧ ∀ γ ∈ Γ, OrderAt (rg24 r hr i) (extend (s γ)) r := fun r hr i => by
    have h : r ≤ maxOrder24000_6976 := by
      by_contra h'; have := i.isLt; have h0 : d24 r = 0 := (by dsimp only [d24]; rw [ite_eq_right h']); omega
    dsimp only [rg24]; rw [dite_eq_left h]
    exact hrg24_0 r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩) _
  -- Step 2: Shifted filtration `V r := U24 (r + 1)` & `Γ_lead` (`≤ 20.000 T`)!
  let d_sh (r : ℕ) : ℕ := d24 (r + 1)
  let V : ℕ → Submodule GenericField GenJets := fun r => U24 (r + 1)
  have hsum_V : NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), d_sh r := by
    have hshift_eq : ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), d24 (r + 1) =
        ∑ k ∈ Finset.Icc 2 maxOrder24000, d24 k := by
      have hmax : maxOrder24000 = 93354 := rfl
      refine Finset.sum_nbij (· + 1) (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ _ _ _ h => Nat.succ.inj h) (fun k hk => ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk; exact Nat.sub_add_cancel (by omega)⟩) (fun _ _ => rfl)
    have hsplit : ∑ k ∈ Finset.Icc 1 maxOrder24000, d24 k = d24 1 + ∑ k ∈ Finset.Icc 2 maxOrder24000, d24 k := by
      have hu : Finset.Icc 1 maxOrder24000 = insert 1 (Finset.Icc 2 maxOrder24000) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp)]
    have hd1 : d24 1 ≤ symCount24000 := hd24_le 1
    have hneed_eq : NEED_SHIFT1_6976 = layerNeed24000_6976 - symCount24000 := rfl
    change NEED_SHIFT1_6976 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), d24 (r + 1)
    rw [hshift_eq, hneed_eq]; omega
  have hsum_dsh : layerNeed24000 - symCount24000 ≤ ∑ r ∈ Finset.Icc 1 maxOrder24000, d_sh r := by
    have hsub : Finset.Icc 1 (maxOrder24000 - 1) ⊆ Finset.Icc 1 maxOrder24000 :=
      Finset.Icc_subset_Icc_right (Nat.sub_le _ _)
    have hlt : layerNeed24000 - symCount24000 ≤ NEED_SHIFT1_6976 := le_rfl
    exact hlt.trans (hsum_V.trans (Finset.sum_le_sum_of_subset hsub))
  have hV_dim : ∀ r ∈ Finset.Icc 1 maxOrder24000, Module.finrank GenericField (V r) = d_sh r := fun r hr => by
    dsimp only [V, d_sh, U24, d24]; by_cases h : r + 1 ≤ maxOrder24000_6976
    · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_left h)).trans ?_
      rw [ite_eq_left h]
      exact (hU24_0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)).1
    · refine (congrArg (fun S : Submodule GenericField GenJets => Module.finrank GenericField ↥S) (ite_eq_right h)).trans ?_
      rw [ite_eq_right h]
      exact finrank_bot GenericField GenJets
  have hV_supp : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r, P.support ⊆ jetColumns24000 := fun r hr P hP => by
    dsimp only [V, U24] at hP; by_cases h : r + 1 ≤ maxOrder24000_6976
    · rw [ite_eq_left h] at hP
      exact (hU24_0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)).2.1 P hP
    · rw [ite_eq_right h] at hP
      have hP0 : P = 0 := by simpa using hP
      rw [hP0, MvPolynomial.support_zero]; exact Finset.empty_subset _
  have hV_clear : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r, P ≠ 0 →
      ∃ Q : Row 4, ∃ c : Polynomial Geom, c ≠ 0 ∧
        toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P := fun r hr P hP hP0 => by
    dsimp only [V, U24] at hP; by_cases h : r + 1 ≤ maxOrder24000_6976
    · rw [ite_eq_left h] at hP
      obtain ⟨Q, _, _, ⟨c, hc0, hc⟩, _⟩ := (hU24_0 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)).2.2 P hP hP0
      exact ⟨Q, c, hc0, hc⟩
    · rw [ite_eq_right h] at hP
      exact absurd (by simpa using hP : P = 0) hP0
  have hQ24K_V : toGen Q_24K ∈ V (r₀ - 1) := by
    dsimp only [V, U24]; rw [show r₀ - 1 + 1 = r₀ by omega, ite_eq_left hr₀_le]; exact hQ24K_mem
  obtain ⟨Γ_lead, hlead_sub, hlead_card, hlead_spec⟩ := gamma_lead_24k_bound_77 hm d_sh V (r₀ - 1) Q_24K
    hsum_dsh (fun r => hd24_le (r + 1)) hV_dim hV_supp hV_clear (by omega) (by omega)
    hQ24K_ne hQ24K_bank hQ24K_V
  -- Step 3: Extract complete kept factor lists for `B_230`, `B_PR0`, `B_8K60`, `B_8K30`, `B_24K60`!
  obtain ⟨All_230, h230_sp, h230_pw, h230_cov⟩ := extract_kept_factors B_230 (by change 0 * symCount230 < layerNeed230; norm_num)
  obtain ⟨All_PR0, hPR0_sp, hPR0_pw, hPR0_cov⟩ := extract_kept_factors B_PR0 (by change 0 * 427286700047 < pr714LayerNeed77; norm_num [pr714LayerNeed77])
  obtain ⟨All_8K60, h8K60_sp, h8K60_pw, h8K60_cov⟩ := extract_kept_factors B_8K60 (by change 55 * symCount8000 < layerNeed8000; norm_num)
  obtain ⟨All_8K30, h8K30_sp, h8K30_pw, h8K30_cov⟩ := extract_kept_factors B_8K30 (by change 25 * symCount8000 < layerNeed8000; norm_num)
  obtain ⟨All_24K60, h24K60_sp, h24K60_pw, h24K60_cov⟩ := extract_kept_factors B_24K60 (by change 19 * symCount24000 < layerNeed24000_6976; norm_num)
  -- Partition lists:
  let T1_row : List (Row 4) := All_24K60.filter fun F =>
    decide (isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let PR0_t1_rem : List (Row 4) := All_PR0.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_24K60 (toGen F))
  let PR0_fast : List (Row 4) := PR0_t1_rem.filter fun F => decide (¬ IsKeptFactor B_24K200 (toGen F))
  let K_200 : List (Row 4) := PR0_t1_rem.filter fun F => decide (IsKeptFactor B_24K200 (toGen F))
  let P8k30_t1_rem : List (Row 4) := All_8K30.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_PR0 (toGen F))
  let P8k60_t1_only : List (Row 4) := All_8K60.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_8K30 (toGen F))
  let P8k60_t0 : List (Row 4) := All_8K60.filter fun F => decide ((shape F).t = 0)
  -- Check `W17` totals on `PR0_t1_rem`, `P8k30_t1_rem`, `All_230`, `All_8K30`:
  have hPR0_rem_w17 : (PR0_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 81 :=
    kept_pr0_prod_w17_le B_PR0 rfl rfl rfl rfl PR0_t1_rem
      (fun F hF => (hPR0_sp F (List.mem_of_mem_filter hF)).2.1)
      (hPR0_pw.filter _)
      (fun F hF => (of_decide_eq_true (List.mem_filter.mp hF).2).1)
      (fun F hF => (hPR0_sp F (List.mem_of_mem_filter hF)).2.2.2)
  have hPR0_split : (PR0_fast.map fun F => linWeight 1 7 0 (shape F)).sum +
      (K_200.map fun F => linWeight 1 7 0 (shape F)).sum =
      (PR0_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum := by
    have haux : ∀ l : List (Row 4),
        ((l.filter fun F => decide (¬ IsKeptFactor B_24K200 (toGen F))).map fun F => linWeight 1 7 0 (shape F)).sum +
        ((l.filter fun F => decide (IsKeptFactor B_24K200 (toGen F))).map fun F => linWeight 1 7 0 (shape F)).sum =
        (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        by_cases h : IsKeptFactor B_24K200 (toGen a)
        · simp [h, ← ih]; omega
        · simp [h, ← ih]; omega
    exact haux PR0_t1_rem
  have hP30_rem_w17 : (P8k30_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 102 :=
    kept_p8k30_prod_w17_le B_8K30 rfl rfl rfl rfl P8k30_t1_rem
      (fun F hF => (h8K30_sp F (List.mem_of_mem_filter hF)).2.1)
      (h8K30_pw.filter _)
      (fun F hF => (h8K30_sp F (List.mem_of_mem_filter hF)).2.2.2)
  -- `TrueWeightLE ≤ 2B` for every `F ∈ PR0_t1_rem` (since `F ∣ Q_PR41`!)
  have hPR0_tw : ∀ F ∈ PR0_t1_rem, K1_13.TrueWeightLE F 2000000000 := fun F hF => by
    have hFm := List.mem_of_mem_filter hF
    have hsp := hPR0_sp F hFm
    have ht1 : 1 ≤ (shape F).t := (of_decide_eq_true (List.mem_filter.mp hF).2).1
    -- Pick a layer `r ≥ 1` where `Q_PR_r` exists in `B_PR0.U r` (`rgPR_raw` has `TrueWeightLE ≤ 540M`)!
    have hex_rPR : ∃ r ∈ Finset.Icc 1 11670, 0 < dPR r := by
      by_contra hno; push Not at hno
      have h0 : ∑ r ∈ Finset.Icc 1 11670, dPR r = 0 :=
        Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
      have : 0 < pr714LayerNeed77 := by norm_num [pr714LayerNeed77]
      omega
    obtain ⟨rPR, hrPR, hdPR⟩ := hex_rPR
    let Qp := rgPR_raw rPR ⟨0, hdPR⟩
    have hQp0 : Qp ≠ 0 := fun h0 => (hrestPR rPR hrPR).1.ne_zero ⟨0, hdPR⟩ (by change toGen Qp = 0; rw [h0, map_zero])
    have hQp_tw : K1_13.TrueWeightLE Qp 2000000000 := by
      have h1 := trueWeight_of_genBankRow ((hrestPR rPR hrPR).2.1 ⟨0, hdPR⟩)
      intro m hm_s; exact (h1 m hm_s).trans ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by norm_num [Koala6978.Jet4.Descent.pr714Cutoff77, Koala6978.Jet4.Descent.agreement6977, ExpandedPrimary6970.primaryBox]))
    have hdvd_gen : toGen F ∣ toGen Qp := (dvd_pow_self _ (by change rPR - 0 ≠ 0; have := (Finset.mem_Icc.mp hrPR).1; omega)).trans
      (hsp.2.2.2 rPR hrPR (toGen Qp) (Submodule.subset_span ⟨⟨0, hdPR⟩, rfl⟩))
    exact trueWeight_of_dvd_row4 hQp0 (dvd_row4_of_toGen_dvd hsp.1 ht1 hdvd_gen) hQp_tw
  have hPR0_rem_spec : ∀ F ∈ PR0_t1_rem, Irreducible F ∧ Irreducible (toGen F) ∧ 1 ≤ (shape F).t ∧
      (shape F).b ≤ 80 ∧ (shape F).j ≤ 10 ∧ K1_13.TrueWeightLE F 2000000000 := fun F hF => by
    have hFm := List.mem_of_mem_filter hF
    have hsp := hPR0_sp F hFm
    have ht1 : 1 ≤ (shape F).t := (of_decide_eq_true (List.mem_filter.mp hF).2).1
    have hp := isPers24B_of_kept_PR0 B_PR0 rfl rfl rfl rfl hsp.2.1 ht1 hsp.2.2.2
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hb_le : (shape F).b ≤ 80 := by
      have hw : linWeight 1 7 0 (shape F) ≤ 81 :=
        (List.le_sum_of_mem (List.mem_map_of_mem hF)).trans hPR0_rem_w17
      unfold linWeight at hw; omega
    exact ⟨hsp.1, hsp.2.1, ht1, hb_le, hp.1.2, hPR0_tw F hF⟩
  have hPR0_rem_sum_b : (PR0_t1_rem.map fun F => (shape F).b).sum ≤ 80 := by
    exact list_map_b_le_80_of_w17 PR0_t1_rem (fun F hF => (of_decide_eq_true (List.mem_filter.mp hF).2).1) hPR0_rem_w17
  -- Step 4: Build `BadPairs` & `BadPairs_24` (`GlobalDim2Cont Γ s BadPairs_24 ≤ 4.000 T`)!
  obtain ⟨BadPairs, BadPairs_24, facs, hBP_sub, hfacs_sp, hPR_sep_bp, hBad_ok, hBad24_ok,
    hBP24_card, hfacs_dvd_cov, hfacs_sep, hBP_PR, hBP_univ⟩ :=
    build_BadPairs_24 hm Q_230 hQ230_ne0 hQ230_box hQ230_xdeg
      B_8K60 B_8K30 B_PR0 B_24K22_76 B_24K28 B_24K60
      rfl rfl rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)
      (fun r _ i => rg8_raw r i) (fun _ _ => rfl)
      (fun r hr i => ⟨fun h0 => (hrest8 r hr).1.ne_zero i (by change toGen (rg8_raw r i) = 0; rw [h0, map_zero]),
        ((hrest8 r hr).2.1 i).1,
        fun m hm_s => (trueWeight_of_genBankRow ((hrest8 r hr).2.1 i) m hm_s).trans
          ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by norm_num [Koala6978.Jet4.Row4Bank8000.cutoff8000, Koala6978.Jet4.Descent.agreement6977, primaryBox8000])),
        (hrest8 r hr).2.2 i⟩)
      rfl rfl (fun r _ i => rgPR_raw r i) (fun _ _ => rfl)
      (fun r hr i => ⟨fun h0 => (hrestPR r hr).1.ne_zero i (by change toGen (rgPR_raw r i) = 0; rw [h0, map_zero]),
        ((hrestPR r hr).2.1 i).1,
        fun m hm_s => (trueWeight_of_genBankRow ((hrestPR r hr).2.1 i) m hm_s).trans
          ((Nat.add_le_add_right (Nat.sub_le _ _) _).trans (by norm_num [Koala6978.Jet4.Descent.pr714Cutoff77, Koala6978.Jet4.Descent.agreement6977, ExpandedPrimary6970.primaryBox])),
        (hrestPR r hr).2.2 i⟩)
      rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl
      rg24 hspan24 hrg24_props PR0_t1_rem hPR0_rem_spec hPR0_rem_sum_b
  -- Step 5: Remove `Γ_lead ∪ GlobalDim2Cont Γ s BadPairs_24` → `Γ_clean`!
  let Γ_g2 := GlobalDim2Cont Γ s BadPairs_24
  let Γ_clean := Γ \ (Γ_lead ∪ Γ_g2)
  have hclean_sub : Γ_clean ⊆ Γ := Finset.sdiff_subset
  have hclean_nlead : ∀ γ ∈ Γ_clean, γ ∈ Γ \ Γ_lead := fun γ hγ =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hγ).1, fun h => (Finset.mem_sdiff.mp hγ).2 (Finset.mem_union_left _ h)⟩
  have hclean_ng2_24 : ∀ γ ∈ Γ_clean, γ ∉ GlobalDim2Cont Γ s BadPairs_24 := fun γ hγ h =>
    (Finset.mem_sdiff.mp hγ).2 (Finset.mem_union_right _ h)
  have hclean_ng2 : ∀ γ ∈ Γ_clean, γ ∉ GlobalDim2Cont Γ s BadPairs := fun γ hγ h =>
    hclean_ng2_24 γ hγ (globalDim2Cont_mono hBP_sub h)
  -- Step 6: Peel `T1_row` (`T1 := T1_row.map toGen`) → `Γ₁` + `Γ_after_T1`!
  let T1 : List GenJets := T1_row.map toGen
  let Γ₁_row : Row 4 → Finset K := fun R => Γ_clean.filter fun γ => atJet R (extend (s γ)) = 0
  let Γ₁ : GenJets → Finset K := fun F =>
    if h : ∃ R ∈ T1_row, toGen R = F then Γ₁_row (Classical.choose h) else ∅
  have hT1_row_sp : ∀ R ∈ T1_row, Irreducible R ∧ Irreducible (toGen R) ∧
      isPers24BShape2b (shape R).b (shape R).j (shape R).t = true ∧ IsKeptFactor B_24K60 (toGen R) := fun R hR => by
    have hf := List.mem_filter.mp hR
    have hsp := h24K60_sp R hf.1
    exact ⟨hsp.1, hsp.2.1, of_decide_eq_true hf.2, hsp.2.2.2⟩
  have hT1_pw : T1.Pairwise (fun F₁ F₂ => ¬ Associated F₁ F₂) := List.pairwise_map.mpr (h24K60_pw.filter _)
  have hT1_ub : ∀ F ∈ T1,
      (Γ₁ F).card ≤ capW8000 (linWeight 1 5 9 (shape4 F)) * CAP_UNIT ∨
        ∃ kf : Fin 9, (Γ₁ F).card ≤ totalPrice78 kf (shape4 F).b (shape4 F).j (shape4 F).t := by
    intro F hF
    have hex : ∃ R ∈ T1_row, toGen R = F := List.mem_map.mp hF
    let R := Classical.choose hex
    have hR_sp := Classical.choose_spec hex
    have hΓ1_eq : Γ₁ F = Γ₁_row R := by dsimp only [Γ₁]; rw [dite_eq_left hex]
    rw [hΓ1_eq, ← hR_sp.2, shape4_toGen]
    have hsp := hT1_row_sp R hR_sp.1
    have hp := hsp.2.2.1
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hdvdV : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r,
        (toGen R) ^ (r - needL24K (shape R).b (shape R).j (shape R).t) ∣ P := fun r hr P hP => by
      by_cases hr60 : r + 1 ≤ 19
      · have h67 : 67 ≤ needL24K (shape R).b (shape R).j (shape R).t := by unfold needL24K; split_ifs <;> omega
        have h0 : r - needL24K (shape R).b (shape R).j (shape R).t = 0 := by omega
        rw [h0, pow_zero]; exact one_dvd P
      · by_cases hrmax : r + 1 ≤ maxOrder24000
        · have hr' : r + 1 ∈ Finset.Icc (B_24K60.shift + 1) B_24K60.maxOrder :=
            Finset.mem_Icc.mpr ⟨by change 19 + 1 ≤ r + 1; omega, hrmax⟩
          have hd := hsp.2.2.2 (r + 1) hr' P hP
          have h67 : 67 ≤ needL24K (shape R).b (shape R).j (shape R).t := by unfold needL24K; split_ifs <;> omega
          exact (pow_dvd_pow _ (by change r - needL24K _ _ _ ≤ r + 1 - 19; omega)).trans hd
        · have hbot : V r = ⊥ := by
            dsimp only [V, U24]; rw [ite_eq_right (by omega)]
          have hP0 : P = 0 := by simpa using (hbot ▸ hP : P ∈ (⊥ : Submodule GenericField GenJets))
          rw [hP0]; exact dvd_zero _
    obtain ⟨_, hR_tw, hR_on⟩ := hlead_spec R hsp.1 hsp.2.2.1 hdvdV
    have hsubR : Γ₁_row R ⊆ Γ := (Finset.filter_subset _ _).trans hclean_sub
    exact Or.inr (case2C_tw_totalPrice78 (hm.mono hsubR).to6978 R hsp.1 hp.1.1.1.1 hp.1.1.1.2 hR_tw
      (fun γ hγ => hR_on γ (hclean_nlead γ (Finset.mem_filter.mp hγ).1) (Finset.mem_filter.mp hγ).2)
      E (fun γ hγ => hE γ (hsubR hγ)))
  let Γ_after_T1 := Γ_clean \ T1.toFinset.biUnion Γ₁
  have haT1_sub : Γ_after_T1 ⊆ Γ_clean := Finset.sdiff_subset
  have hnot_T1_aT1 : ∀ γ ∈ Γ_after_T1, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      IsKeptFactor B_24K60 (toGen F) → atJet F (extend (s γ)) ≠ 0 := by
    intro γ hγ F hF hFg ht1 hp hk60 h0
    obtain ⟨R, hR24, hass⟩ := h24K60_cov (toGen F) hFg hk60
    have hsh_eq : shape F = shape R := shape_eq_of_associated_toGen_anc hF.ne_zero (h24K60_sp R hR24).1.ne_zero hass
    have hRT1 : R ∈ T1_row := List.mem_filter.mpr ⟨hR24, decide_eq_true (hsh_eq ▸ hp)⟩
    have htoT1 : toGen R ∈ T1.toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hRT1)
    have hR0 : atJet R (extend (s γ)) = 0 := by
      have h1 : toGeneric F ∈ markIdeal (extend (s γ)) := K1_13_6_1.mem_markIdeal.mpr h0
      obtain ⟨u, hu⟩ := hass
      have h2 : toGeneric R = genToGeo (u : GenJets) * toGeneric F := by
        rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm]
      exact K1_13_6_1.mem_markIdeal.mp (h2 ▸ (markIdeal (extend (s γ))).mul_mem_left _ h1)
    have hγ_in : γ ∈ Γ₁ (toGen R) := by
      have hex : ∃ R' ∈ T1_row, toGen R' = toGen R := ⟨R, hRT1, rfl⟩
      dsimp only [Γ₁]; rw [dite_eq_left hex]
      have hch_eq : Classical.choose hex = R := toGen_injective (Classical.choose_spec hex).2
      rw [hch_eq]; exact Finset.mem_filter.mpr ⟨haT1_sub hγ, hR0⟩
    exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_biUnion.mpr ⟨toGen R, htoT1, hγ_in⟩)
  -- Step 7: Peel `PR0_fast` and `K_200` via `seq_peel_good2b`!
  let scard24 (F : Row 4) : ℕ := (shape F).b * (shape F).b + (shape F).b * 32160
  obtain ⟨Γ_after_pr0, Γ_bad_pr0, S_pr0, Γ₂_pr0, h_apr0_sub, h_bpr0_sub, _, h_apr0_ne,
      hSpr0_card, hbpr0_card, hdisj_pr0, hcov_pr0, hSpr0_sp⟩ :=
    seq_peel_good2b hm B_24K1 PR0_fast Γ_after_T1 (haT1_sub.trans hclean_sub)
      (fun F => 675000000000 * linWeight 1 7 0 (shape F)) scard24
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := hPR0_rem_spec F hFm
        have hnk200 : ¬ IsKeptFactor B_24K200 (toGen F) := of_decide_eq_true (List.mem_filter.mp hF).2
        have hkPR := (hPR0_sp F (List.mem_of_mem_filter hFm)).2.2.2
        obtain ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hcard, hd, hc, hSsp⟩ :=
          g230_dispatch_pr0_good2b hm (hcur.trans (haT1_sub.trans hclean_sub))
            B_PR0 B_24K200 B_24K1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            rg24 hspan24 hrg24_props BadPairs hBad_ok (fun γ hγ => hclean_ng2 γ (haT1_sub (hcur hγ)))
            hsp.1 hsp.2.1 hsp.2.2.2.2.2 (hPR_sep_bp F hFm) hsp.2.2.1 hkPR hnk200 hon
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        refine ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hwl.symm ▸ hcard, hd, hc, fun W hW => ?_⟩
        have hWsp := hSsp W hW
        exact ⟨hWsp.1, hWsp.2.1, isKeptSurface_of_geoKept_univ B_24K1 (by change 32160 ^ 2 < K1.p; decide)
          (by change 1 * symCount24000 < layerNeed24000_6976; norm_num) hWsp.1 hWsp.2.1 hWsp.2.2.1,
          hWsp.2.2.2.1, hWsp.2.2.2.2.1, hWsp.2.2.2.2.2.1, hWsp.2.2.2.2.2.2⟩)
  obtain ⟨Γ_after_PR, Γ_bad_k200, S_k200, Γ₂_k200, h_aPR_sub, h_bk200_sub, _, h_aPR_ne,
      hSk200_card, hbk200_card, hdisj_k200, hcov_k200, hSk200_sp⟩ :=
    seq_peel_good2b hm B_24K1 K_200 Γ_after_pr0 (h_apr0_sub.trans (haT1_sub.trans hclean_sub))
      (fun F => 4600000000000 * linWeight 1 7 0 (shape F)) scard24
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := hPR0_rem_spec F hFm
        have hnk60 : ¬ IsKeptFactor B_24K60 (toGen F) := (of_decide_eq_true (List.mem_filter.mp hFm).2).2
        have hkPR := (hPR0_sp F (List.mem_of_mem_filter hFm)).2.2.2
        obtain ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hcard, hd, hc, hSsp⟩ :=
          g230_dispatch_k200_good2b hm (hcur.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))
            B_PR0 B_24K60 B_24K1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            rg24 hspan24 hrg24_props BadPairs hBad_ok (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (hcur hγ))))
            hsp.1 hsp.2.1 hsp.2.2.2.2.2 (hPR_sep_bp F hFm) hsp.2.2.1 hkPR hnk60 hon
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        refine ⟨Γ_k, S_k, Γ₂_k, hksub, hSc, hwl.symm ▸ hcard, hd, hc, fun W hW => ?_⟩
        have hWsp := hSsp W hW
        exact ⟨hWsp.1, hWsp.2.1, isKeptSurface_of_geoKept_univ B_24K1 (by change 32160 ^ 2 < K1.p; decide)
          (by change 1 * symCount24000 < layerNeed24000_6976; norm_num) hWsp.1 hWsp.2.1 hWsp.2.2.1,
          hWsp.2.2.2.1, hWsp.2.2.2.2.1, hWsp.2.2.2.2.2.1, hWsp.2.2.2.2.2.2⟩)
  -- Helper: `Γ_after_PR` avoids ALL `t ≥ 1` `IsKeptFactor B_PR0` factors!
  have hnot_PR_gen : ∀ γ ∈ Γ_after_PR, ∀ F_gen : GenJets, Irreducible F_gen → 1 ≤ (shape4 F_gen).t →
      IsKeptFactor B_PR0 F_gen → genToGeo F_gen ∉ markIdeal (extend (s γ)) := by
    intro γ hγ F_gen hFg ht1 hkPR hmem
    obtain ⟨F, hFPR, hass⟩ := hPR0_cov F_gen hFg hkPR
    have hFsp := hPR0_sp F hFPR
    have hF_t1 : 1 ≤ (shape F).t := by
      obtain ⟨u, hu⟩ := hass
      have hm := shape4_mul_eq (k := GenericField) hFg.ne_zero u.ne_zero
      rw [hu, shape4_toGen] at hm; omega
    have hF0 : atJet F (extend (s γ)) = 0 := by
      obtain ⟨u, hu⟩ := hass
      have h1 : toGeneric F = genToGeo (u : GenJets) * genToGeo F_gen := by
        rw [← genToGeo_toGen, ← hu, map_mul, mul_comm]
      exact K1_13_6_1.mem_markIdeal.mp (h1 ▸ (markIdeal (extend (s γ))).mul_mem_left _ hmem)
    by_cases hk60 : IsKeptFactor B_24K60 (toGen F)
    · exact hnot_T1_aT1 γ (h_apr0_sub (h_aPR_sub hγ)) F hFsp.1 hFsp.2.1 hF_t1
        (isPers24B_of_kept_PR0 B_PR0 rfl rfl rfl rfl hFsp.2.1 hF_t1 hFsp.2.2.2) hk60 hF0
    · have hFrem : F ∈ PR0_t1_rem := List.mem_filter.mpr ⟨hFPR, decide_eq_true ⟨hF_t1, hk60⟩⟩
      by_cases hk200 : IsKeptFactor B_24K200 (toGen F)
      · exact h_aPR_ne γ hγ F (List.mem_filter.mpr ⟨hFrem, decide_eq_true hk200⟩) hF0
      · exact h_apr0_ne γ (h_aPR_sub hγ) F (List.mem_filter.mpr ⟨hFrem, decide_eq_true hk200⟩) hF0
  have hnot_PR_row : ∀ γ ∈ Γ_after_PR, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0 :=
    fun γ hγ F _ hFg ht1 hk h0 => hnot_PR_gen γ hγ (toGen F) hFg (by rwa [shape4_toGen]) hk
      (by rw [genToGeo_toGen]; exact K1_13_6_1.mem_markIdeal.mpr h0)
  -- Step 8: Peel `P8k30_t1_rem`, `P8k60_t1_only`, `P8k60_t0` via `seq_peel_simple`!
  obtain ⟨Γ_after_30, Γ_bad_p30, Γ_keep_p30, h_a30_sub, h_bp30_sub, h_kp30_sub, hcov_p30, h_a30_ne, hbp30_card, hkp30_spec⟩ :=
    seq_peel_simple (Γ_in := Γ_after_PR) (s := s) P8k30_t1_rem
      (fun γ => ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K22_76 W ∧ W ≤ markIdeal (extend (s γ)))
      (fun F => 1700000000000 * linWeight 1 7 0 (shape F))
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := h8K30_sp F hFm
        have hfc := of_decide_eq_true (List.mem_filter.mp hF).2
        obtain ⟨Γ_k, S_k, hksub, hcard, hSsp, hcovk⟩ := g230_dispatch_p30_to22 hm
          (hcur.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))
          B_PR0 B_8K30 B_24K22_76 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hsp.1 hsp.2.1 hfc.1 hsp.2.2.2 hfc.2 hon
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        refine ⟨Γ_k, hksub, hwl.symm ▸ hcard, fun γ hγ => ?_⟩
        obtain ⟨W, hW, hWle⟩ := hcovk γ hγ
        have hWs := hSsp W hW
        exact ⟨W, hWs.1, hWs.2.1, isKeptSurface_of_geoKept_univ B_24K22_76 (by change 32160 ^ 2 < K1.p; decide)
          (by change 7 * symCount24000 < layerNeed24000_6976; norm_num) hWs.1 hWs.2.1 hWs.2.2, hWle⟩)
  obtain ⟨Γ_after_60t1, Γ_bad_p60t1, Γ_keep_p60t1, h_a60t1_sub, h_bp60t1_sub, h_kp60t1_sub, hcov_p60t1,
      h_a60t1_ne, hbp60t1_card, hkp60t1_spec⟩ :=
    seq_peel_simple (Γ_in := Γ_after_30) (s := s) P8k60_t1_only
      (fun γ => ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)))
      (fun F => 248000000000 * linWeight 1 7 0 (shape F))
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := h8K60_sp F hFm
        have hfc := of_decide_eq_true (List.mem_filter.mp hF).2
        by_cases hkPR : IsKeptFactor B_PR0 (toGen F)
        · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
            hnot_PR_row γ (h_a30_sub (hcur hγ)) F hsp.1 hsp.2.1 hfc.1 hkPR (hon γ hγ)
          refine ⟨∅, Finset.empty_subset _, by simp [hemp], fun _ h => absurd h (Finset.notMem_empty _)⟩
        · obtain ⟨Γ_k, S_k, hksub, hcard, hSsp, hcovk⟩ := g230_dispatch_p8k60 hm
            (hcur.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))))
            B_PR0 B_8K60 B_8K30 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hsp.1 hsp.2.1 hfc.1 hsp.2.2.2 hkPR hon
          have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
          refine ⟨Γ_k, hksub, hcard.trans (by rw [hwl]; exact Nat.mul_le_mul_right _ (by decide)), fun γ hγ => ?_⟩
          obtain ⟨W, hW, hWle⟩ := hcovk γ hγ
          have hWs := hSsp W hW
          exact ⟨W, hWs.1, hWs.2.1, isKeptSurface_of_geoKept_univ B_8K30 (by change 10667 ^ 2 < K1.p; decide)
            (by change 25 * symCount8000 < layerNeed8000; norm_num) hWs.1 hWs.2.1 hWs.2.2, hWle⟩)
  obtain ⟨Γ_after_peel, Γ_bad_p60t0, Γ_keep_p60t0, h_apeel_sub, h_bp60t0_sub, h_kp60t0_sub, hcov_p60t0,
      h_apeel_ne, hbp60t0_card, hkp60t0_spec⟩ :=
    seq_peel_simple (Γ_in := Γ_after_60t1) (s := s) P8k60_t0
      (fun γ => ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ)))
      (fun F => 248000000000 * linWeight 1 7 0 (shape F))
      (fun F hF Γ_cur hcur hon => by
        have hFm := List.mem_of_mem_filter hF
        have hsp := h8K60_sp F hFm
        have ht0 : (shape F).t = 0 := of_decide_eq_true (List.mem_filter.mp hF).2
        have hcur_Γ : Γ_cur ⊆ Γ := hcur.trans (h_a60t1_sub.trans (h_a30_sub.trans
          (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))))
        have hw146 : linWeight 1 7 0 (shape F) ≤ 156 := by
          have h1 := (kept_p8k60_factor_shape B_8K60 rfl rfl rfl rfl hsp.2.1.ne_zero
            (by rw [shape4_toGen]; exact hsp.2.2.1) hsp.2.2.2).1
          rwa [shape4_toGen] at h1
        have hwl : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
        have hFb_le : (shape F).b ≤ 156 := by rw [hwl] at hw146; omega
        have hFj_le : (shape F).j ≤ 22 := by rw [hwl] at hw146; omega
        by_cases hd2 : F.degreeOf 2 = 0
        · have h30 := row2_factor_bound_77 hm hcur_Γ hsp.1 hsp.2.1 ht0 hd2 (by rw [hwl] at hw146; omega) hon
          refine ⟨∅, Finset.empty_subset _, ?_, fun _ h => absurd h (Finset.notMem_empty _)⟩
          rw [Finset.sdiff_empty]
          exact h30.trans (by rw [hwl]; exact Nat.mul_le_mul_right _ (by decide))
        · obtain ⟨Γ_k, hksub, hcard, hcovk⟩ := row3_R1_bound_77 hm hcur_Γ B_8K30 rfl rfl rfl
            hsp.1 hsp.2.1 ht0 (by omega) (by rw [hwl] at hw146; omega) hon
          refine ⟨Γ_k, hksub, hcard.trans (by rw [hwl]; exact Nat.mul_le_mul_right _ (by decide)), fun γ hγ => ?_⟩
          obtain ⟨W, hW1, hW2, hW3, hWle⟩ := hcovk γ hγ
          exact ⟨W, hW1, hW2, isKeptSurface_of_geoKept_univ B_8K30 (by change 10667 ^ 2 < K1.p; decide)
            (by change 25 * symCount8000 < layerNeed8000; norm_num) hW1 hW2 hW3, hWle⟩)
  -- Helper: `Γ_after_30` avoids ALL `t ≥ 1` `IsKeptFactor B_8K30` factors; `Γ_after_peel` avoids ALL `IsKeptFactor B_8K60` factors!
  have hnot_30_a30 : ∀ γ ∈ Γ_after_30, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → atJet F (extend (s γ)) ≠ 0 := by
    intro γ hγ F hF hFg ht1 hk30 h0
    by_cases hkPR : IsKeptFactor B_PR0 (toGen F)
    · exact hnot_PR_row γ (h_a30_sub hγ) F hF hFg ht1 hkPR h0
    · obtain ⟨G, hG30, hass⟩ := h8K30_cov (toGen F) hFg hk30
      have hG_t1 : 1 ≤ (shape G).t := by
        obtain ⟨u, hu⟩ := hass
        have hm := shape4_mul_eq (k := GenericField) hFg.ne_zero u.ne_zero
        rw [hu, shape4_toGen, shape4_toGen] at hm; omega
      have hG_nkPR : ¬ IsKeptFactor B_PR0 (toGen G) := fun hk => hkPR fun r hr P hP =>
        (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
      have hG0 : atJet G (extend (s γ)) = 0 := by
        obtain ⟨u, hu⟩ := hass
        have h1 : toGeneric G = genToGeo (u : GenJets) * toGeneric F := by
          rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul, mul_comm]
        exact K1_13_6_1.mem_markIdeal.mp (h1 ▸ (markIdeal (extend (s γ))).mul_mem_left _ (K1_13_6_1.mem_markIdeal.mpr h0))
      exact h_a30_ne γ hγ G (List.mem_filter.mpr ⟨hG30, decide_eq_true ⟨hG_t1, hG_nkPR⟩⟩) hG0
  have hnot_60_apeel : ∀ F_gen : GenJets, Irreducible F_gen → IsKeptFactor B_8K60 F_gen →
      ∀ γ ∈ Γ_after_peel, genToGeo F_gen ∉ markIdeal (extend (s γ)) := by
    intro F_gen hFg hk60 γ hγ hmem
    obtain ⟨G, hG60, hass⟩ := h8K60_cov F_gen hFg hk60
    have hGsp := h8K60_sp G hG60
    have hG0 : atJet G (extend (s γ)) = 0 := by
      obtain ⟨u, hu⟩ := hass
      have h1 : toGeneric G = genToGeo (u : GenJets) * genToGeo F_gen := by
        rw [← genToGeo_toGen, ← hu, map_mul, mul_comm]
      exact K1_13_6_1.mem_markIdeal.mp (h1 ▸ (markIdeal (extend (s γ))).mul_mem_left _ hmem)
    by_cases ht0 : (shape G).t = 0
    · exact h_apeel_ne γ hγ G (List.mem_filter.mpr ⟨hG60, decide_eq_true ht0⟩) hG0
    · have ht1 : 1 ≤ (shape G).t := by omega
      by_cases hk30 : IsKeptFactor B_8K30 (toGen G)
      · exact hnot_30_a30 γ (h_a60t1_sub (h_apeel_sub hγ)) G hGsp.1 hGsp.2.1 ht1 hk30 hG0
      · exact h_a60t1_ne γ (h_apeel_sub hγ) G (List.mem_filter.mpr ⟨hG60, decide_eq_true ⟨ht1, hk30⟩⟩) hG0
  -- Step 9: Build `G230` & `P8k30` Finset partitions for `Anchor66`, `R1`, `R2`, `R3`!
  let G230_t1 : List (Row 4) := All_230.filter fun F => decide (1 ≤ (shape F).t)
  let G230_p : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)).toFinset
  let G230_np : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)).toFinset
  let P60_G230 : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (IsKeptFactor B_8K60 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F))).toFinset
  let G230_p_30 : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (IsKeptFactor B_8K30 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)).toFinset
  let P30_G230_np : Finset (Row 4) := (G230_t1.filter fun F =>
    decide (IsKeptFactor B_8K30 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)).toFinset
  let P30_nonG230_l : List (Row 4) := All_8K30.filter fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_230 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let P30_nonG230 : Finset (Row 4) := P30_nonG230_l.toFinset
  have hsh_eq_ass_anc : ∀ {A B : Row 4}, A ≠ 0 → B ≠ 0 → Associated (toGen A) (toGen B) → shape A = shape B :=
    fun hA0 hB0 hass => shape_eq_of_associated_toGen_anc hA0 hB0 hass
  have hkept_ass_anc : ∀ {B : Bank4Data Γ s} {A C : Row 4}, Associated (toGen A) (toGen C) →
      IsKeptFactor B (toGen A) → IsKeptFactor B (toGen C) := fun hass hk r hr P hP =>
    (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (hk r hr P hP)
  -- Step 10: Split `Γ_after_peel` into `Γ_anc66` + `Γ_60`, then `Γ_R1` + `Γ_30`, then `Γ_R2` + `Γ_24K22`!
  let Γ_anc66 := Γ_after_peel.filter fun γ =>
    ¬ ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height ≤ 2 ∧ IsGeoKeptSurface B_8K60 ZP ∧ ZP ≤ markIdeal (extend (s γ))
  let Γ_60 := Γ_after_peel \ Γ_anc66
  have hanc66_sub_Γ : Γ_anc66 ⊆ Γ := (Finset.filter_subset _ _).trans (h_apeel_sub.trans
    (h_a60t1_sub.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))))
  have hanc66_card : Γ_anc66.card ≤ 110000000000000 +
      45000000000 * (∑ G ∈ G230_p, linWeight 1 7 0 (shape G)) +
      180000000000 * (∑ G ∈ G230_np, linWeight 1 7 0 (shape G)) := by
    have h := anchor66_bound_76 hm hanc66_sub_Γ B_230 B_PR0 B_8K60 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      Q_PR41 hQPR0 hQPRbox hQPRord G230_p G230_np
      (pairwise_not_assoc_forall ((h230_pw.filter _).filter _))
      (pairwise_not_assoc_forall ((h230_pw.filter _).filter _))
      (fun G hG => by
        have hf1 := List.mem_filter.mp (List.mem_toFinset.mp hG)
        have hf2 := List.mem_filter.mp hf1.1
        have hsp := h230_sp G hf2.1
        exact ⟨hsp.1, hsp.2.1, of_decide_eq_true hf2.2, of_decide_eq_true hf1.2⟩)
      (fun G hG => by
        have hf1 := List.mem_filter.mp (List.mem_toFinset.mp hG)
        have hf2 := List.mem_filter.mp hf1.1
        have hsp := h230_sp G hf2.1
        exact ⟨hsp.1, hsp.2.1, of_decide_eq_true hf2.2, of_decide_eq_true hf1.2, hsp.2.2.2⟩)
      (fun F hF hFg ht1 hk230 => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        have hGt1 : G ∈ G230_t1 := List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩
        cases hp : isPers24BShape2b (shape G).b (shape G).j (shape G).t
        · exact Or.inr ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hGt1, decide_eq_true hp⟩), hass⟩
        · exact Or.inl ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hGt1, decide_eq_true hp⟩), hass⟩)
      (fun F_gen hFg hk60 γ hγ => hnot_60_apeel F_gen hFg hk60 γ (Finset.filter_subset _ _ hγ))
      (fun F_gen hFg ht1 hkPR γ hγ => hnot_PR_gen γ (h_a30_sub (h_a60t1_sub (h_apeel_sub (Finset.filter_subset _ _ hγ)))) F_gen hFg ht1 hkPR)
      (fun ZP hZp hZht hgeo γ hγ hle => (Finset.mem_filter.mp hγ).2 ⟨ZP, hZp, hZht, hgeo, hle⟩)
    simpa only [linWeight, one_mul, zero_mul, add_zero] using h
  -- `R1`: split `Γ_60` into `Γ_R1` + `Γ_30_from60`!
  let Γ_R1 := Γ_60.filter fun γ =>
    ¬ ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_8K30 W ∧ W ≤ markIdeal (extend (s γ))
  let Γ_30_from60 := Γ_60 \ Γ_R1
  have hR1_sub_apeel : Γ_R1 ⊆ Γ_after_peel := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hR1_sub_Γ : Γ_R1 ⊆ Γ := hR1_sub_apeel.trans (h_apeel_sub.trans
    (h_a60t1_sub.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))))
  have hR1_ZP : ∀ γ ∈ Γ_R1, ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height = 2 ∧
      IsKeptSurface B_8K60 ZP ∧ ¬ IsKeptSurface B_8K30 ZP ∧ ZP ≤ markIdeal (extend (s γ)) := by
    intro γ hγ
    have h60 := Finset.mem_sdiff.mp (Finset.filter_subset _ _ hγ)
    have hex : ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height ≤ 2 ∧ IsGeoKeptSurface B_8K60 ZP ∧ ZP ≤ markIdeal (extend (s γ)) := by
      by_contra hno; exact h60.2 (Finset.mem_filter.mpr ⟨h60.1, hno⟩)
    obtain ⟨ZP, hZp, hZht, hgeo, hZle⟩ := hex
    have hex_r60 : ∃ r₀ ∈ Finset.Icc (B_8K60.shift + 1) B_8K60.maxOrder, 0 < B_8K60.d r₀ := by
      by_contra hno; push Not at hno
      have hsplit : Finset.Icc 1 B_8K60.maxOrder ⊆ Finset.Icc 1 55 ∪ Finset.Icc 56 B_8K60.maxOrder := by
        intro r hr; simp only [Finset.mem_Icc, Finset.mem_union] at hr ⊢; omega
      have hle1 : ∑ r ∈ Finset.Icc 1 B_8K60.maxOrder, B_8K60.d r ≤
          (∑ r ∈ Finset.Icc 1 55, B_8K60.d r) + ∑ r ∈ Finset.Icc 56 B_8K60.maxOrder, B_8K60.d r := by
        calc _ ≤ ∑ r ∈ Finset.Icc 1 55 ∪ Finset.Icc 56 B_8K60.maxOrder, B_8K60.d r := Finset.sum_le_sum_of_subset hsplit
          _ ≤ _ := by have := Finset.sum_union_inter (s₁ := Finset.Icc 1 55) (s₂ := Finset.Icc 56 B_8K60.maxOrder) (f := B_8K60.d); omega
      have hhi0 : ∑ r ∈ Finset.Icc 56 B_8K60.maxOrder, B_8K60.d r = 0 :=
        Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero (hno r hr)
      have hlo : ∑ r ∈ Finset.Icc 1 55, B_8K60.d r ≤ 55 * symCount8000 := by
        calc _ ≤ ∑ _ ∈ Finset.Icc 1 55, symCount8000 := Finset.sum_le_sum fun r _ => B_8K60.hd_le r
          _ = 55 * symCount8000 := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hsum : layerNeed8000 ≤ ∑ r ∈ Finset.Icc 1 B_8K60.maxOrder, B_8K60.d r := B_8K60.hsum
      have hlt : 55 * symCount8000 < layerNeed8000 := by norm_num
      omega
    rcases isKeptSurface_of_geoKept_of_box B_8K60 (by change 10667 ^ 2 < K1.p; decide) hex_r60 hZp hZht hgeo with
      ⟨F_gen, hFg, hkF, hFZ⟩ | ⟨hht2, hk60⟩
    · exact absurd (hZle hFZ) (hnot_60_apeel F_gen hFg hkF γ h60.1)
    · exact ⟨ZP, hZp, hht2, hk60, fun hk30 => (Finset.mem_filter.mp hγ).2 ⟨ZP, hZp, hht2, hk30, hZle⟩, hZle⟩
  let pickR1 (γ : K) : Ideal GeoJets := if h : γ ∈ Γ_R1 then Classical.choose (hR1_ZP γ h) else ⊥
  let T_R1 : Finset (Ideal GeoJets) := Γ_R1.image pickR1
  let K_fac : List (Row 4) := P8k60_t0 ++ P8k60_t1_only
  have hK_pw : K_fac.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
    refine List.pairwise_append.mpr ⟨h8K60_pw.filter _, h8K60_pw.filter _, fun a ha b hb hass => ?_⟩
    have h1 := of_decide_eq_true (List.mem_filter.mp ha).2
    have h2 := (of_decide_eq_true (List.mem_filter.mp hb).2).1
    have hsh := hsh_eq_ass_anc (h8K60_sp a (List.mem_of_mem_filter ha)).1.ne_zero
      (h8K60_sp b (List.mem_of_mem_filter hb)).1.ne_zero hass
    rw [hsh] at h1; omega
  have hfacs_cov_R1 : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs ∧
        (F₀, separant F₀) ∈ BadPairs_24 ∧ K1_13.TrueWeightLE (separant F₀) 2000000000 := by
    intro F hF hFg ht1 hdvd
    have hb1 : 1 ≤ (shape F).b := by
      have h3 := shape4_three_t_le_j (toGen F); have hj := shape4_j_le_two_b_add_t (toGen F)
      rw [shape4_toGen] at h3 hj; omega
    obtain ⟨F₀, hF₀, hass⟩ := hfacs_dvd_cov F hF hFg hb1 hdvd
    have hsh := hsh_eq_ass_anc hF.ne_zero (hfacs_sp F₀ hF₀).1.ne_zero hass
    obtain ⟨hbp, htw⟩ := hfacs_sep F₀ hF₀ (hsh ▸ ht1)
    exact ⟨F₀, hF₀, hass, hbp, hBP_sub hbp, htw⟩
  have hPR_pair_anc : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ F₀ Q_PR : Row 4, Associated (toGen F) (toGen F₀) ∧ Irreducible F₀ ∧ ¬ F₀ ∣ Q_PR ∧
        (F₀, separant F₀) ∈ BadPairs ∧ (F₀, Q_PR) ∈ BadPairs ∧ (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1 := by
    intro F hF hFg ht1 hk230 hnkPR
    have hb1 : 1 ≤ (shape F).b := by
      have h3 := shape4_three_t_le_j (toGen F); have hj := shape4_j_le_two_b_add_t (toGen F)
      rw [shape4_toGen] at h3 hj; omega
    have hFdvd : F ∣ Q_230 := dvd_row4_of_toGen_dvd hF ht1
      ((dvd_pow_self _ (by change r230 - 0 ≠ 0; have := (Finset.mem_Icc.mp hr230).1; omega)).trans
        (hk230 r230 hr230 (toGen Q_230) (Submodule.subset_span ⟨⟨0, hdr230⟩, rfl⟩)))
    obtain ⟨F₀, hF₀, hass⟩ := hfacs_dvd_cov F hF hFg hb1 hFdvd
    have hF₀_sp := hfacs_sp F₀ hF₀
    have hsh := hsh_eq_ass_anc hF.ne_zero hF₀_sp.1.ne_zero hass
    have hnkPR₀ : ¬ IsKeptFactor B_PR0 (toGen F₀) := fun hk => hnkPR (hkept_ass_anc hass.symm hk)
    obtain ⟨hsep, Q₁, hndvd, hQbox, hQmem, hQord⟩ := hBP_PR F₀ hF₀ (hsh ▸ ht1) hnkPR₀
    exact ⟨F₀, Q₁, hass, hF₀_sp.1, hndvd, hsep, hQmem, hQbox.1, hQbox.2.1, hQord⟩
  have hR1_card : Γ_R1.card + 248000000000 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      219600000000000 + 46000000000 * ∑ G ∈ G230_np, linWeight 1 7 0 (shape G) := by
    refine rung1_dispatch_76 hm hR1_sub_Γ B_230 B_PR0 B_8K60 B_8K30
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad_ok hfacs_sp
      (fun F hF hFg ht1 hd => by obtain ⟨F₀, h1, h2, h3, _, _⟩ := hfacs_cov_R1 F hF hFg ht1 hd; exact ⟨F₀, h1, h2, h3⟩)
      (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h_a30_sub (h_a60t1_sub (h_apeel_sub (hR1_sub_apeel hγ))))))))
      K_fac
      (fun F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · have h := h8K60_sp F (List.mem_of_mem_filter h1); exact ⟨h.1, h.2.1⟩
        · have h := h8K60_sp F (List.mem_of_mem_filter h2); exact ⟨h.1, h.2.1⟩)
      hK_pw
      (fun F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · exact (h8K60_sp F (List.mem_of_mem_filter h1)).2.2.2
        · exact (h8K60_sp F (List.mem_of_mem_filter h2)).2.2.2)
      (fun γ hγ F hF => by
        rcases List.mem_append.mp hF with h1 | h2
        · exact h_apeel_ne γ (hR1_sub_apeel hγ) F h1
        · exact h_a60t1_ne γ (h_apeel_sub (hR1_sub_apeel hγ)) F h2)
      (fun γ hγ => hnot_PR_row γ (h_a30_sub (h_a60t1_sub (h_apeel_sub (hR1_sub_apeel hγ)))))
      G230_np
      (fun F hF hFg ht1 hk230 hnp => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true (hsh ▸ hnp)⟩), hass⟩)
      T_R1
      (fun ZP hZP => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
        have hsp : (pickR1 γ).IsPrime ∧ (pickR1 γ).height = 2 ∧ IsKeptSurface B_8K60 (pickR1 γ) ∧
            ¬ IsKeptSurface B_8K30 (pickR1 γ) ∧ pickR1 γ ≤ markIdeal (extend (s γ)) := by
          dsimp only [pickR1]; rw [dite_eq_left hγ]; exact Classical.choose_spec (hR1_ZP γ hγ)
        refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun hQZ g hg hsep hinv => ?_⟩
        exact (hBP_univ _ hsp.1 hsp.2.1 hQZ g hg hsep hinv).1 hsp.2.2.1 fun F hF ht1 hk60 hFZ =>
          hnot_60_apeel (toGen F) (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1) hk60
            γ (hR1_sub_apeel hγ) (by rw [genToGeo_toGen]; exact hsp.2.2.2.2 hFZ))
      (fun γ hγ => ⟨pickR1 γ, Finset.mem_image_of_mem _ hγ, by dsimp only [pickR1]; rw [dite_eq_left hγ]; exact (Classical.choose_spec (hR1_ZP γ hγ)).2.2.2.2⟩)
      (fun γ hγ W hWp hWht hk30 hWle => (Finset.mem_filter.mp hγ).2 ⟨W, hWp, hWht, hk30, hWle⟩)
  -- `R2`: combine `Γ_30 := Γ_30_from60 ∪ Γ_keep_p60t1 ∪ Γ_keep_p60t0`, split into `Γ_R2` + `Γ_22_from30`!
  let Γ_30 : Finset K := Γ_30_from60 ∪ Γ_keep_p60t1 ∪ Γ_keep_p60t0
  have h30_sub_a30 : Γ_30 ⊆ Γ_after_30 := Finset.union_subset
    (Finset.union_subset (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (h_apeel_sub.trans h_a60t1_sub))) h_kp60t1_sub)
    (h_kp60t0_sub.trans h_a60t1_sub)
  have h30_cov_W : ∀ γ ∈ Γ_30, ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height = 2 ∧
      IsKeptSurface B_8K30 ZP ∧ ZP ≤ markIdeal (extend (s γ)) := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have hd := Finset.mem_sdiff.mp h1
        by_contra hno; exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, hno⟩)
      · exact hkp60t1_spec γ h2
    · exact hkp60t0_spec γ h3
  let Γ_R2 := Γ_30.filter fun γ =>
    ¬ ∃ W : Ideal GeoJets, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K22_76 W ∧ W ≤ markIdeal (extend (s γ))
  let Γ_22_from30 := Γ_30 \ Γ_R2
  have hR2_sub_a30 : Γ_R2 ⊆ Γ_after_30 := (Finset.filter_subset _ _).trans h30_sub_a30
  have hR2_sub_Γ : Γ_R2 ⊆ Γ := hR2_sub_a30.trans (h_a30_sub.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub))))
  let pickR2 (γ : K) : Ideal GeoJets := if h : γ ∈ Γ_R2 then Classical.choose (h30_cov_W γ (Finset.filter_subset _ _ h)) else ⊥
  let T_R2 : Finset (Ideal GeoJets) := Γ_R2.image pickR2
  have hR2_card : Γ_R2.card + 1500000000000 * (P8k30_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      612000000000000 + 141000000000 * ∑ G ∈ P60_G230, linWeight 1 7 0 (shape G) := by
    refine rung2_dispatch_76 hm hR2_sub_Γ B_230 B_PR0 B_8K0 B_8K60 B_8K30 B_24K22_76
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad_ok hfacs_sp
      (fun F hF hFg ht1 hd => by obtain ⟨F₀, h1, h2, h3, _, _⟩ := hfacs_cov_R1 F hF hFg ht1 hd; exact ⟨F₀, h1, h2, h3⟩)
      (fun F hF hFg ht1 hk230 hnkPR => by
        obtain ⟨F₀, Q₁, h1, h2, _, _, h3, h4, h5, h6⟩ := hPR_pair_anc F hF hFg ht1 hk230 hnkPR
        exact ⟨F₀, Q₁, h1, h2, h3, h4, h5, h6⟩)
      (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h_a30_sub (hR2_sub_a30 hγ))))))
      P8k30_t1_rem
      (fun F hF => let h := h8K30_sp F (List.mem_of_mem_filter hF); ⟨h.1, h.2.1⟩)
      (h8K30_pw.filter _)
      (fun F hF => (h8K30_sp F (List.mem_of_mem_filter hF)).2.2.2)
      (fun γ hγ => h_a30_ne γ (hR2_sub_a30 hγ))
      (fun γ hγ => hnot_PR_row γ (h_a30_sub (hR2_sub_a30 hγ)))
      (fun γ hγ => hnot_30_a30 γ (hR2_sub_a30 hγ))
      P60_G230
      (fun F hF hFg ht1 hk230 hk60 _ hnk30 => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        have hG60 : IsKeptFactor B_8K60 (toGen G) := hkept_ass_anc hass hk60
        have hGnk30 : ¬ IsKeptFactor B_8K30 (toGen G) := fun h => hnk30 (hkept_ass_anc hass.symm h)
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true ⟨hG60, hGnk30⟩⟩), hass⟩)
      T_R2
      (fun ZP hZP => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
        have hsp : (pickR2 γ).IsPrime ∧ (pickR2 γ).height = 2 ∧ IsKeptSurface B_8K30 (pickR2 γ) ∧
            pickR2 γ ≤ markIdeal (extend (s γ)) := by
          dsimp only [pickR2]; rw [dite_eq_left hγ]; exact Classical.choose_spec (h30_cov_W γ (Finset.filter_subset _ _ hγ))
        have hnk22 : ¬ IsKeptSurface B_24K22_76 (pickR2 γ) := fun hk22 =>
          (Finset.mem_filter.mp hγ).2 ⟨pickR2 γ, hsp.1, hsp.2.1, hk22, hsp.2.2.2⟩
        refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hnk22, fun hQZ g hg hsep hinv => ?_⟩
        exact (hBP_univ _ hsp.1 hsp.2.1 hQZ g hg hsep hinv).2.1 hsp.2.2.1 fun F hF ht1 hk30 hFZ =>
          hnot_30_a30 γ (hR2_sub_a30 hγ) F (hfacs_sp F hF).1 (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1)
            ht1 hk30 (K1_13_6_1.mem_markIdeal.mp (hsp.2.2.2 hFZ)))
      (fun γ hγ => ⟨pickR2 γ, Finset.mem_image_of_mem _ hγ, by
        dsimp only [pickR2]; rw [dite_eq_left hγ]; exact (Classical.choose_spec (h30_cov_W γ (Finset.filter_subset _ _ hγ))).2.2.2⟩)
      (fun γ hγ W hWp hWht hk22 hWle => (Finset.mem_filter.mp hγ).2 ⟨W, hWp, hWht, hk22, hWle⟩)
  -- `R3`: combine `Γ_24K22 := Γ_22_from30 ∪ Γ_keep_p30` and run `rung3_dispatch_76`!
  let Γ_24K22 : Finset K := Γ_22_from30 ∪ Γ_keep_p30
  have h22_sub_aPR : Γ_24K22 ⊆ Γ_after_PR :=
    Finset.union_subset (Finset.sdiff_subset.trans (h30_sub_a30.trans h_a30_sub)) h_kp30_sub
  have h22_sub_Γ : Γ_24K22 ⊆ Γ := h22_sub_aPR.trans (h_aPR_sub.trans (h_apr0_sub.trans (haT1_sub.trans hclean_sub)))
  have hK200_w80 : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 81 := by omega
  obtain ⟨Γ_bad_r3, S_r3_raw, Γ₂_r3, hbr3_sub, hSr3_card, hbr3_card, hdisj_r3, hcov_r3, hSr3_sp⟩ :=
    rung3_dispatch_76 hm h22_sub_Γ
      B_230 B_PR0 B_8K0 B_8K30 B_24K0 B_24K22_76 B_24K60 B_24K200 B_24K1
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl (fun _ => rfl) rfl
      hQ230_box hQ230_on BadPairs facs hBad_ok BadPairs_24 hBad24_ok hfacs_sp hfacs_cov_R1 hPR_pair_anc
      (fun γ hγ => hclean_ng2 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ)))))
      (fun γ hγ => hclean_ng2_24 γ (haT1_sub (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ)))))
      (fun W hWp hWht hk30 hkPR hQZ ⟨γ, hγ, hWle⟩ g hg hsep hinv =>
        (hBP_univ W hWp hWht hQZ g hg hsep hinv).2.2.1 hk30 hkPR fun F hF ht1 _ hkFPR hFZ =>
          hnot_PR_row γ (h22_sub_aPR hγ) F (hfacs_sp F hF).1 (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1)
            ht1 hkFPR (K1_13_6_1.mem_markIdeal.mp (hWle hFZ)))
      (fun W hWp hWht hk22 hQZ ⟨γ, hγ, hWle⟩ g hg hsep hinv =>
        (hBP_univ W hWp hWht hQZ g hg hsep hinv).2.2.2 hk22 fun F hF ht1 hp hk60 hFZ =>
          hnot_T1_aT1 γ (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ))) F (hfacs_sp F hF).1
            (irred_toGen_of_irred_row4 (hfacs_sp F hF).1 (hfacs_sp F hF).2.1) ht1 hp hk60
            (K1_13_6_1.mem_markIdeal.mp (hWle hFZ)))
      K_200
      (fun F hF => let h := hPR0_rem_spec F (List.mem_of_mem_filter hF); ⟨h.1, h.2.1⟩)
      ((hPR0_pw.filter _).filter _)
      (fun F hF => of_decide_eq_true (List.mem_filter.mp hF).2)
      (fun F hF => (hPR0_rem_spec F (List.mem_of_mem_filter hF)).2.2.1)
      hK200_w80
      (fun γ hγ => h_aPR_ne γ (h22_sub_aPR hγ))
      (fun γ hγ => hnot_T1_aT1 γ (h_apr0_sub (h_aPR_sub (h22_sub_aPR hγ))))
      (fun γ hγ => hnot_PR_row γ (h22_sub_aPR hγ))
      G230_p_30 P30_G230_np P30_nonG230
      (fun F hF hFg ht1 hk230 hk30 hp => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true ⟨hkept_ass_anc hass hk30, hsh ▸ hp⟩⟩), hass⟩)
      (fun F hF hFg ht1 hk230 hk30 hnp => by
        obtain ⟨G, hG230, hass⟩ := h230_cov (toGen F) hFg hk230
        have hsh := hsh_eq_ass_anc hF.ne_zero (h230_sp G hG230).1.ne_zero hass
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hG230, decide_eq_true (hsh ▸ ht1)⟩,
          decide_eq_true ⟨hkept_ass_anc hass hk30, hsh ▸ hnp⟩⟩), hass⟩)
      (fun F hF hFg ht1 hnk230 hk30 hp => by
        obtain ⟨G, hG30, hass⟩ := h8K30_cov (toGen F) hFg hk30
        have hsh := hsh_eq_ass_anc hF.ne_zero (h8K30_sp G hG30).1.ne_zero hass
        have hnk230G : ¬ IsKeptFactor B_230 (toGen G) := fun h => hnk230 (hkept_ass_anc hass.symm h)
        exact ⟨G, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hG30, decide_eq_true ⟨hsh ▸ ht1, hnk230G, hsh ▸ hp⟩⟩), hass⟩)
      (fun γ hγ => by
        rcases Finset.mem_union.mp hγ with h1 | h2
        · have hd := Finset.mem_sdiff.mp h1
          by_contra hno; exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, hno⟩)
        · exact hkp30_spec γ h2)
  -- Step 11: Assemble pairwise-disjoint `(S_all, Γ₂_all)` & filter `T2 := S_all.filter (2 ≤ (Γ₂_all ·).card)`!
  let S_r3 := S_r3_raw.filter fun W => (Γ₂_r3 W).Nonempty
  have hdisj_Spr0_k200 : Disjoint S_pr0 S_k200 := by
    rw [Finset.disjoint_left]; intro W hW1 hW2
    obtain ⟨F, hF, hFW⟩ := (hSpr0_sp W hW1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (hSk200_sp W hW2).2.2.2.2.1
    have hγ_apr0 : γ ∈ Γ_after_pr0 := Finset.sdiff_subset ((hSk200_sp W hW2).2.2.2.2.2.1 hγ)
    exact h_apr0_ne γ hγ_apr0 F hF (K1_13_6_1.mem_markIdeal.mp ((hSk200_sp W hW2).2.2.2.2.2.2.1 γ hγ hFW))
  have hdisj_Spr0_r3 : Disjoint S_pr0 S_r3 := by
    rw [Finset.disjoint_left]; intro W hW1 hW2
    obtain ⟨F, hF, hFW⟩ := (hSpr0_sp W hW1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (Finset.mem_filter.mp hW2).2
    have hWraw := (Finset.mem_filter.mp hW2).1
    have hγ_apr0 : γ ∈ Γ_after_pr0 := h_aPR_sub (h22_sub_aPR (Finset.sdiff_subset ((hSr3_sp W hWraw).2.2.2.2.1 hγ)))
    exact h_apr0_ne γ hγ_apr0 F hF (K1_13_6_1.mem_markIdeal.mp ((hSr3_sp W hWraw).2.2.2.2.2.1 γ hγ hFW))
  have hdisj_Sk200_r3 : Disjoint S_k200 S_r3 := by
    rw [Finset.disjoint_left]; intro W hW1 hW2
    obtain ⟨F, hF, hFW⟩ := (hSk200_sp W hW1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (Finset.mem_filter.mp hW2).2
    have hWraw := (Finset.mem_filter.mp hW2).1
    have hγ_aPR : γ ∈ Γ_after_PR := h22_sub_aPR (Finset.sdiff_subset ((hSr3_sp W hWraw).2.2.2.2.1 hγ))
    exact h_aPR_ne γ hγ_aPR F hF (K1_13_6_1.mem_markIdeal.mp ((hSr3_sp W hWraw).2.2.2.2.2.1 γ hγ hFW))
  let S_all : Finset (Ideal GeoJets) := S_pr0 ∪ S_k200 ∪ S_r3
  let Γ₂_all : Ideal GeoJets → Finset K := fun W =>
    if W ∈ S_pr0 then Γ₂_pr0 W else if W ∈ S_k200 then Γ₂_k200 W else Γ₂_r3 W
  have hdisj_all : (S_all : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂_all := by
    have hD12 : Disjoint (Γ_after_T1 \ (Γ_after_pr0 ∪ Γ_bad_pr0)) (Γ_after_pr0 \ (Γ_after_PR ∪ Γ_bad_k200)) :=
      Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.sdiff_subset h2))
    have hD13 : Disjoint (Γ_after_T1 \ (Γ_after_pr0 ∪ Γ_bad_pr0)) (Γ_24K22 \ Γ_bad_r3) :=
      Finset.disjoint_left.mpr fun γ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (h_aPR_sub (h22_sub_aPR (Finset.sdiff_subset h2))))
    have hD23 : Disjoint (Γ_after_pr0 \ (Γ_after_PR ∪ Γ_bad_k200)) (Γ_24K22 \ Γ_bad_r3) :=
      Finset.disjoint_left.mpr fun γ h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (h22_sub_aPR (Finset.sdiff_subset h2)))
    intro W₁ h1 W₂ h2 hne
    change Disjoint (Γ₂_all W₁) (Γ₂_all W₂)
    dsimp only [Γ₂_all]
    by_cases a1 : W₁ ∈ S_pr0 <;> by_cases a2 : W₂ ∈ S_pr0
    · rw [ite_eq_left a1, ite_eq_left a2]; exact hdisj_pr0 a1 a2 hne
    · rw [ite_eq_left a1, ite_eq_right a2]
      by_cases b2 : W₂ ∈ S_k200
      · rw [ite_eq_left b2]; exact hD12.mono (hSpr0_sp W₁ a1).2.2.2.2.2.1 (hSk200_sp W₂ b2).2.2.2.2.2.1
      · rw [ite_eq_right b2]
        have c2 : W₂ ∈ S_r3 := by
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h; exact (a2 h).elim; exact (b2 h).elim
          · exact h2'
        exact hD13.mono (hSpr0_sp W₁ a1).2.2.2.2.2.1 (hSr3_sp W₂ (Finset.mem_filter.mp c2).1).2.2.2.2.1
    · rw [ite_eq_right a1, ite_eq_left a2]
      by_cases b1 : W₁ ∈ S_k200
      · rw [ite_eq_left b1]; exact hD12.symm.mono (hSk200_sp W₁ b1).2.2.2.2.2.1 (hSpr0_sp W₂ a2).2.2.2.2.2.1
      · rw [ite_eq_right b1]
        have c1 : W₁ ∈ S_r3 := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h; exact (a1 h).elim; exact (b1 h).elim
          · exact h1'
        exact hD13.symm.mono (hSr3_sp W₁ (Finset.mem_filter.mp c1).1).2.2.2.2.1 (hSpr0_sp W₂ a2).2.2.2.2.2.1
    · rw [ite_eq_right a1, ite_eq_right a2]
      by_cases b1 : W₁ ∈ S_k200 <;> by_cases b2 : W₂ ∈ S_k200
      · rw [ite_eq_left b1, ite_eq_left b2]; exact hdisj_k200 b1 b2 hne
      · rw [ite_eq_left b1, ite_eq_right b2]
        have c2 : W₂ ∈ S_r3 := by
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h; exact (a2 h).elim; exact (b2 h).elim
          · exact h2'
        exact hD23.mono (hSk200_sp W₁ b1).2.2.2.2.2.1 (hSr3_sp W₂ (Finset.mem_filter.mp c2).1).2.2.2.2.1
      · rw [ite_eq_right b1, ite_eq_left b2]
        have c1 : W₁ ∈ S_r3 := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h; exact (a1 h).elim; exact (b1 h).elim
          · exact h1'
        exact hD23.symm.mono (hSr3_sp W₁ (Finset.mem_filter.mp c1).1).2.2.2.2.1 (hSk200_sp W₂ b2).2.2.2.2.2.1
      · rw [ite_eq_right b1, ite_eq_right b2]
        have c1 : W₁ ∈ S_r3 := by
          rcases Finset.mem_union.mp h1 with h1' | h1'
          · rcases Finset.mem_union.mp h1' with h | h; exact (a1 h).elim; exact (b1 h).elim
          · exact h1'
        have c2 : W₂ ∈ S_r3 := by
          rcases Finset.mem_union.mp h2 with h2' | h2'
          · rcases Finset.mem_union.mp h2' with h | h; exact (a2 h).elim; exact (b2 h).elim
          · exact h2'
        exact hdisj_r3 (Finset.mem_filter.mp c1).1 (Finset.mem_filter.mp c2).1 hne
  have hSall_sp : ∀ W ∈ S_all, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
      Γ₂_all W ⊆ Γ_after_T1 ∧ (∀ γ ∈ Γ₂_all W, W ≤ markIdeal (extend (s γ))) ∧
      (2 ≤ (Γ₂_all W).card → Nonempty (GoodSurface2b hm W (Γ₂_all W))) := by
    intro W hW
    by_cases h1 : W ∈ S_pr0
    · have h := hSpr0_sp W h1; dsimp only [Γ₂_all]; rw [ite_eq_left h1]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1.trans Finset.sdiff_subset, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · by_cases h2 : W ∈ S_k200
      · have h := hSk200_sp W h2; dsimp only [Γ₂_all]; rw [ite_eq_right h1, ite_eq_left h2]
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1.trans (Finset.sdiff_subset.trans h_apr0_sub), h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      · have h3 : W ∈ S_r3 := by
          rcases Finset.mem_union.mp hW with h' | h'
          · rcases Finset.mem_union.mp h' with h | h; exact (h1 h).elim; exact (h2 h).elim
          · exact h'
        have h := hSr3_sp W (Finset.mem_filter.mp h3).1; dsimp only [Γ₂_all]; rw [ite_eq_right h1, ite_eq_right h2]
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1.trans (Finset.sdiff_subset.trans (h22_sub_aPR.trans (h_aPR_sub.trans h_apr0_sub))),
          h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  let T2 : Finset (Ideal GeoJets) := S_all.filter fun W => 2 ≤ (Γ₂_all W).card
  let Γ_one : Finset K := (S_all \ T2).biUnion Γ₂_all
  have hSall_card : S_all.card ≤ 1000000000 := by
    have h1 := (Finset.card_union_le (S_pr0 ∪ S_k200) S_r3).trans (Nat.add_le_add
      ((Finset.card_union_le S_pr0 S_k200).trans (Nat.add_le_add hSpr0_card hSk200_card))
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans hSr3_card))
    have hsc_le : ∀ l : List (Row 4), (∀ F ∈ l, (shape F).b ≤ 80) →
        (l.map scard24).sum ≤ 32240 * (l.map fun F => (shape F).b).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hb; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
        have ha := hb a List.mem_cons_self
        have h1a : scard24 a ≤ 32240 * (shape a).b := by
          dsimp only [scard24]; have : (shape a).b * (shape a).b ≤ (shape a).b * 80 := Nat.mul_le_mul_left _ ha; omega
        exact Nat.add_le_add h1a (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hb_pr0 : (PR0_fast.map fun F => (shape F).b).sum ≤ 80 :=
      list_map_b_le_80_of_w17 PR0_fast
        (fun F hF => (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_filter hF)).2).1) (by omega)
    have hb_k200 : (K_200.map fun F => (shape F).b).sum ≤ 80 :=
      list_map_b_le_80_of_w17 K_200
        (fun F hF => (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_filter hF)).2).1) (by omega)
    have hsc1 := (hsc_le PR0_fast fun F hF => (hPR0_rem_spec F (List.mem_of_mem_filter hF)).2.2.2.1).trans
      (Nat.mul_le_mul_left _ hb_pr0)
    have hsc2 := (hsc_le K_200 fun F hF => (hPR0_rem_spec F (List.mem_of_mem_filter hF)).2.2.2.1).trans
      (Nat.mul_le_mul_left _ hb_k200)
    change S_all.card ≤ _ at h1; omega
  have hΓone_card : Γ_one.card ≤ 1000000000 := by
    calc Γ_one.card ≤ ∑ W ∈ S_all \ T2, (Γ₂_all W).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S_all \ T2, 1 := Finset.sum_le_sum fun W hW => by
          have h := (Finset.mem_sdiff.mp hW).2; by_contra hgt; exact h (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hW).1, by omega⟩)
      _ = (S_all \ T2).card := by simp
      _ ≤ S_all.card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ 1000000000 := hSall_card
  -- Step 12: Assemble `Γ_anc` and prove `Γ_anc.card ≤ 3,024,000,000,000,000`!
  let Γ_anc : Finset K :=
    Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪
    Γ_anc66 ∪ Γ_R1 ∪ Γ_R2 ∪ Γ_bad_r3 ∪ Γ_one
  -- Linear combination bound on `G230` + `P8k30` Finsets (`≤ 92.021 T`):
  have hG230_P30_bound :
      45000000000 * (∑ G ∈ G230_p, linWeight 1 7 0 (shape G)) +
      226000000000 * (∑ G ∈ G230_np, linWeight 1 7 0 (shape G)) +
      141000000000 * (∑ G ∈ P60_G230, linWeight 1 7 0 (shape G)) +
      3200000000000 * (∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G)) +
      3500000000000 * (∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G)) +
      3200000000000 * (∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G)) ≤ 430750000000000 := by
    let wF : Row 4 → ℕ := fun G => linWeight 1 7 0 (shape G)
    let G_all : Finset (Row 4) := G230_t1.toFinset
    let G_30 : Finset (Row 4) := G_all.filter fun G => IsKeptFactor B_8K30 (toGen G)
    have hnd230 : G230_t1.Nodup := (h230_pw.filter _).imp (by intro a b h he; exact h (he ▸ Associated.refl _))
    have hGall_le : ∑ G ∈ G_all, wF G ≤ 229 := by
      rw [sum_toFinset_eq_list_map_sum_of_nodup hnd230]
      exact kept_g230_prod_w17_le B_230 rfl rfl rfl rfl G230_t1
        (fun F hF => (h230_sp F (List.mem_of_mem_filter hF)).2.1) (h230_pw.filter _)
        (fun F hF => of_decide_eq_true (List.mem_filter.mp hF).2)
        (fun F hF => (h230_sp F (List.mem_of_mem_filter hF)).2.2.2)
    have hG30_P30_le : (∑ G ∈ G_30, wF G) + (∑ G ∈ P30_nonG230, wF G) ≤ 102 := by
      let l1 : List (Row 4) := G230_t1.filter fun F => decide (IsKeptFactor B_8K30 (toGen F))
      have hpw_comb : (l1 ++ P30_nonG230_l).Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
        refine List.pairwise_append.mpr ⟨(h230_pw.filter _).filter _, h8K30_pw.filter _, fun a ha b hb hass => ?_⟩
        have ha230 := (h230_sp a (List.mem_of_mem_filter (List.mem_of_mem_filter ha))).2.2.2
        have hbn230 := (of_decide_eq_true (List.mem_filter.mp hb).2).2.1
        exact hbn230 (hkept_ass_anc hass ha230)
      have h97 := kept_p8k30_prod_w17_le B_8K30 rfl rfl rfl rfl (l1 ++ P30_nonG230_l)
        (fun F hF => by rcases List.mem_append.mp hF with h | h
                        · exact (h230_sp F (List.mem_of_mem_filter (List.mem_of_mem_filter h))).2.1
                        · exact (h8K30_sp F (List.mem_of_mem_filter h)).2.1)
        hpw_comb
        (fun F hF => by rcases List.mem_append.mp hF with h | h
                        · exact of_decide_eq_true (List.mem_filter.mp h).2
                        · exact (h8K30_sp F (List.mem_of_mem_filter h)).2.2.2)
      rw [List.map_append, List.sum_append] at h97
      have hnd1 : l1.Nodup := ((h230_pw.filter _).filter _).imp (by intro a b h he; exact h (he ▸ Associated.refl _))
      have hnd2 : P30_nonG230_l.Nodup := (h8K30_pw.filter _).imp (by intro a b h he; exact h (he ▸ Associated.refl _))
      have heq1 : l1.toFinset = G_30 := by ext x; simp [l1, G_30, G_all]
      rw [← sum_toFinset_eq_list_map_sum_of_nodup hnd1, heq1] at h97
      rw [← sum_toFinset_eq_list_map_sum_of_nodup hnd2] at h97
      exact h97
    have hEq_p : G230_p = G_all.filter (fun G => isPers24BShape2b (shape G).b (shape G).j (shape G).t = true) := by
      ext x; simp [G230_p, G_all]
    have hEq_np : G230_np = G_all.filter (fun G => isPers24BShape2b (shape G).b (shape G).j (shape G).t = false) := by
      ext x; simp [G230_np, G_all]
    have hP60_le : (∑ G ∈ P60_G230, wF G) ≤ 156 := by
      let l60 := G230_t1.filter fun F =>
        decide (IsKeptFactor B_8K60 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F))
      have hnd60 : l60.Nodup := hnd230.filter _
      change (∑ G ∈ l60.toFinset, wF G) ≤ 156
      rw [sum_toFinset_eq_list_map_sum_of_nodup hnd60]
      exact kept_p8k60_prod_w17_le B_8K60 rfl rfl rfl rfl l60
        (fun F hF => (h230_sp F (List.mem_of_mem_filter (List.mem_of_mem_filter hF))).2.1)
        ((h230_pw.filter _).filter _)
        (fun F hF => (of_decide_eq_true (List.mem_filter.mp hF).2).1)
    have hEq_p30 : G230_p_30 = G_all.filter (fun G => IsKeptFactor B_8K30 (toGen G) ∧ isPers24BShape2b (shape G).b (shape G).j (shape G).t = true) := by
      ext x; simp [G230_p_30, G_all]
    have hEq_np30 : P30_G230_np = G_all.filter (fun G => IsKeptFactor B_8K30 (toGen G) ∧ isPers24BShape2b (shape G).b (shape G).j (shape G).t = false) := by
      ext x; simp [P30_G230_np, G_all]
    have hpt :
        45000000000 * (∑ G ∈ G230_p, wF G) + 226000000000 * (∑ G ∈ G230_np, wF G) +
        3200000000000 * (∑ G ∈ G230_p_30, wF G) + 3500000000000 * (∑ G ∈ P30_G230_np, wF G) ≤
        3500000000000 * (∑ G ∈ G_30, wF G) + 226000000000 * (∑ G ∈ G_all, wF G) := by
      rw [hEq_p, hEq_np, hEq_p30, hEq_np30,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun G _ => ?_
      by_cases h30 : IsKeptFactor B_8K30 (toGen G) <;>
        cases hp : isPers24BShape2b (shape G).b (shape G).j (shape G).t <;>
        simp only [h30, and_self, and_false, false_and, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, mul_zero, add_zero, zero_add] <;> omega
    have hmul97 := Nat.mul_le_mul_left 3500000000000 hG30_P30_le
    have hmul229 := Nat.mul_le_mul_left 226000000000 hGall_le
    have hmul146 := Nat.mul_le_mul_left 141000000000 hP60_le
    have hnum : 3500000000000 * 102 + 226000000000 * 229 + 141000000000 * 156 =
        430750000000000 := by norm_num
    change 45000000000 * (∑ G ∈ G230_p, wF G) + 226000000000 * (∑ G ∈ G230_np, wF G) +
      141000000000 * (∑ G ∈ P60_G230, wF G) + 3200000000000 * (∑ G ∈ G230_p_30, wF G) +
      3500000000000 * (∑ G ∈ P30_G230_np, wF G) + 3200000000000 * (∑ G ∈ P30_nonG230, wF G) ≤ 430750000000000
    omega
  have hAnc_card : Γ_anc.card ≤ 3024000000000000 := by
    have hu1 : Γ_anc.card ≤ Γ_lead.card + Γ_g2.card + Γ_bad_pr0.card + Γ_bad_k200.card +
        Γ_bad_p30.card + Γ_bad_p60t1.card + Γ_bad_p60t0.card + Γ_anc66.card +
        Γ_R1.card + Γ_R2.card + Γ_bad_r3.card + Γ_one.card := by
      have c1 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1 ∪ Γ_R2 ∪ Γ_bad_r3) Γ_one
      have c2 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1 ∪ Γ_R2) Γ_bad_r3
      have c3 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1) Γ_R2
      have c4 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66) Γ_R1
      have c5 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0) Γ_anc66
      have c6 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1) Γ_bad_p60t0
      have c7 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30) Γ_bad_p60t1
      have c8 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200) Γ_bad_p30
      have c9 := Finset.card_union_le (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0) Γ_bad_k200
      have c10 := Finset.card_union_le (Γ_lead ∪ Γ_g2) Γ_bad_pr0
      have c11 := Finset.card_union_le Γ_lead Γ_g2
      change (Γ_lead ∪ Γ_g2 ∪ Γ_bad_pr0 ∪ Γ_bad_k200 ∪ Γ_bad_p30 ∪ Γ_bad_p60t1 ∪ Γ_bad_p60t0 ∪ Γ_anc66 ∪ Γ_R1 ∪ Γ_R2 ∪ Γ_bad_r3 ∪ Γ_one).card ≤ _
      omega
    have hmul_sum : ∀ (c : ℕ) (l : List (Row 4)),
        (l.map fun F => c * linWeight 1 7 0 (shape F)).sum = c * (l.map fun F => linWeight 1 7 0 (shape F)).sum := by
      intro c l; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    rw [hmul_sum] at hbpr0_card hbk200_card hbp30_card hbp60t1_card hbp60t0_card
    have hKfac_eq : (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum =
        (P8k60_t0.map fun F => linWeight 1 7 0 (shape F)).sum +
        (P8k60_t1_only.map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [K_fac]; rw [List.map_append, List.sum_append]
    have hpr_net : 675000000000 * (PR0_fast.map fun F => linWeight 1 7 0 (shape F)).sum +
        3300000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 267300000000000 := by
      have : 3300000000000 * 81 = 267300000000000 := by norm_num
      omega
    have hp30_net : 200000000000 * (P8k30_t1_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 20400000000000 := by
      have : 200000000000 * 102 = 20400000000000 := by norm_num
      omega
    have hg2_c : Γ_g2.card ≤ 4010000000000 := hBP24_card
    omega
  -- Coverage: `Γ ⊆ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all`!
  have hcov_all : Γ ⊆ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := by
    intro γ hγ
    have hmem_T2_or_one : ∀ γ' ∈ S_all.biUnion Γ₂_all, γ' ∈ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := by
      intro γ' hγ'
      obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hγ'
      by_cases hWT2 : W ∈ T2
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨W, hWT2, hγW⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨W, Finset.mem_sdiff.mpr ⟨hW, hWT2⟩, hγW⟩)))
    by_cases hL : γ ∈ Γ_lead ∪ Γ_g2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
        rcases Finset.mem_union.mp hL with h1 | h2
        · simp [Γ_anc, h1]
        · simp [Γ_anc, h2]))
    have hcl : γ ∈ Γ_clean := Finset.mem_sdiff.mpr ⟨hγ, hL⟩
    by_cases hT1 : γ ∈ T1.toFinset.biUnion Γ₁
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT1)
    have haT1 : γ ∈ Γ_after_T1 := Finset.mem_sdiff.mpr ⟨hcl, hT1⟩
    by_cases hbpr0 : γ ∈ Γ_bad_pr0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbpr0]))
    by_cases hapr0 : γ ∈ Γ_after_pr0
    · by_cases hbk200 : γ ∈ Γ_bad_k200
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbk200]))
      by_cases haPR : γ ∈ Γ_after_PR
      · have hfrom_22 : γ ∈ Γ_24K22 → γ ∈ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := fun h22 => by
          by_cases hbr3 : γ ∈ Γ_bad_r3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbr3]))
          · have hm : γ ∈ S_r3_raw.biUnion Γ₂_r3 := hcov_r3 ▸ Finset.mem_sdiff.mpr ⟨h22, hbr3⟩
            obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hm
            have hW3 : W ∈ S_r3 := Finset.mem_filter.mpr ⟨hW, ⟨γ, hγW⟩⟩
            have hW_all : W ∈ S_all := Finset.mem_union_right _ hW3
            have hG2 : Γ₂_all W = Γ₂_r3 W := by
              dsimp only [Γ₂_all]
              rw [ite_eq_right (Finset.disjoint_right.mp hdisj_Spr0_r3 hW3),
                ite_eq_right (Finset.disjoint_right.mp hdisj_Sk200_r3 hW3)]
            exact hmem_T2_or_one γ (Finset.mem_biUnion.mpr ⟨W, hW_all, hG2 ▸ hγW⟩)
        have hfrom_30 : γ ∈ Γ_30 → γ ∈ Γ_anc ∪ T1.toFinset.biUnion Γ₁ ∪ T2.biUnion Γ₂_all := fun h30 => by
          by_cases hR2 : γ ∈ Γ_R2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hR2]))
          · exact hfrom_22 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h30, hR2⟩))
        rcases Finset.mem_union.mp (hcov_p30 haPR) with h12 | hk30
        · rcases Finset.mem_union.mp h12 with ha30 | hbp30
          · rcases Finset.mem_union.mp (hcov_p60t1 ha30) with h12' | hk60t1
            · rcases Finset.mem_union.mp h12' with ha60t1 | hbp60t1
              · rcases Finset.mem_union.mp (hcov_p60t0 ha60t1) with h12'' | hk60t0
                · rcases Finset.mem_union.mp h12'' with hapeel | hbp60t0
                  · by_cases ha66 : γ ∈ Γ_anc66
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, ha66]))
                    · have h60 : γ ∈ Γ_60 := Finset.mem_sdiff.mpr ⟨hapeel, ha66⟩
                      by_cases hR1 : γ ∈ Γ_R1
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hR1]))
                      · exact hfrom_30 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h60, hR1⟩)))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbp60t0]))
                · exact hfrom_30 (Finset.mem_union_right _ hk60t0)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbp60t1]))
            · exact hfrom_30 (Finset.mem_union_left _ (Finset.mem_union_right _ hk60t1))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Γ_anc, hbp30]))
        · exact hfrom_22 (Finset.mem_union_right _ hk30)
      · have hm : γ ∈ S_k200.biUnion Γ₂_k200 := hcov_k200 ▸ Finset.mem_sdiff.mpr ⟨hapr0, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2; exact haPR h1; exact hbk200 h2⟩
        obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hm
        have hW_all : W ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_right _ hW)
        have hG2 : Γ₂_all W = Γ₂_k200 W := by
          dsimp only [Γ₂_all]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_Spr0_k200 hW), ite_eq_left hW]
        exact hmem_T2_or_one γ (Finset.mem_biUnion.mpr ⟨W, hW_all, hG2 ▸ hγW⟩)
    · have hm : γ ∈ S_pr0.biUnion Γ₂_pr0 := hcov_pr0 ▸ Finset.mem_sdiff.mpr ⟨haT1, fun h => by
        rcases Finset.mem_union.mp h with h1 | h2; exact hapr0 h1; exact hbpr0 h2⟩
      obtain ⟨W, hW, hγW⟩ := Finset.mem_biUnion.mp hm
      have hW_all : W ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_left _ hW)
      have hG2 : Γ₂_all W = Γ₂_pr0 W := by dsimp only [Γ₂_all]; rw [ite_eq_left hW]
      exact hmem_T2_or_one γ (Finset.mem_biUnion.mpr ⟨W, hW_all, hG2 ▸ hγW⟩)
  -- Step 13: Final export bundle!
  have hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂_all ZP) := fun ZP hZP =>
    Classical.choice ((hSall_sp ZP (Finset.mem_filter.mp hZP).1).2.2.2.2.2 (Finset.mem_filter.mp hZP).2)
  have hV_T2 : ∀ r ∈ Finset.Icc 1 (maxOrder24000 - 1), V r ≤ symPowSubmodule T2 (fun ZP => ZP.comap genToGeo)
      (fun ZP hZP => by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP) r := by
    intro r hr f hf ZP hZP
    have hk1 := (hSall_sp ZP (Finset.mem_filter.mp hZP).1).2.2.1
    have hr' : r + 1 ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
      simp only [Finset.mem_Icc] at hr ⊢; change 1 + 1 ≤ r + 1 ∧ r + 1 ≤ maxOrder24000; omega
    have hmem := hk1 (r + 1) hr' f hf (by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP)
    simpa only [show r + 1 - B_24K1.shift = r by change r + 1 - 1 = r; omega] using hmem
  refine ⟨Γ_anc, T1, Γ₁, T2, Γ₂_all, V, hAnc_card, hcov_all, ?_, hT1_pw, ?_, hT1_ub, hgood, ?_, ?_, ?_, ?_, ?_, ?_, hV_T2, ?_⟩
  · intro F hF; obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF; exact (hT1_row_sp R hR).2.1
  · intro F hF; obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF
    have hp := (hT1_row_sp R hR).2.2.1
    unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hb1 : 1 ≤ (shape R).b := by
      have hjt := shape4_j_le_two_b_add_t (toGen R); rw [shape4_toGen] at hjt; omega
    rw [shape4_toGen]; exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hb1, hp.2⟩
  · intro ZP hZP; exact (Finset.mem_filter.mp hZP).2
  · intro F hF ZP hZP hFZ
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF
    have hsp := hT1_row_sp R hR
    have hp := hsp.2.2.1; unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hcard := (Finset.mem_filter.mp hZP).2
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by omega : 0 < (Γ₂_all ZP).card)
    have hWsp := hSall_sp ZP (Finset.mem_filter.mp hZP).1
    have hR0 : atJet R (extend (s γ)) = 0 := by
      apply K1_13_6_1.mem_markIdeal.mp; rw [← genToGeo_toGen]
      exact hWsp.2.2.2.2.1 γ hγ hFZ
    exact hnot_T1_aT1 γ (hWsp.2.2.2.1 hγ) R hsp.1 hsp.2.1 hp.1.1.1.1 hsp.2.2.1 hsp.2.2.2 hR0
  · exact hdisj_all.subset (Finset.filter_subset _ _)
  · -- `hbad2_pers_on` via `bad_pers_pow_24k_dvd` + `Γ_lead`!
    intro R_row hR_irr hpers hgt
    have hp24 := isPersPR714_imp_24B hpers
    have hp_parts : 1 ≤ (shape R_row).t ∧ (shape R_row).t ≤ 3 ∧ 3 * (shape R_row).t ≤ (shape R_row).j := by
      unfold isPers24BShape2b at hp24; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp24
      exact ⟨hp24.1.1.1.1, hp24.1.1.1.2, hp24.1.1.2⟩
    have hb1 : 1 ≤ (shape R_row).b := by
      have hjt := shape4_j_le_two_b_add_t (toGen R_row); rw [shape4_toGen] at hjt; omega
    have hR_gen : Irreducible (toGen R_row) := irred_toGen_of_irred_row4 hR_irr hb1
    have hdvdV : ∀ r ∈ Finset.Icc 1 maxOrder24000, ∀ P ∈ V r,
        (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) ∣ P := by
      intro r hr P hP
      by_cases hP0 : P = 0
      · rw [hP0]; exact dvd_zero _
      by_cases hrmax : r = maxOrder24000
      · have hbot : V r = ⊥ := by dsimp only [V, U24]; rw [ite_eq_right (by omega)]
        have hP0' : P = 0 := by simpa using (hbot ▸ hP : P ∈ (⊥ : Submodule GenericField GenJets))
        rw [hP0']; exact dvd_zero _
      have hr' : r ∈ Finset.Icc 1 (maxOrder24000 - 1) := by simp only [Finset.mem_Icc] at hr ⊢; omega
      obtain ⟨Q, c, hc0, hQeq⟩ := hV_clear r hr P hP hP0
      have hQ0 : Q ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hQeq
        have hc_ne : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) ≠ (0 : GenJets) := fun h =>
          hc0 (IsFractionRing.injective (Polynomial Geom) GenericField ((MvPolynomial.C_eq_zero.mp h).trans (map_zero _).symm))
        exact mul_ne_zero hc_ne hP0 hQeq.symm
      have hQbox : InBox (shape Q) primaryBox24000 := by
        have hsuppP := hV_supp r hr P hP
        have hQsupp : Q.support ⊆ jetColumns24000 := fun e he => by
          apply hsuppP; rw [MvPolynomial.mem_support_iff] at he ⊢
          intro hp0; apply he
          have hcf := congrArg (fun g : GenJets => g.coeff e) hQeq
          simp only [toGen, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hp0, mul_zero] at hcf
          exact IsFractionRing.injective (Polynomial Geom) GenericField (hcf.trans (map_zero _).symm)
        refine ⟨?_, ?_, ?_⟩
        · change Q.totalDegree ≤ 32160; rw [MvPolynomial.totalDegree]
          exact Finset.sup_le fun e he => (hcols24K e (hQsupp he)).1
        · change K1_13.indexDegree Q ≤ 13920; unfold K1_13.indexDegree
          exact Finset.sup_le fun e he => (hcols24K e (hQsupp he)).2.1
        · change Q.degreeOf 3 ≤ 4320; rw [MvPolynomial.degreeOf_le_iff]
          exact fun e he => (hcols24K e (hQsupp he)).2.2
      have hQ_T2 : ∀ ZP (hZP : ZP ∈ T2),
          letI : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
          MemSymbolicPower (ZP.comap genToGeo) r (toGen Q) := fun ZP hZP => by
        have hmemP := hV_T2 r hr' hP ZP hZP
        have _ : (ZP.comap genToGeo).IsPrime := by have := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
        unfold MemSymbolicPower at hmemP ⊢
        rw [hQeq, map_mul]
        exact Ideal.mul_mem_left _ _ hmemP
      have hdQ := bad_pers_pow_24k_dvd hm T2 Γ₂_all hgood Q hQ0 hQbox hQ_T2 hR_irr hR_gen hpers hgt
      have hd_gen : (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) ∣ toGen Q := by
        simpa only [map_pow] using map_dvd toGen hdQ
      rw [hQeq] at hd_gen
      have hc_u : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
        (isUnit_iff_ne_zero.mpr fun h => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField
          (h.trans (map_zero _).symm))).map MvPolynomial.C
      obtain ⟨u, hu⟩ := hd_gen
      let cinv : GenJets := ((hc_u.unit⁻¹ : GenJetsˣ) : GenJets)
      have hcinv : cinv * MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) = 1 := hc_u.unit.inv_val
      refine ⟨cinv * u, ?_⟩
      calc P = 1 * P := (one_mul P).symm
        _ = cinv * (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * P) := by rw [← mul_assoc, hcinv]
        _ = cinv * ((toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) * u) := by rw [hu]
        _ = (toGen R_row) ^ (r - needL24K (shape R_row).b (shape R_row).j (shape R_row).t) * (cinv * u) := by ring
    obtain ⟨hxdeg, _, hon⟩ := hlead_spec R_row hR_irr hp24 hdvdV
    refine ⟨fun m hm_s => (hxdeg m hm_s).trans (by decide), fun ZP hZP hRZP γ hγ => ?_⟩
    have hWsp := hSall_sp ZP (Finset.mem_filter.mp hZP).1
    have hR0 : atJet R_row (extend (s γ)) = 0 := by
      apply K1_13_6_1.mem_markIdeal.mp; rw [← genToGeo_toGen]
      exact hWsp.2.2.2.2.1 γ hγ hRZP
    exact hon γ (hclean_nlead γ (haT1_sub (hWsp.2.2.2.1 hγ))) hR0
  · intro r hr P hP
    exact (MvPolynomial.mem_restrictSupport_iff GenericField).mpr fun e he =>
      Koala6978.Jet4.Row4Bank24000.jetExponents24000_finite.mem_toFinset.mp
        (hV_supp r (by simp only [Finset.mem_Icc] at hr ⊢; omega) P hP he)
  · intro r hr F hF f hf
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hF
    by_cases hr60 : r + 1 ≤ 19
    · have h0 : r - 18 = 0 := by omega
      rw [h0, pow_zero]; exact one_dvd f
    · have hr' : r + 1 ∈ Finset.Icc (B_24K60.shift + 1) B_24K60.maxOrder := by
        simp only [Finset.mem_Icc] at hr ⊢; change 19 + 1 ≤ r + 1 ∧ r + 1 ≤ maxOrder24000; omega
      have hd := (hT1_row_sp R hR).2.2.2 (r + 1) hr' f hf
      simpa only [show r + 1 - B_24K60.shift = r - 18 by change r + 1 - 19 = r - 18; omega] using hd
  · refine hsum_V.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun r hr => (hV_dim r (by simp only [Finset.mem_Icc] at hr ⊢; omega)).symm

end
end Koala6978.Jet4.Subcase2bAncillary
