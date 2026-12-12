import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR1
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgetsR3_76
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncRow3
import ProximityPrize.SubmissionLower.Jet4_Subcase2bGood2bDispatch

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

/-!
# Rung 1 / Rung 2 / Rung 3 Dispatchers for Operation Mog-6976 (`Jet4_Subcase2bAncRungs`)

Exports the three self-contained rung bounds called by `Jet4_Subcase2bAncillary`:
1. `rung1_dispatch_76` (`T_8K60 → T_8K30`):
   `Γ_R1.card + 248 B * W17(K_fac) ≤ 141.732 T + 33 B * W17(G230_np)`
2. `rung2_dispatch_76` (`T_8K30 → T_24K22`):
   `Γ_R2.card + 438 B * W17(P8k30_rem) ≤ 167.754 T + 121 B * W17(P60_G230)`
3. `rung3_dispatch_76` (`T_24K22 → T_24K1`):
   Returns pairwise-disjoint `(Γ_bad, S_keep, Γ₂)` with `S_keep.card ≤ 20,000,000`,
   `GoodSurface2b hm W (Γ₂ W)` on EVERY `W ∈ S_keep` with `2 ≤ (Γ₂ W).card`, and
   `Γ_bad.card + 1,180 B * W17(K_200) ≤ 684.400 T + 290 B * W17(G230_p_30) + 155 B * W17(P30_G230_np) + 280 B * W17(P30_nonG230)`.
-/

namespace Koala6978.Jet4.Subcase2bAncRungs

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape shape InBox extend atJet OrderAt indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant Invariant intersectionIdeal divisorIdeal markIdeal)
open Koala6978.Jet4 (polyToGeneric polyToGeneric_injective)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000 jetColumns8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000 layerNeed24000 jetColumns24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Case2C (BJHCap Chamber3)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen toGen_injective shape4_toGen GoodSurface2b
  orderAtPrimeGen orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_mul orderAtPrimeGen_pderiv_ge height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor IsKeptSurface genToGeo_toGen
  inBox_of_support_subset_cols)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont)
open Koala6978.Jet4.Subcase2bBudgets (RungNoAncTree checkRungZeroAncTree checkRungZeroAncLeaf_sound
  checkBankWeff bankCap rungZeroAncLeafCost
  treeR1_zeroAnc treeR1_zeroAnc_ok treeR2_zeroAnc treeR2_zeroAnc_ok)
open Koala6978.Jet4.Subcase2bBudgetsR3_76 (treeR3_zeroAnc_76 treeR3_zeroAnc_76_ok checkRungR3Tree76_sound)
open Koala6978.Jet4.Subcase2bSing (exists_bank_cut_of_not_kept separant_ne_zero_of_t_pos)
open Koala6978.Jet4.Subcase2bSingRung (treeNoMode3
  w17_extract_8K60_with_factors w17_extract_8K30_with_factors rung_zeroAnc_factor_bound_77 rung_mode2_split_77)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncLead (dvd_row4_of_toGen_dvd)
open Koala6978.Jet4.Subcase2bAncRow3 (isKeptSurface_of_geoKept_univ row2_factor_bound_77
  row3_R1_bound_77 row3_R2_bound_77 row3_R3_bound_77)
open Koala6978.Jet4.Subcase2bAncillaryCore (w17_extract_24K22_with_200_6976 minPrimes_card_le_mul_b
  exists_cut_of_not_kept_bank g230_dispatch_pnp_R1 g230_dispatch_np_R1
  g230_dispatch_pnp_R2 g230_dispatch_np_R2)
open Koala6978.Jet4.Subcase2bAncillaryCore2 (isPers24B_of_kept_24K22 g230_dispatch_p60_R2
  shrunk_m0_R1_bound_76 shrunk_m0_R2_bound_76)
open Koala6978.Jet4.Subcase2bGood2b (desc_of_minPrime_pair goodSurface2b_of_witness_le500)
open Koala6978.Jet4.Subcase2bGood2bDispatch (partition_surfaces_disj m0_dispatch_R3_good2b
  g230_dispatch_pnp_R3_good2b g230_dispatch_p30_R3_np_good2b g230_dispatch_not30_R3_good2b)
open scoped BigOperators Classical

/-! ### Section 1: Pure-Tree Mode-0 Box Check & Generic Helpers -/

private def checkTreeMode0InBox (Wmax bcap jcap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RungNoAncTree → Bool
  | _, _, _, _, _, _, .empty => true
  | b0, b1, j0, j1, t0, t1, .leaf mode _ _ _ =>
    if mode == 0 then
      let tj0 := max j0 (3 * t0)
      let tb1 := min b1 (Wmax - 7 * tj0)
      let tj1 := min j1 ((Wmax - max b0 1) / 7)
      let tt1 := min t1 (tj1 / 3)
      let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
      decide (308 < tb0 ∨ 129 < tj0 ∨ 43 < t0 ∨ (tb1 ≤ bcap ∧ tj1 ≤ jcap))
    else true
  | b0, b1, j0, j1, t0, t1, .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkTreeMode0InBox Wmax bcap jcap tb0 mid tj0 tj1 t0 tt1 lo &&
    checkTreeMode0InBox Wmax bcap jcap (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | b0, b1, j0, j1, t0, t1, .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 tj0 mid t0 tt1 lo &&
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | b0, b1, j0, j1, t0, t1, .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (Wmax - 7 * tj0)
    let tj1 := min j1 ((Wmax - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 tj0 tj1 t0 mid lo &&
    checkTreeMode0InBox Wmax bcap jcap tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

private theorem treeR1_noMode3 : treeNoMode3 treeR1_zeroAnc = true := by decide +kernel
private theorem treeR2_noMode3 : treeNoMode3 treeR2_zeroAnc = true := by decide +kernel

private theorem treeR1_mode0_inBox :
    checkTreeMode0InBox 1143 281 83 1 1122 3 163 1 54 treeR1_zeroAnc = true := by decide +kernel
private theorem treeR2_mode0_inBox :
    checkTreeMode0InBox 766 141 36 1 745 3 109 1 36 treeR2_zeroAnc = true := by decide +kernel

private theorem checkRungZeroAncTree_sound_full {Wmax rate bk_in sh_in bcap jcap : ℕ}
    {c_out : BJHCap} {lZ_out : ℕ} {mode0Only : Bool} (tr : RungNoAncTree)
    (hnm3 : treeNoMode3 tr = true) :
    ∀ b0 b1 j0 j1 t0 t1,
      checkRungZeroAncTree Wmax rate bk_in sh_in c_out lZ_out mode0Only b0 b1 j0 j1 t0 t1 tr = true →
      checkTreeMode0InBox Wmax bcap jcap b0 b1 j0 j1 t0 t1 tr = true →
      ∀ b j t, 1 ≤ t → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ Wmax →
        b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
        ∃ (tb0 tb1 tj0 tj1 tt0 tt1 mode bk M we : ℕ),
          tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
          tb1 ≤ Wmax ∧ tj1 ≤ Wmax / 7 ∧ 3 * tt1 ≤ tj1 ∧
          mode ≤ 2 ∧
          (mode = 0 → b ≤ 308 → j ≤ 129 → t ≤ 43 → b ≤ bcap ∧ j ≤ jcap) ∧
          (mode ≠ 0 → bk = bk_in ∧ 1 ≤ M ∧ 1 ≤ we ∧ checkBankWeff bk_in sh_in M we tb0 tj0 tt0 = true) ∧
          rungZeroAncLeafCost tb1 tj1 tt1 mode bk M we c_out lZ_out ≤ rate * (b + 7 * j) := by
  induction tr with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 hchk _ b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold checkRungZeroAncTree at hchk; simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk; omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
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
    have hm0_imp : mode = 0 → b ≤ 308 → j ≤ 129 → t ≤ 43 → b ≤ bcap ∧ j ≤ jcap := by
      intro hm_eq hb308 hj129 ht43
      unfold checkTreeMode0InBox at hm0
      simp only [hm_eq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hm0
      rcases hm0 with h | h | h | h <;> omega
    exact ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, bk, M, we,
      hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, ht0, hbox.2.2.2.2.2,
      by omega, by omega, by omega,
      hm2, hm0_imp, fun h0 => hl.2.2.1 h0 (by omega), hl.2.2.2⟩
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    unfold checkTreeMode0InBox at hm0; simp only [Bool.and_eq_true] at hm0
    by_cases hle : b ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 hm0.1 b j t ht1 h3t h2b hW (by omega) hle (by omega) (by omega) ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 hm0.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    unfold checkTreeMode0InBox at hm0; simp only [Bool.and_eq_true] at hm0
    by_cases hle : j ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 hm0.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) hle ht0 (by omega)
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 hm0.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 (by omega)
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 hchk hm0 b j t ht1 h3t h2b hW hb0 hb1 hj0 hj1 ht0 ht1'
    unfold treeNoMode3 at hnm3; simp only [Bool.and_eq_true] at hnm3
    unfold checkRungZeroAncTree at hchk; simp only [Bool.and_eq_true] at hchk
    unfold checkTreeMode0InBox at hm0; simp only [Bool.and_eq_true] at hm0
    by_cases hle : t ≤ mid
    · exact ihlo hnm3.1 _ _ _ _ _ _ hchk.1 hm0.1 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) ht0 hle
    · exact ihhi hnm3.2 _ _ _ _ _ _ hchk.2 hm0.2 b j t ht1 h3t h2b hW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem shape_eq_of_associated_toGen_r {F G : Row 4}
    (hF0 : F ≠ 0) (hass : Associated (toGen F) (toGen G)) : shape F = shape G := by
  obtain ⟨u, hu⟩ := hass
  have h1sh : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
    have h1 : (1 : GenJets) = toGen 1 := (map_one toGen).symm
    rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
  have hu_sh : shape4 (u : GenJets) = ⟨0, 0, 0⟩ := by
    have hinv := shape4_mul_eq (k := GenericField) u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, h1sh] at hinv
    rcases ha : shape4 (u : GenJets) with ⟨ub, uj, ut⟩
    rw [ha] at hinv; dsimp only at hinv
    have h1 : ub = 0 := by omega
    have h2 : uj = 0 := by omega
    have h3 : ut = 0 := by omega
    subst h1 h2 h3; rfl
  have hm := shape4_mul_eq (k := GenericField)
    (fun h => hF0 (toGen_injective (h.trans (map_zero _).symm))) u.ne_zero
  rw [hu, shape4_toGen, shape4_toGen, hu_sh] at hm
  rcases h1 : shape F with ⟨fb, fj, ft⟩; rcases h2 : shape G with ⟨gb, gj, gt⟩
  rw [h1, h2] at hm; dsimp only at hm
  have h1' : fb = gb := by omega
  have h2' : fj = gj := by omega
  have h3' : ft = gt := by omega
  subst h1' h2' h3'; rfl

private theorem mem_ideal_iff_of_associated_toGen {F G : Row 4}
    (hass : Associated (toGen F) (toGen G)) (W : Ideal GeoJets) :
    toGeneric F ∈ W ↔ toGeneric G ∈ W := by
  obtain ⟨u, hu⟩ := hass
  constructor
  · intro hF
    have h1 : toGeneric G = toGeneric F * genToGeo (u : GenJets) := by
      rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, map_mul]
    rw [h1]; exact W.mul_mem_right _ hF
  · intro hG
    have h1 : toGeneric F = toGeneric G * genToGeo (u⁻¹ : GenJetsˣ) := by
      rw [← genToGeo_toGen, ← genToGeo_toGen, ← hu, ← map_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [h1]; exact W.mul_mem_right _ hG

private theorem atJet_zero_of_orderAt_pos {P : Row 4} {S : Polynomial Geom} {r : ℕ}
    (hr : 1 ≤ r) (hord : OrderAt P S r) : atJet P S = 0 := by
  have hev : ∀ Q : Row 4, atJet Q S = (K1_13.shiftJet Q S).coeff 0 := fun Q => by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    induction Q using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, atJet]
    | add p q ihp ihq => simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢; rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢; rw [ih]
  rw [hev P]; by_contra hne
  have hm := hord 0 (MvPolynomial.mem_support_iff.mpr hne)
  simp at hm; omega

private theorem list_toFinset_sum_le {α : Type*} [DecidableEq α] (ls : List α) (f : α → ℕ) :
    (∑ x ∈ ls.toFinset, f x) ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private theorem dedup_used_w17_le {Gset : Finset (Row 4)} {ls : List (Row 4)}
    (hG_pw : ∀ G₁ ∈ Gset, ∀ G₂ ∈ Gset, G₁ ≠ G₂ → ¬ Associated (toGen G₁) (toGen G₂))
    (hls_irr : ∀ F ∈ ls, Irreducible F)
    (w17 : Row 4 → ℕ) (hw17_eq : ∀ F G, shape F = shape G → w17 F = w17 G) :
    let Used := Gset.filter fun G => ∃ F ∈ ls, Associated (toGen F) (toGen G)
    (∑ G ∈ Used, w17 G) ≤ (ls.map w17).sum := by
  intro Used
  have hex : ∀ G ∈ Used, ∃ F ∈ ls.toFinset, Associated (toGen F) (toGen G) ∧ w17 F = w17 G := fun G hG => by
    obtain ⟨F, hF, hass⟩ := (Finset.mem_filter.mp hG).2
    exact ⟨F, List.mem_toFinset.mpr hF, hass, hw17_eq F G (shape_eq_of_associated_toGen_r (hls_irr F hF).ne_zero hass)⟩
  let φ : Row 4 → Row 4 := fun G => if h : G ∈ Used then Classical.choose (hex G h) else G
  have hφ_mem : ∀ G ∈ Used, φ G ∈ ls.toFinset := fun G hG => by
    dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).1
  have hφ_w : ∀ G ∈ Used, w17 (φ G) = w17 G := fun G hG => by
    dsimp only [φ]; rw [dite_eq_left hG]; exact (Classical.choose_spec (hex G hG)).2.2
  have hφ_inj : Set.InjOn φ Used := fun G₁ h1 G₂ h2 heq => by
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    by_contra hne
    have ha1 : Associated (toGen (φ G₁)) (toGen G₁) := by
      dsimp only [φ]; rw [dite_eq_left h1']; exact (Classical.choose_spec (hex G₁ h1')).2.1
    have ha2 : Associated (toGen (φ G₂)) (toGen G₂) := by
      dsimp only [φ]; rw [dite_eq_left h2']; exact (Classical.choose_spec (hex G₂ h2')).2.1
    rw [heq] at ha1
    exact hG_pw G₁ (Finset.mem_filter.mp h1').1 G₂ (Finset.mem_filter.mp h2').1 hne (ha1.symm.trans ha2)
  have hsum_img : ∑ G ∈ Used, w17 G = ∑ F ∈ Used.image φ, w17 F := by
    rw [Finset.sum_image hφ_inj]; exact Finset.sum_congr rfl fun G hG => (hφ_w G hG).symm
  have hsub_img : Used.image φ ⊆ ls.toFinset := fun F hF => by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF; exact hφ_mem G hG
  exact hsum_img.le.trans ((Finset.sum_le_sum_of_subset hsub_img).trans (list_toFinset_sum_le ls w17))

private noncomputable def dedupAssoc : List (Row 4) → List (Row 4)
  | [] => []
  | F :: tl =>
    let rest := dedupAssoc tl
    if ∃ G ∈ rest, Associated (toGen F) (toGen G) then rest else F :: rest

private theorem dedupAssoc_subset (ls : List (Row 4)) : ∀ F ∈ dedupAssoc ls, F ∈ ls := by
  induction ls with
  | nil => simp [dedupAssoc]
  | cons a tl ih =>
    intro F hF; unfold dedupAssoc at hF; dsimp only at hF
    split_ifs at hF
    · exact List.mem_cons_of_mem a (ih F hF)
    · rcases List.mem_cons.mp hF with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih F h)

private theorem dedupAssoc_pairwise (ls : List (Row 4)) :
    (dedupAssoc ls).Pairwise fun A B => ¬ Associated (toGen A) (toGen B) := by
  induction ls with
  | nil => simp [dedupAssoc]
  | cons a tl ih =>
    unfold dedupAssoc; dsimp only
    split_ifs with h
    · exact ih
    · push Not at h
      exact List.pairwise_cons.mpr ⟨fun B hB => h B hB, ih⟩

private theorem dedupAssoc_exists (ls : List (Row 4)) :
    ∀ F ∈ ls, ∃ G ∈ dedupAssoc ls, Associated (toGen F) (toGen G) := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    intro F hF; unfold dedupAssoc; dsimp only
    rcases List.mem_cons.mp hF with rfl | htl
    · split_ifs with h
      · exact h
      · exact ⟨F, List.mem_cons_self, Associated.refl _⟩
    · obtain ⟨G, hG, hass⟩ := ih F htl
      split_ifs
      · exact ⟨G, hG, hass⟩
      · exact ⟨G, List.mem_cons_of_mem a hG, hass⟩

private theorem dedupAssoc_sum_le (ls : List (Row 4)) (f : Row 4 → ℕ) :
    ((dedupAssoc ls).map f).sum ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp [dedupAssoc]
  | cons a tl ih =>
    unfold dedupAssoc; dsimp only
    rw [List.map_cons, List.sum_cons]
    split_ifs
    · omega
    · rw [List.map_cons, List.sum_cons]; omega

private theorem list_pw_map_w17_le_finset {ls : List (Row 4)} {Gset : Finset (Row 4)}
    (hpw : ls.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hirr : ∀ F ∈ ls, Irreducible F)
    (hcov : ∀ F ∈ ls, ∃ G ∈ Gset, Associated (toGen F) (toGen G)) :
    (ls.map fun F => linWeight 1 7 0 (shape F)).sum ≤ ∑ G ∈ Gset, linWeight 1 7 0 (shape G) := by
  have hnodup : ls.Nodup :=
    hpw.imp fun hne heq => hne (by rw [heq])
  let φ : Row 4 → Row 4 := fun F => if h : F ∈ ls then Classical.choose (hcov F h) else F
  have hφ_mem : ∀ F ∈ ls.toFinset, φ F ∈ Gset := fun F hF => by
    have hFl := List.mem_toFinset.mp hF
    dsimp only [φ]; rw [dite_eq_left hFl]; exact (Classical.choose_spec (hcov F hFl)).1
  have hφ_ass : ∀ F ∈ ls.toFinset, Associated (toGen F) (toGen (φ F)) := fun F hF => by
    have hFl := List.mem_toFinset.mp hF
    dsimp only [φ]; rw [dite_eq_left hFl]; exact (Classical.choose_spec (hcov F hFl)).2
  have hφ_inj : Set.InjOn φ ls.toFinset := fun F₁ h1 F₂ h2 heq => by
    have h1' := List.mem_toFinset.mp (Finset.mem_coe.mp h1)
    have h2' := List.mem_toFinset.mp (Finset.mem_coe.mp h2)
    have hass : Associated (toGen F₁) (toGen F₂) :=
      (hφ_ass F₁ (Finset.mem_coe.mp h1)).trans (heq ▸ (hφ_ass F₂ (Finset.mem_coe.mp h2)).symm)
    by_contra hne
    rcases (List.pairwise_iff_forall_sublist.mp hpw) with _
    have hnot : ¬ Associated (toGen F₁) (toGen F₂) := by
      have aux : ∀ l : List (Row 4), l.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) →
          ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬ Associated (toGen x) (toGen y) := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          intro hp x hx y hy hxy
          rw [List.pairwise_cons] at hp
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · exact hp.1 y hy'
          · exact fun h => hp.1 x hx' h.symm
          · exact ih hp.2 x hx' y hy' hxy
      exact aux ls hpw F₁ h1' F₂ h2' hne
    exact hnot hass
  have hsum_eq : (ls.map fun F => linWeight 1 7 0 (shape F)).sum =
      ∑ F ∈ ls.toFinset, linWeight 1 7 0 (shape F) := by
    rw [List.sum_toFinset _ hnodup]
  rw [hsum_eq]
  have hsum_img : ∑ F ∈ ls.toFinset, linWeight 1 7 0 (shape F) =
      ∑ G ∈ ls.toFinset.image φ, linWeight 1 7 0 (shape G) := by
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [shape_eq_of_associated_toGen_r (hirr F (List.mem_toFinset.mp hF)).ne_zero (hφ_ass F hF)]
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset fun G hG => by
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG; exact hφ_mem F hF

private theorem list_filter_split_sum {α : Type*} (ls : List α) (p : α → Bool) (f : α → ℕ) :
    ((ls.filter p).map f).sum + ((ls.filter fun x => !p x).map f).sum = (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons] <;> omega

/-! ### Section 2: Unified `¬ IsKeptFactor B_230` Rung Factor Bound & `24K@1` Surface Finiteness -/

private theorem isMinimalPrime_intersection_of_height_two {F Q : Row 4}
    (hF : Irreducible F) (hndvd : ¬ F ∣ Q) {W : Ideal GeoJets}
    (hWp : W.IsPrime) (hWht : W.height = 2) (hFW : toGeneric F ∈ W) (hQW : toGeneric Q ∈ W) :
    (intersectionIdeal F Q).IsMinimalPrime W := by
  haveI : W.IsPrime := hWp
  have hle : intersectionIdeal F Q ≤ W := by
    rw [intersectionIdeal, Ideal.span_le]; intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact hFW
    · rw [Set.mem_singleton_iff.mp hx']; exact hQW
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
  have hPeq : P = W := by
    by_contra hne
    have hlt : P < W := lt_of_le_of_ne hPle hne
    haveI : P.IsPrime := hPmin.isPrime
    have hht_lt : P.height < W.height := Ideal.height_strict_mono_of_isPrime hlt
    rw [hPht, hWht] at hht_lt; exact lt_irrefl _ hht_lt
  exact hPeq ▸ hPmin

/-- For ANY irreducible `F : Row 4` with `1 ≤ (shape F).t` and `¬ IsKeptFactor B_24K1 (toGen F)`,
    ALL height-2 `B_24K1`-kept primes containing `F` lie in a finite set `S_F` of card `≤ b * 32160 + b * b`! -/
theorem kept_24K1_surfaces_on_factor_card_le {Γ : Finset K} {s : K → Polynomial K}
    (B_24K1 : Bank4Data Γ s) (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (ht_lt : (shape F).t < K1.p)
    (hnot1 : ¬ IsKeptFactor B_24K1 (toGen F)) :
    ∃ S_F : Finset (Ideal GeoJets),
      S_F.card ≤ (shape F).b * 32160 + (shape F).b * (shape F).b ∧
      (∀ W ∈ S_F, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W) ∧
      ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsKeptSurface B_24K1 W →
        toGeneric F ∈ W → W ∈ S_F := by
  classical
  obtain ⟨r, k, Q_F, hr, hk, hQ0, hQbox, hndvd, _, _, ⟨u, hu0, huU⟩⟩ :=
    Koala6978.Jet4.Subcase2bSing.exists_bank_cut_of_not_kept B_24K1 F hF_gen hnot1
  have hndvd_row : ¬ F ∣ Q_F := fun ⟨R, hR⟩ => hndvd ⟨toGen R, by rw [hR, map_mul]⟩
  have hsep_ne : separant F ≠ 0 := separant_ne_zero_of_t_pos ht1 ht_lt
  have hndvd_sep : ¬ F ∣ separant F := by
    intro ⟨R, hR⟩
    have hR0 : R ≠ 0 := fun h0 => hsep_ne (by rw [hR, h0, mul_zero])
    have hdeg := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hF.ne_zero hR0
    rw [← hR] at hdeg
    have h1 := (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).2.2
    dsimp only [shape] at h1 hdeg ht1 ⊢; omega
  let S_F := ((intersectionIdeal F Q_F).minimalPrimesFinset ∪ (intersectionIdeal F (separant F)).minimalPrimesFinset).filter
    fun W => W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W
  have hS_card : S_F.card ≤ (shape F).b * 32160 + (shape F).b * (shape F).b := by
    have h1 := minPrimes_card_le_mul_b hF ht1 hndvd_row
    have h2 := minPrimes_card_le_mul_b hF ht1 hndvd_sep
    have hQb : (shape Q_F).b ≤ 32160 := by rw [h1_box] at hQbox; exact hQbox.1
    have hsb : (shape (separant F)).b ≤ (shape F).b :=
      (Koala6978.Jet4.Subcase2bSing.shape_separant_le (⟨le_rfl, le_rfl, le_rfl⟩ : InBox (shape F) (shape F))).1.trans (Nat.sub_le _ _)
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans (Nat.mul_le_mul_left _ hQb)) (h2.trans (Nat.mul_le_mul_left _ hsb))))
  refine ⟨S_F, hS_card, fun W hW => (Finset.mem_filter.mp hW).2, fun W hWp hWht hWk hFW => ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, hWp, hWht, hWk⟩
  by_cases hsepW : toGeneric (separant F) ∈ W
  · exact Finset.mem_union_right _ (Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hndvd_sep hWp hWht hFW hsepW))
  · refine Finset.mem_union_left _ ?_
    haveI : W.IsPrime := hWp
    haveI : (W.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo W
    have hht2 : (W.comap genToGeo).height = 2 := by rw [height_comap_genToGeo_eq hWp, hWht]
    have hQgen0 : toGen Q_F ≠ 0 := fun h => hQ0 (toGen_injective (h.trans (map_zero _).symm))
    have hCu : u • toGen (F ^ k * Q_F) = MvPolynomial.C u * (toGen F ^ k * toGen Q_F) := by
      rw [← MvPolynomial.C_mul', map_mul, map_pow]
    have hprod_ne0 : u • toGen (F ^ k * Q_F) ≠ 0 := by
      rw [hCu]
      exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hu0) (mul_ne_zero (pow_ne_zero k hF_gen.ne_zero) hQgen0)
    have hord_prod : r - B_24K1.shift ≤ orderAtPrimeGen (W.comap genToGeo) (u • toGen (F ^ k * Q_F)) :=
      orderAtPrimeGen_ge_of_mem_symPow _ (r - B_24K1.shift) _ hprod_ne0 (hWk r hr _ huU inferInstance)
    have hord_Cu : orderAtPrimeGen (W.comap genToGeo) (MvPolynomial.C u) = 0 :=
      orderAtPrimeGen_zero_of_not_mem _ (fun h =>
        (Ideal.comap_isPrime genToGeo W).ne_top
          ((W.comap genToGeo).eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C)))
    rw [hCu, orderAtPrimeGen_mul _ hht2 (MvPolynomial.C_ne_zero.mpr hu0) (mul_ne_zero (pow_ne_zero k hF_gen.ne_zero) hQgen0),
      hord_Cu, zero_add, orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hF_gen.ne_zero) hQgen0] at hord_prod
    have hord_pow : ∀ m : ℕ, orderAtPrimeGen (W.comap genToGeo) (toGen F ^ m) = m * orderAtPrimeGen (W.comap genToGeo) (toGen F) := by
      intro m; induction m with
      | zero =>
        simp only [pow_zero, zero_mul]
        exact orderAtPrimeGen_zero_of_not_mem _ (Ideal.comap_isPrime genToGeo W).one_notMem
      | succ m ih =>
        rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hF_gen.ne_zero) hF_gen.ne_zero, ih]; ring
    have hordF1 : orderAtPrimeGen (W.comap genToGeo) (toGen F) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hpd_eq : MvPolynomial.pderiv (3 : Fin 4) (toGen F) = toGen (separant F) := by
        ext m; simp [toGen, separant, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
      have hsep_gen0 : toGen (separant F) ≠ 0 := fun h => hsep_ne (toGen_injective (h.trans (map_zero _).symm))
      have h1 := orderAtPrimeGen_pderiv_ge (W.comap genToGeo) 3 hF_gen.ne_zero (hpd_eq ▸ hsep_gen0)
      rw [hpd_eq] at h1
      have h0 := orderAtPrimeGen_zero_of_not_mem (W.comap genToGeo) (show toGen (separant F) ∉ W.comap genToGeo by
        simpa only [Ideal.mem_comap, genToGeo_toGen] using hsepW)
      omega
    have hordQ_pos : 1 ≤ orderAtPrimeGen (W.comap genToGeo) (toGen Q_F) := by
      rw [hord_pow k] at hord_prod
      have hkm : k * orderAtPrimeGen (W.comap genToGeo) (toGen F) ≤ k * 1 := Nat.mul_le_mul_left k hordF1
      omega
    have hQW : toGeneric Q_F ∈ W := by
      by_contra hnot
      have h0 := orderAtPrimeGen_zero_of_not_mem (W.comap genToGeo) (show toGen Q_F ∉ W.comap genToGeo by
        simpa only [Ideal.mem_comap, genToGeo_toGen] using hnot)
      omega
    exact Ideal.mem_minimalPrimesFinset.mpr
      (isMinimalPrime_intersection_of_height_two hF hndvd_row hWp hWht hFW hQW)

/-- Unified handler for ANY `1 ≤ t`, `¬ IsKeptFactor B_230` factor `F` on `R1`, `R2`, or `R3`! -/
private theorem nonG230_rung_factor_bound {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_in B_out : Bank4Data Γ s) (bk_in sh_in Wmax rate bcap jcap : ℕ) {c_out : BJHCap}
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (hBin_b : B_in.box.b = (bankCap bk_in).1) (hBin_j : B_in.box.j = (bankCap bk_in).2.1)
    (hBin_ch : B_in.box.j ≤ B_in.box.b) (hBin_pos : 1 ≤ B_in.box.b ∧ 1 ≤ B_in.box.j)
    (hBin_cap : B_in.box.b ≤ 35000 ∧ B_in.box.j ≤ 15000)
    (hBin_sym_pos : 0 < B_in.symCount) (hBin_sh : B_in.shift = sh_in)
    (hBin_need_lt : B_in.layerNeed - B_in.shift * B_in.symCount ≤ 400 * B_in.symCount)
    (hBin_weff : ∀ M we b0 j0 t0, checkBankWeff bk_in sh_in M we b0 j0 t0 = true →
      Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t b0 j0 t0 B_in.symCount
        (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true)
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : 1 ≤ c_out.1 ∧ 1 ≤ c_out.2.1)
    (hc_out_b : c_out.1 ≤ 35000) (hc_out_j : c_out.2.1 ≤ 15000) (hBout_sh : B_out.shift ≤ 100)
    (hWmax_cap : Wmax ≤ 1143)
    (tr : RungNoAncTree) (hnm3 : treeNoMode3 tr = true)
    (htr_ok : checkRungZeroAncTree Wmax rate bk_in sh_in c_out (B_out.shift + 1) false 1 (Wmax - 21) 3 (Wmax / 7) 1 (Wmax / 21) tr = true)
    (hm0_ok : checkTreeMode0InBox Wmax bcap jcap 1 (Wmax - 21) 3 (Wmax / 7) 1 (Wmax / 21) tr = true)
    (hshrunk : ∀ {F₀ : Row 4}, Irreducible F₀ → Irreducible (toGen F₀) → 1 ≤ (shape F₀).t →
      (shape F₀).b ≤ bcap → (shape F₀).j ≤ jcap →
      (∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F₀ ∣ P) →
      ¬ IsKeptFactor B_230 (toGen F₀) →
      (∀ γ ∈ Γ_F, atJet F₀ (extend (s γ)) = 0) →
      (∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_out W → ¬ W ≤ markIdeal (extend (s γ))) →
      Γ_F.card ≤ rate * ((shape F₀).b + 7 * (shape F₀).j))
    {Q_230 : Row 4} (hQ230_ne0 : Q_230 ≠ 0) (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hWle : (shape F).b + 7 * (shape F).j ≤ Wmax)
    (T_in : Finset (Ideal GeoJets))
    (hT_in : ∀ ZP ∈ T_in, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_in ZP ∧ ¬ IsKeptSurface B_out ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_in, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)))
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_out W → ¬ (W ≤ markIdeal (extend (s γ))))
    (hnot_out_geo : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_out W → ¬ (W ≤ markIdeal (extend (s γ)))) :
    Γ_F.card ≤ rate * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  obtain ⟨tb0, tb1, tj0, tj1, tt0, tt1, mode, bk, M, we,
    hb0', hb1', hj0', hj1', ht0', ht1'', htb1_cap, htj1_cap, h3tt1, hmd, hm0_imp, hfail, hcost⟩ :=
    checkRungZeroAncTree_sound_full tr hnm3 1 (Wmax - 21) 3 (Wmax / 7) 1 (Wmax / 21) htr_ok hm0_ok
      (shape F).b (shape F).j (shape F).t ht1 h3t hjt hWle hb1 (by omega) (by omega) (by omega) ht1 (by omega)
  have hfail_run : mode ≠ 0 → 1 ≤ M ∧ 1 ≤ we ∧
      Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff B_in.box.b B_in.box.j B_in.box.t tb0 tj0 tt0 B_in.symCount
        (B_in.layerNeed - B_in.shift * B_in.symCount) M we = true := fun h0 => by
    obtain ⟨_, hM, hwe, hchk⟩ := hfail h0
    exact ⟨hM, hwe, hBin_weff M we tb0 tj0 tt0 hchk⟩
  have hcost_bk : rungZeroAncLeafCost tb1 tj1 tt1 mode bk_in M we c_out (B_out.shift + 1) ≤
      rate * ((shape F).b + 7 * (shape F).j) := by
    by_cases h0 : mode = 0
    · subst h0; exact hcost
    · rw [(hfail h0).1] at hcost; exact hcost
  by_cases hdvd230 : F ∣ Q_230
  · -- Replace `F` with its associated representative `F₀ ∈ facs` (so `(F₀, separant F₀) ∈ BadPairs`)!
    obtain ⟨F₀, hF₀_mem, hass, hsep_bad⟩ := hfacs_cov F hF hF_gen ht1 hdvd230
    have hF₀_sp := hfacs_spec F₀ hF₀_mem
    have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_gen
    have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF.ne_zero hass
    have hnot230_0 : ¬ IsKeptFactor B_230 (toGen F₀) := fun hk => hnot230 fun r hr P hP =>
      (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
    have hF₀_box230 : (shape F₀).b ≤ 308 ∧ (shape F₀).j ≤ 129 ∧ (shape F₀).t ≤ 43 := by
      obtain ⟨R, hR⟩ := hF₀_sp.2.2
      by_cases hR0 : R = 0
      · subst hR0; simp at hR; exact absurd hR hQ230_ne0
      · have hmul := shape4_mul_eq (k := GenericField) hF₀_gen.ne_zero
          (fun h => hR0 (toGen_injective (h.trans (map_zero _).symm)))
        rw [← map_mul, ← hR, shape4_toGen, shape4_toGen, shape4_toGen] at hmul
        have h1 := hQ230_box.1; have h2 := hQ230_box.2.1; have h3 := hQ230_box.2.2; dsimp only at h1 h2 h3
        exact ⟨by omega, by omega, by omega⟩
    let T_F := T_in.filter fun ZP => toGeneric F₀ ∈ ZP
    have hTF_q230 : ∀ ZP ∈ T_F, toGeneric Q_230 ∈ ZP := fun ZP hZP => by
      obtain ⟨R, hR⟩ := hF₀_sp.2.2
      rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
      exact ZP.mul_mem_right _ (Finset.mem_filter.mp hZP).2
    have hcov₀ : ∀ γ ∈ Γ_F, ∃ ZP ∈ T_F, toGeneric F₀ ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ)) := fun γ hγ => by
      obtain ⟨ZP, hZin, hFZ, hZle⟩ := hcov γ hγ
      have hF₀Z : toGeneric F₀ ∈ ZP := (mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ
      exact ⟨ZP, Finset.mem_filter.mpr ⟨hZin, hF₀Z⟩, hF₀Z, hZle⟩
    by_cases hex_ndvd : ∃ r ∈ Finset.Icc 1 B_230.maxOrder, ∃ P ∈ B_230.U r, ¬ toGen F₀ ∣ P
    · -- Branch B1: `∃ P ∈ B_230.U r, ¬ toGen F₀ ∣ P` → `Q_F` vanishes on ALL `γ ∈ Γ`!
      obtain ⟨r, hr, P, hPU, hndvdP⟩ := hex_ndvd
      have hP0 : P ≠ 0 := fun h0 => hndvdP (h0 ▸ dvd_zero _)
      obtain ⟨Q_F, _, hQsupp, ⟨c, hc0, hQgen⟩, hQord⟩ := B_230.hclear r hr P hPU hP0
      have hQF_box : InBox (shape Q_F) ⟨308, 129, 43⟩ := h230_box ▸ inBox_of_support_subset_cols B_230 (hQsupp ▸ B_230.hsupp r hr P hPU)
      have hQF_ndvd : ¬ F₀ ∣ Q_F := fun ⟨R, hR⟩ => by
        have h1 : toGen F₀ ∣ toGen Q_F := ⟨toGen R, by rw [hR, map_mul]⟩
        rw [hQgen] at h1
        have hCu : IsUnit (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) :=
          (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff (algebraMap (Polynomial Geom) GenericField)
            (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc0)).map MvPolynomial.C
        exact hndvdP (hCu.dvd_mul_left.mp h1)
      have hQF_on : ∀ γ ∈ Γ, atJet Q_F (extend (s γ)) = 0 := fun γ hγ =>
        atJet_zero_of_orderAt_pos (Finset.mem_Icc.mp hr).1 (hQord γ hγ)
      have hrun := rung_zeroAnc_factor_bound_77 hm hsub B_in B_out bk_in hBin_b hBin_j hBin_ch hBin_pos hBin_cap
        hBin_sym_pos hBin_need_lt hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
        hQF_box BadPairs hBad hnot_g2 hF₀_sp.1 hF₀_gen hQF_ndvd
        (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
        ⟨hsh_eq ▸ hb1', hsh_eq ▸ hj1', hsh_eq ▸ ht1''⟩ ⟨hsh_eq ▸ hb0', hsh_eq ▸ hj0', hsh_eq ▸ ht0'⟩
        (hsh_eq ▸ ht1) (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
        T_F (fun ZP hZP => let h := hT_in ZP (Finset.mem_filter.mp hZP).1;
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2 (hTF_q230 ZP hZP)⟩)
        hcov₀ hnot_out hmd ⟨fun _ => hQF_on, fun _ => Or.inl hQF_on⟩ hfail_run
      exact hrun.trans hcost_bk
    · -- Branch B2: `∀ r ∈ Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F₀ ∣ P`!
      push Not at hex_ndvd
      by_cases hm0 : mode = 0
      · have hcap_0 := hm0_imp hm0 (hsh_eq ▸ hF₀_box230.1) (hsh_eq ▸ hF₀_box230.2.1) (hsh_eq ▸ hF₀_box230.2.2)
        have hon₀ : ∀ γ ∈ Γ_F, atJet F₀ (extend (s γ)) = 0 := fun γ hγ => by
          obtain ⟨ZP, _, hF₀Z, hZle⟩ := hcov₀ γ hγ; exact K1_13_6_1.mem_markIdeal.mp (hZle hF₀Z)
        have hres := hshrunk hF₀_sp.1 hF₀_gen (hsh_eq ▸ ht1) (hsh_eq ▸ hcap_0.1) (hsh_eq ▸ hcap_0.2)
          hex_ndvd hnot230_0 hon₀ hnot_out_geo
        rwa [← hsh_eq] at hres
      · obtain ⟨Q_F, hQF_ndvd, hQF_b, hQF_j, hQF_ord⟩ := exists_cut_of_not_kept_bank B_230 hF₀_gen hnot230_0
        rw [h230_box] at hQF_b hQF_j; dsimp only at hQF_b hQF_j; rw [h230_sh] at hQF_ord
        have hQF_t : (shape Q_F).t ≤ 43 := by
          have h3 := shape4_three_t_le_j (toGen Q_F); rw [shape4_toGen] at h3; omega
        have hQF_reg : ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → atJet Q_F (extend (s γ)) = 0 :=
          fun γ hγ hs => atJet_zero_of_orderAt_pos le_rfl (hQF_ord γ hγ hs)
        have hrun := rung_zeroAnc_factor_bound_77 hm hsub B_in B_out bk_in hBin_b hBin_j hBin_ch hBin_pos hBin_cap
          hBin_sym_pos hBin_need_lt hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
          (⟨hQF_b, hQF_j, hQF_t⟩ : InBox (shape Q_F) ⟨308, 129, 43⟩)
          BadPairs hBad hnot_g2 hF₀_sp.1 hF₀_gen hQF_ndvd
          (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
          ⟨hsh_eq ▸ hb1', hsh_eq ▸ hj1', hsh_eq ▸ ht1''⟩ ⟨hsh_eq ▸ hb0', hsh_eq ▸ hj0', hsh_eq ▸ ht0'⟩
          (hsh_eq ▸ ht1) (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
          T_F (fun ZP hZP => let h := hT_in ZP (Finset.mem_filter.mp hZP).1;
            ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2 (hTF_q230 ZP hZP)⟩)
          hcov₀ hnot_out hmd ⟨fun h0 => absurd h0 hm0, fun _ => Or.inr ⟨hsep_bad, hQF_reg⟩⟩ hfail_run
        exact hrun.trans hcost_bk
  · -- Branch A: `¬ F ∣ Q_230` — call `rung_zeroAnc_factor_bound_77` directly with `Q_230`!
    have hrun := rung_zeroAnc_factor_bound_77 hm hsub B_in B_out bk_in hBin_b hBin_j hBin_ch hBin_pos hBin_cap
      hBin_sym_pos hBin_need_lt hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hc_out_b hc_out_j hBout_sh
      hQ230_box BadPairs hBad hnot_g2 hF hF_gen hdvd230
      (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
      ⟨hb1', hj1', ht1''⟩ ⟨hb0', hj0', ht0'⟩ ht1 (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
      T_in hT_in hcov hnot_out hmd ⟨fun _ => hQ230_on, fun _ => Or.inl hQ230_on⟩ hfail_run
    exact hrun.trans hcost_bk

/-! ### Section 3: Rung 1 Dispatcher (`T_8K60 → T_8K30`) -/

private theorem card_le_list_sum_biUnion {α β : Type*} [DecidableEq β]
    (ls : List α) (S : Finset β) (f : α → Finset β)
    (hcov : ∀ x ∈ S, ∃ a ∈ ls, x ∈ f a) :
    S.card ≤ (ls.map fun a => (f a).card).sum := by
  have hsub : S ⊆ ls.toFinset.biUnion f := fun x hx => by
    obtain ⟨a, ha, hfa⟩ := hcov x hx
    exact Finset.mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, hfa⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (list_toFinset_sum_le ls fun a => (f a).card))

private theorem list_sum_le_of_forall {α : Type*} (ls : List α) (f g : α → ℕ)
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem list_map_mul_sum {α : Type*} (ls : List α) (c : ℕ) (f : α → ℕ) :
    (ls.map fun x => c * f x).sum = c * (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_map_add_sum {α : Type*} (ls : List α) (f g : α → ℕ) :
    (ls.map fun x => f x + g x).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_filter_ite {α : Type*} (ls : List α) (p : α → Bool) (f : α → ℕ) :
    (ls.map fun x => if p x then f x else 0).sum = ((ls.filter p).map f).sum := by
  induction ls with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, hp,
      ↓reduceIte, Bool.false_eq_true, zero_add, ih]

theorem rung1_dispatch_76 {w_msg : I → K} {Γ Γ_R1 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_R1 ⊆ Γ)
    (B_230 B_PR0 B_8K60 B_8K30 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_cols : B_8K60.cols = jetColumns8000)
    (h60_sym : B_8K60.symCount = symCount8000) (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    {Q_230 : Row 4} (hQ230_ne0 : Q_230 ≠ 0) (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs)
    (hnot_g2 : ∀ γ ∈ Γ_R1, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (K_fac : List (Row 4))
    (hK_irr : ∀ F ∈ K_fac, Irreducible F ∧ Irreducible (toGen F))
    (hK_pw : K_fac.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK_kept : ∀ F ∈ K_fac, IsKeptFactor B_8K60 (toGen F))
    (hnot_K : ∀ γ ∈ Γ_R1, ∀ F ∈ K_fac, atJet F (extend (s γ)) ≠ 0)
    (hnot_PR : ∀ γ ∈ Γ_R1, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (G230_np : Finset (Row 4))
    (hG230_np_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → isPers24BShape2b (shape F).b (shape F).j (shape F).t = false →
      ∃ G ∈ G230_np, Associated (toGen F) (toGen G))
    (T_R1 : Finset (Ideal GeoJets))
    (hT_R1 : ∀ ZP ∈ T_R1, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_8K60 ZP ∧ ¬ IsKeptSurface B_8K30 ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov_R1 : ∀ γ ∈ Γ_R1, ∃ ZP ∈ T_R1, ZP ≤ markIdeal (extend (s γ)))
    (hnot_30 : ∀ γ ∈ Γ_R1, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_8K30 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_R1.card + 248000000000 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      141732000000000 + 33000000000 * ∑ G ∈ G230_np, linWeight 1 7 0 (shape G) := by
  classical
  have hnot_30_geo : ∀ γ ∈ Γ_R1, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_8K30 W → ¬ W ≤ markIdeal (extend (s γ)) := fun γ hγ W hWp hWht hgeo =>
    hnot_30 γ hγ W hWp hWht (isKeptSurface_of_geoKept_univ B_8K30
      (by rw [h30_box]; decide) (by rw [h30_sh, h30_sym, h30_need]; decide) hWp hWht hgeo)
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := w17_extract_8K60_with_factors B_8K60
    h60_box h60_cols h60_sym h60_need h60_sh T_R1 (fun ZP hZ => let h := hT_R1 ZP hZ; ⟨h.1, h.2.1, h.2.2.1⟩)
    K_fac hK_irr hK_pw hK_kept
  let fs_nd := dedupAssoc fs
  have hnd_sub := dedupAssoc_subset fs
  have hnd_pw := dedupAssoc_pairwise fs
  have hnd_irr : ∀ F ∈ fs_nd, Irreducible F ∧ Irreducible (toGen F) := fun F hF => hfs_irr F (hnd_sub F hF)
  have hnd_sum : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 1143 := by
    have h1 : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum ≤ (fs.map fun F => linWeight 1 7 0 (shape F)).sum :=
      dedupAssoc_sum_le fs (fun F => linWeight 1 7 0 (shape F))
    change (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 1143 at hfs_sum
    omega
  let Γ_of : Row 4 → Finset K := fun F =>
    Γ_R1.filter fun γ => ∃ ZP ∈ T_R1, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ))
  have hcov_nd : ∀ γ ∈ Γ_R1, ∃ F ∈ fs_nd, γ ∈ Γ_of F := fun γ hγ => by
    obtain ⟨ZP, hZT, hZle⟩ := hcov_R1 γ hγ
    rcases hfs_cov ZP hZT with ⟨F, hFK, hFZ⟩ | ⟨F, hFfs, hFZ⟩
    · exfalso; exact hnot_K γ hγ F hFK (K1_13_6_1.mem_markIdeal.mp (hZle hFZ))
    · obtain ⟨F', hF'nd, hass⟩ := dedupAssoc_exists fs F hFfs
      exact ⟨F', hF'nd, Finset.mem_filter.mpr ⟨hγ, ZP, hZT, (mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ, hZle⟩⟩
  let isNp : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
  have hper_F : ∀ F ∈ fs_nd, (Γ_of F).card ≤
      124000000000 * linWeight 1 7 0 (shape F) +
      if isNp F then 33000000000 * linWeight 1 7 0 (shape F) else 0 := by
    intro F hFnd
    have hF_ir := hnd_irr F hFnd
    have hFsub : Γ_of F ⊆ Γ := (Finset.filter_subset _ _).trans hsub
    have hFon : ∀ γ ∈ Γ_of F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
      obtain ⟨_, ZP, _, hFZ, hZle⟩ := Finset.mem_filter.mp hγ
      exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
    have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by
      unfold linWeight; simp
    have hFW : (shape F).b + 7 * (shape F).j ≤ 1143 := by
      have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
      rw [hw_eq] at h1; omega
    by_cases ht0 : (shape F).t = 0
    · by_cases hd2 : F.degreeOf 2 = 0
      · have h1 := row2_factor_bound_77 hm hFsub hF_ir.1 hF_ir.2 ht0 hd2 hFW hFon
        rw [hw_eq]; omega
      · obtain ⟨Γ_k, hksub, hcard, hcovk⟩ := row3_R1_bound_77 hm hFsub B_8K30
          (by rw [h30_box]) (by rw [h30_box]) h30_sh hF_ir.1 hF_ir.2 ht0 (by omega) hFW hFon
        have hemp : Γ_k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          obtain ⟨W, hWp, hWht, hWgeo, hWle⟩ := hcovk γ hγ
          exact hnot_30_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hWp hWht hWgeo hWle
        rw [hemp, Finset.sdiff_empty] at hcard
        rw [hw_eq]; omega
    · have ht1 : 1 ≤ (shape F).t := by omega
      by_cases hPR : IsKeptFactor B_PR0 (toGen F)
      · have hemp : Γ_of F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          exact hnot_PR γ (Finset.mem_filter.mp hγ).1 F hF_ir.1 hF_ir.2 ht1 hPR (hFon γ hγ)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · by_cases h230 : IsKeptFactor B_230 (toGen F)
        · by_cases hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true
          · obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_pnp_R1 hm hFsub B_PR0 B_8K30
              hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sh hF_ir.1 hF_ir.2 ht1 hpers hPR hFon
            have hemp : Γ_k = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
              obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
              have hW := hS W hWS
              exact hnot_30_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
            rw [hemp, Finset.sdiff_empty] at hcard
            rw [hw_eq]; omega
          · have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
              cases h : isPers24BShape2b (shape F).b (shape F).j (shape F).t <;> simp_all
            have hisNp : isNp F = true := by simp [isNp, ht1, h230, hnp]
            obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_np_R1 hm hFsub B_230 B_PR0 B_8K30
              h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sh
              hF_ir.1 hF_ir.2 ht1 h230 hnp hPR hFon
            have hemp : Γ_k = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
              obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
              have hW := hS W hWS
              exact hnot_30_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
            rw [hemp, Finset.sdiff_empty] at hcard
            rw [hisNp, ite_eq_left rfl, hw_eq]; omega
        · have hng := nonG230_rung_factor_bound hm hFsub B_230 B_8K60 B_8K30 1 60 1143 124000000000 281 83
            (c_out := (10667, 4667, 0)) h230_box h230_sh
            (by rw [h60_box]; rfl) (by rw [h60_box]; rfl) (by rw [h60_box]; decide)
            (by rw [h60_box]; decide) (by rw [h60_box]; decide)
            (by rw [h60_sym]; decide) h60_sh (by rw [h60_need, h60_sh, h60_sym]; decide)
            (fun M we b0 j0 t0 h => by rw [h60_box, h60_sym, h60_need, h60_sh]; exact h)
            (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
            (by decide) (by decide) (by rw [h30_sh]; decide) le_rfl
            treeR1_zeroAnc treeR1_noMode3 (by rw [h30_sh]; exact treeR1_zeroAnc_ok) treeR1_mode0_inBox
            (fun {F₀} hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno' =>
              shrunk_m0_R1_bound_76 hm hFsub B_230 B_8K30 h230_box h230_sh h30_box h30_sh
                hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno')
            hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad hfacs_spec hfacs_cov
            (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
            hF_ir.1 hF_ir.2 ht1 h230 hFW T_R1 hT_R1
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
            (fun γ hγ => hnot_30 γ (Finset.mem_filter.mp hγ).1)
            (fun γ hγ => hnot_30_geo γ (Finset.mem_filter.mp hγ).1)
          rw [hw_eq]; omega
  have hcard_le : Γ_R1.card ≤
      124000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      33000000000 * ((fs_nd.filter isNp).map fun F => linWeight 1 7 0 (shape F)).sum := by
    calc Γ_R1.card ≤ (fs_nd.map fun F => (Γ_of F).card).sum := card_le_list_sum_biUnion fs_nd Γ_R1 Γ_of hcov_nd
      _ ≤ (fs_nd.map fun F => 124000000000 * linWeight 1 7 0 (shape F) +
            if isNp F then 33000000000 * linWeight 1 7 0 (shape F) else 0).sum := list_sum_le_of_forall fs_nd _ _ hper_F
      _ = 124000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
          33000000000 * ((fs_nd.filter isNp).map fun F => linWeight 1 7 0 (shape F)).sum := by
        rw [list_map_add_sum, list_map_mul_sum, list_sum_filter_ite, list_map_mul_sum]
  have hnp_le : ((fs_nd.filter isNp).map fun F => linWeight 1 7 0 (shape F)).sum ≤
      ∑ G ∈ G230_np, linWeight 1 7 0 (shape G) :=
    list_pw_map_w17_le_finset (hnd_pw.filter isNp)
      (fun F hF => (hnd_irr F (List.mem_filter.mp hF).1).1)
      (fun F hF => by
        have hf := List.mem_filter.mp hF
        have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
          simpa [isNp] using hf.2
        exact hG230_np_cov F (hnd_irr F hf.1).1 (hnd_irr F hf.1).2 hsp.1 hsp.2.1 hsp.2.2)
  have h124 : 124000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      248000000000 * (K_fac.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 141732000000000 := by
    have hmul := Nat.mul_le_mul_left 124000000000 hnd_sum
    have : 124000000000 * 1143 = 141732000000000 := by norm_num
    omega
  have h33 := Nat.mul_le_mul_left 33000000000 hnp_le
  omega

/-! ### Section 4: Rung 2 Dispatcher (`T_8K30 → T_24K22`) -/

theorem rung2_dispatch_76 {w_msg : I → K} {Γ Γ_R2 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_R2 ⊆ Γ)
    (B_230 B_PR0 B_8K0 B_8K60 B_8K30 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_cols : B_8K30.cols = jetColumns8000)
    (h30_sym : B_8K30.symCount = symCount8000) (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sym : B_24K22.symCount = symCount24000)
    (h22_need : B_24K22.layerNeed = layerNeed24000_6976) (h22_sh : B_24K22.shift = 22)
    {Q_230 : Row 4} (hQ230_ne0 : Q_230 ≠ 0) (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs)
    (hPR_pair : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ F₀ Q_PR : Row 4, Associated (toGen F) (toGen F₀) ∧ Irreducible F₀ ∧
        (F₀, Q_PR) ∈ BadPairs ∧ (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hnot_g2 : ∀ γ ∈ Γ_R2, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (P8k30_rem : List (Row 4))
    (hP30_irr : ∀ F ∈ P8k30_rem, Irreducible F ∧ Irreducible (toGen F))
    (hP30_pw : P8k30_rem.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hP30_kept : ∀ F ∈ P8k30_rem, IsKeptFactor B_8K30 (toGen F))
    (hnot_P30 : ∀ γ ∈ Γ_R2, ∀ F ∈ P8k30_rem, atJet F (extend (s γ)) ≠ 0)
    (hnot_PR : ∀ γ ∈ Γ_R2, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (hnot_30_fac : ∀ γ ∈ Γ_R2, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_8K30 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (P60_G230 : Finset (Row 4))
    (hP60_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K60 (toGen F) →
      ¬ IsKeptFactor B_PR0 (toGen F) → ¬ IsKeptFactor B_8K30 (toGen F) →
      ∃ G ∈ P60_G230, Associated (toGen F) (toGen G))
    (T_R2 : Finset (Ideal GeoJets))
    (hT_R2 : ∀ ZP ∈ T_R2, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_8K30 ZP ∧ ¬ IsKeptSurface B_24K22 ZP ∧
      (toGeneric Q_230 ∈ ZP → ∀ g : Row 4, toGeneric g ∈ ZP → toGeneric (separant g) ∉ ZP → Invariant g ZP →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ ZP))
    (hcov_R2 : ∀ γ ∈ Γ_R2, ∃ ZP ∈ T_R2, ZP ≤ markIdeal (extend (s γ)))
    (hnot_22 : ∀ γ ∈ Γ_R2, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_24K22 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_R2.card + 438000000000 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      167754000000000 + 121000000000 * ∑ G ∈ P60_G230, linWeight 1 7 0 (shape G) := by
  classical
  have hnot_22_geo : ∀ γ ∈ Γ_R2, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsGeoKeptSurface B_24K22 W → ¬ W ≤ markIdeal (extend (s γ)) := fun γ hγ W hWp hWht hgeo =>
    hnot_22 γ hγ W hWp hWht (isKeptSurface_of_geoKept_univ B_24K22
      (by rw [h22_box]; decide) (by rw [h22_sh, h22_sym, h22_need]; decide) hWp hWht hgeo)
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := w17_extract_8K30_with_factors B_8K30
    h30_box h30_cols h30_sym h30_need h30_sh T_R2 (fun ZP hZ => let h := hT_R2 ZP hZ; ⟨h.1, h.2.1, h.2.2.1⟩)
    P8k30_rem hP30_irr hP30_pw hP30_kept
  let fs_nd := dedupAssoc fs
  have hnd_sub := dedupAssoc_subset fs
  have hnd_pw := dedupAssoc_pairwise fs
  have hnd_irr : ∀ F ∈ fs_nd, Irreducible F ∧ Irreducible (toGen F) := fun F hF => hfs_irr F (hnd_sub F hF)
  have hnd_sum : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 766 := by
    have h1 : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum ≤ (fs.map fun F => linWeight 1 7 0 (shape F)).sum :=
      dedupAssoc_sum_le fs (fun F => linWeight 1 7 0 (shape F))
    change (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
      2 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 766 at hfs_sum
    omega
  let Γ_of : Row 4 → Finset K := fun F =>
    Γ_R2.filter fun γ => ∃ ZP ∈ T_R2, toGeneric F ∈ ZP ∧ ZP ≤ markIdeal (extend (s γ))
  have hcov_nd : ∀ γ ∈ Γ_R2, ∃ F ∈ fs_nd, γ ∈ Γ_of F := fun γ hγ => by
    obtain ⟨ZP, hZT, hZle⟩ := hcov_R2 γ hγ
    rcases hfs_cov ZP hZT with ⟨F, hFK, hFZ⟩ | ⟨F, hFfs, hFZ⟩
    · exfalso; exact hnot_P30 γ hγ F hFK (K1_13_6_1.mem_markIdeal.mp (hZle hFZ))
    · obtain ⟨F', hF'nd, hass⟩ := dedupAssoc_exists fs F hFfs
      exact ⟨F', hF'nd, Finset.mem_filter.mpr ⟨hγ, ZP, hZT, (mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ, hZle⟩⟩
  let isP60g : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K60 (toGen F) ∧
      ¬ IsKeptFactor B_PR0 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F))
  have hper_F : ∀ F ∈ fs_nd, (Γ_of F).card ≤
      219000000000 * linWeight 1 7 0 (shape F) +
      if isP60g F then 121000000000 * linWeight 1 7 0 (shape F) else 0 := by
    intro F hFnd
    have hF_ir := hnd_irr F hFnd
    have hFsub : Γ_of F ⊆ Γ := (Finset.filter_subset _ _).trans hsub
    have hFon : ∀ γ ∈ Γ_of F, atJet F (extend (s γ)) = 0 := fun γ hγ => by
      obtain ⟨_, ZP, _, hFZ, hZle⟩ := Finset.mem_filter.mp hγ
      exact K1_13_6_1.mem_markIdeal.mp (hZle hFZ)
    have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by
      unfold linWeight; simp
    have hFW : (shape F).b + 7 * (shape F).j ≤ 766 := by
      have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
      rw [hw_eq] at h1; omega
    by_cases ht0 : (shape F).t = 0
    · by_cases hd2 : F.degreeOf 2 = 0
      · have h1 := row2_factor_bound_77 hm hFsub hF_ir.1 hF_ir.2 ht0 hd2 (by omega) hFon
        rw [hw_eq]; omega
      · obtain ⟨Γ_k, hksub, hcard, hcovk⟩ := row3_R2_bound_77 hm hFsub B_24K22 B_8K30
          (by rw [h22_box]) (by rw [h22_box]) h22_sh (by rw [h30_box]) (by rw [h30_box]) h30_sh
          hF_ir.1 hF_ir.2 ht0 (by omega) hFW hFon
        have hemp : Γ_k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          obtain ⟨W, hWp, hWht, hW22, _, hWle⟩ := hcovk γ hγ
          exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hWp hWht hW22 hWle
        rw [hemp, Finset.sdiff_empty] at hcard
        rw [hw_eq]; omega
    · have ht1 : 1 ≤ (shape F).t := by omega
      by_cases hPR : IsKeptFactor B_PR0 (toGen F)
      · have hemp : Γ_of F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
          exact hnot_PR γ (Finset.mem_filter.mp hγ).1 F hF_ir.1 hF_ir.2 ht1 hPR (hFon γ hγ)
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · by_cases h30 : IsKeptFactor B_8K30 (toGen F)
        · have hemp : Γ_of F = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
            exact hnot_30_fac γ (Finset.mem_filter.mp hγ).1 F hF_ir.1 hF_ir.2 ht1 h30 (hFon γ hγ)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · by_cases h230 : IsKeptFactor B_230 (toGen F)
          · obtain ⟨F₀, Q_PR, hass, hF₀_ir, hQpair, hQb, hQj, hQord⟩ := hPR_pair F hF_ir.1 hF_ir.2 ht1 h230 hPR
            have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
            have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
            have hF₀on : ∀ γ ∈ Γ_of F, atJet F₀ (extend (s γ)) = 0 := fun γ hγ => by
              obtain ⟨_, ZP, _, hFZ, hZle⟩ := Finset.mem_filter.mp hγ
              exact K1_13_6_1.mem_markIdeal.mp (hZle ((mem_ideal_iff_of_associated_toGen hass ZP).mp hFZ))
            have hnotPR₀ : ¬ IsKeptFactor B_PR0 (toGen F₀) := fun hk => hPR fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
            have hnot30₀ : ¬ IsKeptFactor B_8K30 (toGen F₀) := fun hk => h30 fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
            have h230₀ : IsKeptFactor B_230 (toGen F₀) := fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h230 r hr P hP)
            by_cases h60 : IsKeptFactor B_8K60 (toGen F)
            · have h60₀ : IsKeptFactor B_8K60 (toGen F₀) := fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h60 r hr P hP)
              have his60 : isP60g F = true := by simp [isP60g, ht1, h230, h60, hPR, h30]
              obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_p60_R2 hm hFsub B_PR0 B_8K0 B_8K60 B_8K30 B_24K22
                hPR_box hPR_sym hPR_need hPR_sh h80_box h80_sym h80_need h80_sh h60_box h60_sym h60_need h60_sh
                h30_box h30_sh h22_box h22_sh BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
                hF₀_ir hF₀_gen hQpair ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hFsub hγ) hs)
                (hsh_eq ▸ ht1) h60₀ hnotPR₀ hnot30₀ hF₀on
              have hemp : Γ_k = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
                obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
                have hW := hS W hWS
                exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
              rw [hemp, Finset.sdiff_empty, ← hsh_eq] at hcard
              rw [his60, ite_eq_left rfl, hw_eq]; omega
            · have hnot60₀ : ¬ IsKeptFactor B_8K60 (toGen F₀) := fun hk => h60 fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
              by_cases hpers : isPers24BShape2b (shape F₀).b (shape F₀).j (shape F₀).t = true
              · obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_pnp_R2 hm hFsub B_PR0 B_8K0 B_8K60 B_24K22
                  hPR_box hPR_sym hPR_need hPR_sh h80_box h80_sym h80_need h80_sh h60_box h60_sh h22_box h22_sh
                  BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
                  hF₀_ir hF₀_gen hQpair ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hFsub hγ) hs)
                  (hsh_eq ▸ ht1) hpers hnotPR₀ hnot60₀ hF₀on
                have hemp : Γ_k = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
                  obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
                  have hW := hS W hWS
                  exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
                rw [hemp, Finset.sdiff_empty, ← hsh_eq] at hcard
                rw [hw_eq]; omega
              · have hnp : isPers24BShape2b (shape F₀).b (shape F₀).j (shape F₀).t = false := by
                  cases h : isPers24BShape2b (shape F₀).b (shape F₀).j (shape F₀).t <;> simp_all
                obtain ⟨Γ_k, S_k, hksub, hcard, hS, hcovk⟩ := g230_dispatch_np_R2 hm hFsub B_230 B_PR0 B_8K0 B_8K60 B_24K22
                  h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh
                  h80_box h80_sym h80_need h80_sh h60_box h60_sh h22_box h22_sh
                  BadPairs hBad (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
                  hF₀_ir hF₀_gen hQpair ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hFsub hγ) hs)
                  (hsh_eq ▸ ht1) h230₀ hnp hnotPR₀ hnot60₀ hF₀on
                have hemp : Γ_k = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
                  obtain ⟨W, hWS, hWle⟩ := hcovk γ hγ
                  have hW := hS W hWS
                  exact hnot_22_geo γ (Finset.mem_filter.mp (hksub hγ)).1 W hW.1 hW.2.1 hW.2.2 hWle
                rw [hemp, Finset.sdiff_empty, ← hsh_eq] at hcard
                rw [hw_eq]; omega
          · have hng := nonG230_rung_factor_bound hm hFsub B_230 B_8K30 B_24K22 1 30 766 219000000000 141 36
              (c_out := (32160, 13920, 0)) h230_box h230_sh
              (by rw [h30_box]; rfl) (by rw [h30_box]; rfl) (by rw [h30_box]; decide)
              (by rw [h30_box]; decide) (by rw [h30_box]; decide)
              (by rw [h30_sym]; decide) h30_sh (by rw [h30_need, h30_sh, h30_sym]; decide)
              (fun M we b0 j0 t0 h => by rw [h30_box, h30_sym, h30_need, h30_sh]; exact h)
              (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
              (by decide) (by decide) (by rw [h22_sh]; decide) (by decide)
              treeR2_zeroAnc treeR2_noMode3 (by rw [h22_sh]; exact treeR2_zeroAnc_ok) treeR2_mode0_inBox
              (fun {F₀} hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno' =>
                shrunk_m0_R2_bound_76 hm hFsub B_230 B_24K22 h230_box h230_sh h22_box h22_sh
                  hF₀ hF₀g ht1' hb' hj' hall' hnot' hon' hno')
              hQ230_ne0 hQ230_box hQ230_on BadPairs facs hBad hfacs_spec hfacs_cov
              (fun γ hγ => hnot_g2 γ (Finset.mem_filter.mp hγ).1)
              hF_ir.1 hF_ir.2 ht1 h230 hFW T_R2 hT_R2
              (fun γ hγ => (Finset.mem_filter.mp hγ).2)
              (fun γ hγ => hnot_22 γ (Finset.mem_filter.mp hγ).1)
              (fun γ hγ => hnot_22_geo γ (Finset.mem_filter.mp hγ).1)
            rw [hw_eq]; omega
  have hcard_le : Γ_R2.card ≤
      219000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      121000000000 * ((fs_nd.filter isP60g).map fun F => linWeight 1 7 0 (shape F)).sum := by
    calc Γ_R2.card ≤ (fs_nd.map fun F => (Γ_of F).card).sum := card_le_list_sum_biUnion fs_nd Γ_R2 Γ_of hcov_nd
      _ ≤ (fs_nd.map fun F => 219000000000 * linWeight 1 7 0 (shape F) +
            if isP60g F then 121000000000 * linWeight 1 7 0 (shape F) else 0).sum := list_sum_le_of_forall fs_nd _ _ hper_F
      _ = 219000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
          121000000000 * ((fs_nd.filter isP60g).map fun F => linWeight 1 7 0 (shape F)).sum := by
        rw [list_map_add_sum, list_map_mul_sum, list_sum_filter_ite, list_map_mul_sum]
  have hp60_le : ((fs_nd.filter isP60g).map fun F => linWeight 1 7 0 (shape F)).sum ≤
      ∑ G ∈ P60_G230, linWeight 1 7 0 (shape G) :=
    list_pw_map_w17_le_finset (hnd_pw.filter isP60g)
      (fun F hF => (hnd_irr F (List.mem_filter.mp hF).1).1)
      (fun F hF => by
        have hf := List.mem_filter.mp hF
        have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K60 (toGen F) ∧
            ¬ IsKeptFactor B_PR0 (toGen F) ∧ ¬ IsKeptFactor B_8K30 (toGen F) := by
          simpa [isP60g] using hf.2
        exact hP60_cov F (hnd_irr F hf.1).1 (hnd_irr F hf.1).2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2)
  have h219 : 219000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      438000000000 * (P8k30_rem.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 167754000000000 := by
    have hmul := Nat.mul_le_mul_left 219000000000 hnd_sum
    have : 219000000000 * 766 = 167754000000000 := by norm_num
    omega
  have h121 := Nat.mul_le_mul_left 121000000000 hp60_le
  omega

/-! ### Section 5: Sequential `GoodSurface2b` Peeling & Rung 3 Dispatcher (`T_24K22 → T_24K1`) -/

private theorem maxPersistentB24B_antitone :
    ∀ j tj1 : ℕ, 3 ≤ j → j ≤ tj1 → tj1 ≤ 10 →
      Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B tj1 ≤
      Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j := by
  intro j tj1 hj1 hle hj2
  have h : (List.range 8).all (fun a => (List.range 8).all fun b =>
      decide (a ≤ b → Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (b + 3) ≤
        Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (a + 3))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp h (j - 3) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (tj1 - 3) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show j - 3 + 3 = j by omega, show tj1 - 3 + 3 = tj1 by omega] at h2
  exact h2 (by omega)

private theorem list_sum_filter_add_not {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.sum_cons]
      omega

/-- Sequential factor-by-factor `GoodSurface2b` peeler on `Γ_in`: guarantees automatic pairwise disjointness
    of `S_keep` and `Γ₂` across ALL peeled factors (reused in `PR0_fast`, `K_200`, and `R3` Phase 1)! -/
theorem seq_peel_good2b {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (B_24K1 : Bank4Data Γ s)
    (fs : List (Row 4)) (Γ_in : Finset K) (hsub : Γ_in ⊆ Γ)
    (cost scard : Row 4 → ℕ)
    (hstep : ∀ F ∈ fs, ∀ Γ_cur : Finset K, Γ_cur ⊆ Γ_in →
      (∀ γ ∈ Γ_cur, atJet F (extend (s γ)) = 0) →
      ∃ (Γ_k : Finset K) (S_k : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
        Γ_k ⊆ Γ_cur ∧ S_k.card ≤ scard F ∧ (Γ_cur \ Γ_k).card ≤ cost F ∧
        (S_k : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧ Γ_k = S_k.biUnion Γ₂ ∧
        ∀ W ∈ S_k, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧ toGeneric F ∈ W ∧
          Γ₂ W ⊆ Γ_k ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
          (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W)))) :
    ∃ (Γ_rem Γ_bad : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_rem ⊆ Γ_in ∧ Γ_bad ⊆ Γ_in ∧ Disjoint Γ_rem Γ_bad ∧
      (∀ γ ∈ Γ_rem, ∀ F ∈ fs, atJet F (extend (s γ)) ≠ 0) ∧
      S_keep.card ≤ (fs.map scard).sum ∧
      Γ_bad.card ≤ (fs.map cost).sum ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_in \ (Γ_rem ∪ Γ_bad) = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
        (∃ F ∈ fs, toGeneric F ∈ W) ∧ (Γ₂ W).Nonempty ∧
        Γ₂ W ⊆ Γ_in \ (Γ_rem ∪ Γ_bad) ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  induction fs generalizing Γ_in with
  | nil =>
    refine ⟨Γ_in, ∅, ∅, fun _ => ∅, Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _,
      fun _ _ _ h => absurd h List.not_mem_nil, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | cons F tl ih =>
    let Γ_F := Γ_in.filter fun γ => atJet F (extend (s γ)) = 0
    let Γ_next := Γ_in \ Γ_F
    obtain ⟨Γ_k1, S_k1, Γ₂_1, hk1_sub, hS1_card, hbad1_card, hdisj1, hcov1, hS1_spec⟩ :=
      hstep F List.mem_cons_self Γ_F (Finset.filter_subset _ _) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    let S_1 := S_k1.filter fun W => (Γ₂_1 W).Nonempty
    have hcov1' : Γ_k1 = S_1.biUnion Γ₂_1 := by
      ext γ; rw [hcov1]; simp only [Finset.mem_biUnion, S_1, Finset.mem_filter]
      exact ⟨fun ⟨W, hW, hγ⟩ => ⟨W, ⟨hW, ⟨γ, hγ⟩⟩, hγ⟩, fun ⟨W, ⟨hW, _⟩, hγ⟩ => ⟨W, hW, hγ⟩⟩
    obtain ⟨Γ_rem, Γ_bad2, S_2, Γ₂_2, hrem_sub, hbad2_sub, hdisj_rb2, hrem_ne, hS2_card, hbad2_card,
        hdisj2, hcov2, hS2_spec⟩ :=
      ih Γ_next (Finset.sdiff_subset.trans hsub)
        (fun G hG Γ_cur hcur hon => hstep G (List.mem_cons_of_mem F hG) Γ_cur (hcur.trans Finset.sdiff_subset) hon)
    have hdisj_S : Disjoint S_1 S_2 := by
      rw [Finset.disjoint_left]; intro W hW1 hW2
      have hFW : toGeneric F ∈ W := (hS1_spec W (Finset.mem_filter.mp hW1).1).2.2.2.1
      obtain ⟨γ, hγ⟩ := (hS2_spec W hW2).2.2.2.2.1
      have hγ_next : γ ∈ Γ_next := Finset.sdiff_subset ((hS2_spec W hW2).2.2.2.2.2.1 hγ)
      have hF0 : atJet F (extend (s γ)) = 0 :=
        K1_13_6_1.mem_markIdeal.mp ((hS2_spec W hW2).2.2.2.2.2.2.1 γ hγ hFW)
      exact (Finset.mem_sdiff.mp hγ_next).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ_next).1, hF0⟩)
    let Γ_bad := (Γ_F \ Γ_k1) ∪ Γ_bad2
    let S_keep := S_1 ∪ S_2
    let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_1 then Γ₂_1 W else Γ₂_2 W
    have hΓk1_sub : Γ_k1 ⊆ Γ_in \ (Γ_rem ∪ Γ_bad) := fun γ hγ => by
      refine Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ (hk1_sub hγ), fun hu => ?_⟩
      rcases Finset.mem_union.mp hu with hr | hb
      · exact (Finset.mem_sdiff.mp (hrem_sub hr)).2 (hk1_sub hγ)
      · rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact (Finset.mem_sdiff.mp hb1).2 hγ
        · exact (Finset.mem_sdiff.mp (hbad2_sub hb2)).2 (hk1_sub hγ)
    have hΓ2_sub : Γ_next \ (Γ_rem ∪ Γ_bad2) ⊆ Γ_in \ (Γ_rem ∪ Γ_bad) := fun γ hγ => by
      have hd := Finset.mem_sdiff.mp hγ
      have hdn := Finset.mem_sdiff.mp hd.1
      refine Finset.mem_sdiff.mpr ⟨hdn.1, fun hu => ?_⟩
      rcases Finset.mem_union.mp hu with hr | hb
      · exact hd.2 (Finset.mem_union_left _ hr)
      · rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact hdn.2 (Finset.sdiff_subset hb1)
        · exact hd.2 (Finset.mem_union_right _ hb2)
    have hdisj_k : Disjoint Γ_k1 (Γ_next \ (Γ_rem ∪ Γ_bad2)) := by
      rw [Finset.disjoint_left]; intro γ h1 h2
      exact (Finset.mem_sdiff.mp (Finset.sdiff_subset h2)).2 (hk1_sub h1)
    have hcov_eq : Γ_in \ (Γ_rem ∪ Γ_bad) = S_keep.biUnion Γ₂ := by
      have hpart : Γ_in \ (Γ_rem ∪ Γ_bad) = Γ_k1 ∪ (Γ_next \ (Γ_rem ∪ Γ_bad2)) := by
        ext γ; constructor
        · intro hγ
          have hd := Finset.mem_sdiff.mp hγ
          by_cases hFγ : γ ∈ Γ_F
          · refine Finset.mem_union_left _ ?_
            by_contra hnk
            exact hd.2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFγ, hnk⟩)))
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hd.1, hFγ⟩, fun hu => ?_⟩)
            rcases Finset.mem_union.mp hu with hr | hb2
            · exact hd.2 (Finset.mem_union_left _ hr)
            · exact hd.2 (Finset.mem_union_right _ (Finset.mem_union_right _ hb2))
        · intro hγ
          rcases Finset.mem_union.mp hγ with h1 | h2
          · exact hΓk1_sub h1
          · exact hΓ2_sub h2
      rw [hpart, hcov1', hcov2, show S_keep = S_1 ∪ S_2 from rfl, Finset.union_biUnion]
      congr 1
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_left hW).symm
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_right (Finset.disjoint_right.mp hdisj_S hW)).symm
    refine ⟨Γ_rem, Γ_bad, S_keep, Γ₂, hrem_sub.trans Finset.sdiff_subset,
      Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (hbad2_sub.trans Finset.sdiff_subset),
      ?_, ?_, ?_, ?_, ?_, hcov_eq, ?_⟩
    · rw [Finset.disjoint_left]; intro γ hr hb
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact (Finset.mem_sdiff.mp (hrem_sub hr)).2 (Finset.sdiff_subset hb1)
      · exact Finset.disjoint_left.mp hdisj_rb2 hr hb2
    · intro γ hγ G hG
      rcases List.mem_cons.mp hG with rfl | hGtl
      · intro h0; exact (Finset.mem_sdiff.mp (hrem_sub hγ)).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hrem_sub hγ)).1, h0⟩)
      · exact hrem_ne γ hγ G hGtl
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_le_card (Finset.filter_subset _ _)).trans hS1_card) hS2_card)
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hbad1_card hbad2_card)
    · intro W₁ h1 W₂ h2 hne
      change Disjoint (Γ₂ W₁) (Γ₂ W₂)
      rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_left h2a]
        exact hdisj1 (Finset.mem_filter.mp h1a).1 (Finset.mem_filter.mp h2a).1 hne
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj_k.mono (hS1_spec W₁ (Finset.mem_filter.mp h1a).1).2.2.2.2.1
          (hS2_spec W₂ h2b).2.2.2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b), ite_eq_left h2a]
        exact hdisj_k.symm.mono (hS2_spec W₁ h1b).2.2.2.2.2.1
          (hS1_spec W₂ (Finset.mem_filter.mp h2a).1).2.2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b),
          ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj2 h1b h2b hne
    · intro W hW
      rcases Finset.mem_union.mp hW with hW1 | hW2
      · have hWf := Finset.mem_filter.mp hW1
        have hsp := hS1_spec W hWf.1
        have hG2 : Γ₂ W = Γ₂_1 W := if_pos hW1
        rw [hG2]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, ⟨F, List.mem_cons_self, hsp.2.2.2.1⟩, hWf.2,
          hsp.2.2.2.2.1.trans hΓk1_sub, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩
      · have hsp := hS2_spec W hW2
        have hG2 : Γ₂ W = Γ₂_2 W := if_neg (Finset.disjoint_right.mp hdisj_S hW2)
        rw [hG2]
        obtain ⟨G, hG, hGW⟩ := hsp.2.2.2.1
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, ⟨G, List.mem_cons_of_mem F hG, hGW⟩, hsp.2.2.2.2.1,
          hsp.2.2.2.2.2.1.trans hΓ2_sub, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2⟩

private theorem seq_peel_mode2 {w_msg : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (B_24K1 : Bank4Data Γ s)
    (fs : List (Row 4)) (Γ_in : Finset K) (hsub : Γ_in ⊆ Γ)
    (T_in : Finset (Ideal GeoJets))
    (hcov_in : ∀ γ ∈ Γ_in, ∃ ZP ∈ T_in, (∃ F ∈ fs, toGeneric F ∈ ZP) ∧ ZP ≤ markIdeal (extend (s γ)))
    (cost scard : Row 4 → ℕ)
    (hstep : ∀ F ∈ fs, ∀ (Γ_cur : Finset K) (T_cur : Finset (Ideal GeoJets)),
      Γ_cur ⊆ Γ_in → T_cur ⊆ T_in →
      (∀ ZP ∈ T_cur, toGeneric F ∈ ZP) →
      (∀ γ ∈ Γ_cur, ∃ ZP ∈ T_cur, ZP ≤ markIdeal (extend (s γ))) →
      ∃ (Γ_k : Finset K) (S_k : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
        Γ_k ⊆ Γ_cur ∧ S_k ⊆ T_cur ∧ S_k.card ≤ scard F ∧ (Γ_cur \ Γ_k).card ≤ cost F ∧
        (S_k : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧ Γ_k = S_k.biUnion Γ₂ ∧
        ∀ W ∈ S_k, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
          Γ₂ W ⊆ Γ_k ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
          (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W)))) :
    ∃ (Γ_bad : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_bad ⊆ Γ_in ∧ S_keep ⊆ T_in ∧
      S_keep.card ≤ (fs.map scard).sum ∧
      Γ_bad.card ≤ (fs.map cost).sum ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_in \ Γ_bad = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
        (Γ₂ W).Nonempty ∧ Γ₂ W ⊆ Γ_in \ Γ_bad ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  induction fs generalizing Γ_in T_in with
  | nil =>
    have hemp : Γ_in = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
      obtain ⟨_, _, ⟨_, hF, _⟩, _⟩ := hcov_in γ hγ; exact List.not_mem_nil hF
    subst hemp
    refine ⟨∅, ∅, fun _ => ∅, Subset.refl _, Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _,
      by simp, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | cons F tl ih =>
    let T_F := T_in.filter fun ZP => toGeneric F ∈ ZP
    let T_next := T_in \ T_F
    let Γ_F := Γ_in.filter fun γ => ∃ ZP ∈ T_F, ZP ≤ markIdeal (extend (s γ))
    let Γ_next := Γ_in \ Γ_F
    obtain ⟨Γ_k1, S_k1, Γ₂_1, hk1_sub, hS1_sub, hS1_card, hbad1_card, hdisj1, hcov1, hS1_spec⟩ :=
      hstep F List.mem_cons_self Γ_F T_F (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun ZP hZP => (Finset.mem_filter.mp hZP).2) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    let S_1 := S_k1.filter fun W => (Γ₂_1 W).Nonempty
    have hcov1' : Γ_k1 = S_1.biUnion Γ₂_1 := by
      ext γ; rw [hcov1]; simp only [Finset.mem_biUnion, S_1, Finset.mem_filter]
      exact ⟨fun ⟨W, hW, hγ⟩ => ⟨W, ⟨hW, ⟨γ, hγ⟩⟩, hγ⟩, fun ⟨W, ⟨hW, _⟩, hγ⟩ => ⟨W, hW, hγ⟩⟩
    have hcov_next : ∀ γ ∈ Γ_next, ∃ ZP ∈ T_next, (∃ G ∈ tl, toGeneric G ∈ ZP) ∧ ZP ≤ markIdeal (extend (s γ)) := by
      intro γ hγ
      have hd := Finset.mem_sdiff.mp hγ
      obtain ⟨ZP, hZin, ⟨G, hG, hGZ⟩, hZle⟩ := hcov_in γ hd.1
      have hZnot : ZP ∉ T_F := fun hZF => hd.2 (Finset.mem_filter.mpr ⟨hd.1, ZP, hZF, hZle⟩)
      have hGtl : G ∈ tl := by
        rcases List.mem_cons.mp hG with rfl | htl
        · exact absurd (Finset.mem_filter.mpr ⟨hZin, hGZ⟩) hZnot
        · exact htl
      exact ⟨ZP, Finset.mem_sdiff.mpr ⟨hZin, hZnot⟩, ⟨G, hGtl, hGZ⟩, hZle⟩
    obtain ⟨Γ_bad2, S_2, Γ₂_2, hbad2_sub, hS2_sub, hS2_card, hbad2_card, hdisj2, hcov2, hS2_spec⟩ :=
      ih Γ_next (Finset.sdiff_subset.trans hsub) T_next hcov_next
        (fun G hG Γ_cur T_cur hGc hTc hTG hcovc =>
          hstep G (List.mem_cons_of_mem F hG) Γ_cur T_cur
            (hGc.trans Finset.sdiff_subset) (hTc.trans Finset.sdiff_subset) hTG hcovc)
    have hdisj_S : Disjoint S_1 S_2 :=
      Finset.sdiff_disjoint.symm.mono ((Finset.filter_subset _ _).trans hS1_sub) hS2_sub
    let Γ_bad := (Γ_F \ Γ_k1) ∪ Γ_bad2
    let S_keep := S_1 ∪ S_2
    let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_1 then Γ₂_1 W else Γ₂_2 W
    have hΓk1_sub : Γ_k1 ⊆ Γ_in \ Γ_bad := fun γ hγ => by
      refine Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ (hk1_sub hγ), fun hb => ?_⟩
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact (Finset.mem_sdiff.mp hb1).2 hγ
      · exact (Finset.mem_sdiff.mp (hbad2_sub hb2)).2 (hk1_sub hγ)
    have hΓ2_sub : Γ_next \ Γ_bad2 ⊆ Γ_in \ Γ_bad := fun γ hγ => by
      have hd := Finset.mem_sdiff.mp hγ
      have hdn := Finset.mem_sdiff.mp hd.1
      refine Finset.mem_sdiff.mpr ⟨hdn.1, fun hb => ?_⟩
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hdn.2 (Finset.sdiff_subset hb1)
      · exact hd.2 hb2
    have hdisj_k : Disjoint Γ_k1 (Γ_next \ Γ_bad2) := by
      rw [Finset.disjoint_left]; intro γ h1 h2
      exact (Finset.mem_sdiff.mp (Finset.sdiff_subset h2)).2 (hk1_sub h1)
    have hcov_eq : Γ_in \ Γ_bad = S_keep.biUnion Γ₂ := by
      have hpart : Γ_in \ Γ_bad = Γ_k1 ∪ (Γ_next \ Γ_bad2) := by
        ext γ; constructor
        · intro hγ
          have hd := Finset.mem_sdiff.mp hγ
          by_cases hFγ : γ ∈ Γ_F
          · refine Finset.mem_union_left _ ?_
            by_contra hnk; exact hd.2 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hFγ, hnk⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hd.1, hFγ⟩, fun hb2 => hd.2 (Finset.mem_union_right _ hb2)⟩)
        · intro hγ; rcases Finset.mem_union.mp hγ with h1 | h2; exact hΓk1_sub h1; exact hΓ2_sub h2
      rw [hpart, hcov1', hcov2, show S_keep = S_1 ∪ S_2 from rfl, Finset.union_biUnion]
      congr 1
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_left hW).symm
      · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_right (Finset.disjoint_right.mp hdisj_S hW)).symm
    refine ⟨Γ_bad, S_keep, Γ₂,
      Finset.union_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (hbad2_sub.trans Finset.sdiff_subset),
      Finset.union_subset ((Finset.filter_subset _ _).trans (hS1_sub.trans (Finset.filter_subset _ _)))
        (hS2_sub.trans Finset.sdiff_subset),
      ?_, ?_, ?_, hcov_eq, ?_⟩
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_le_card (Finset.filter_subset _ _)).trans hS1_card) hS2_card)
    · rw [List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hbad1_card hbad2_card)
    · intro W₁ h1 W₂ h2 hne
      change Disjoint (Γ₂ W₁) (Γ₂ W₂)
      rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_left h2a]
        exact hdisj1 (Finset.mem_filter.mp h1a).1 (Finset.mem_filter.mp h2a).1 hne
      · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj_k.mono (hS1_spec W₁ (Finset.mem_filter.mp h1a).1).2.2.2.1 (hS2_spec W₂ h2b).2.2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b), ite_eq_left h2a]
        exact hdisj_k.symm.mono (hS2_spec W₁ h1b).2.2.2.2.1 (hS1_spec W₂ (Finset.mem_filter.mp h2a).1).2.2.2.1
      · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b),
          ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
        exact hdisj2 h1b h2b hne
    · intro W hW
      rcases Finset.mem_union.mp hW with hW1 | hW2
      · have hWf := Finset.mem_filter.mp hW1
        have hsp := hS1_spec W hWf.1
        have hG2 : Γ₂ W = Γ₂_1 W := if_pos hW1
        rw [hG2]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hWf.2, hsp.2.2.2.1.trans hΓk1_sub, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
      · have hsp := hS2_spec W hW2
        have hG2 : Γ₂ W = Γ₂_2 W := if_neg (Finset.disjoint_right.mp hdisj_S hW2)
        rw [hG2]
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1.trans hΓ2_sub, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩

/-- Final `R3` (`T_24K22 → T_24K1`) `GoodSurface2b`-exporting dispatcher at `1,180 B/W17` (`W ≤ 605`)!
    Returns pairwise-disjoint `(Γ_bad, S_keep, Γ₂)` with `S_keep.card ≤ 20,000,000` and `GoodSurface2b`
    on EVERY `W ∈ S_keep` with `2 ≤ (Γ₂ W).card`! -/
theorem rung3_dispatch_76 {w_msg : I → K} {Γ Γ_24K22 : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_24K22 ⊆ Γ)
    (B_230 B_PR0 B_8K0 B_8K30 B_24K0 B_24K22_76 B_24K60 B_24K200 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h22_box : B_24K22_76.box = ⟨32160, 13920, 4320⟩) (h22_cols : B_24K22_76.cols = jetColumns24000)
    (h22_sym : B_24K22_76.symCount = symCount24000) (h22_need : B_24K22_76.layerNeed = layerNeed24000_6976) (h22_sh : B_24K22_76.shift = 22)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h60_same_U : ∀ r, B_24K60.U r = B_24K22_76.U r) (h60_same_max : B_24K60.maxOrder = B_24K22_76.maxOrder)
    (h200_sh : B_24K200.shift = 200)
    (h200_same_U : ∀ r, B_24K22_76.U r = B_24K200.U r) (h200_same_max : B_24K22_76.maxOrder = B_24K200.maxOrder)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sym : B_24K1.symCount = symCount24000)
    (h1_need : B_24K1.layerNeed = layerNeed24000_6976) (h1_sh : B_24K1.shift = 1)
    (h1_same_U : ∀ r, B_24K1.U r = B_24K22_76.U r) (h1_same_max : B_24K1.maxOrder = B_24K22_76.maxOrder)
    {Q_230 : Row 4} (hQ230_box : InBox (shape Q_230) ⟨308, 129, 43⟩)
    (hQ230_on : ∀ γ ∈ Γ, atJet Q_230 (extend (s γ)) = 0)
    (BadPairs : Finset (Row 4 × Row 4)) (facs : Finset (Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (BadPairs_24 : Finset (Row 4 × Row 4))
    (hBad_24 : ∀ pq ∈ BadPairs_24, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 5000000000)
    (hfacs_spec : ∀ F₀ ∈ facs, Irreducible F₀ ∧ 1 ≤ (shape F₀).b ∧ F₀ ∣ Q_230)
    (hfacs_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t → F ∣ Q_230 →
      ∃ F₀ ∈ facs, Associated (toGen F) (toGen F₀) ∧ (F₀, separant F₀) ∈ BadPairs ∧
        (F₀, separant F₀) ∈ BadPairs_24 ∧ K1_13.TrueWeightLE (separant F₀) 2000000000)
    (hPR_pair : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → ¬ IsKeptFactor B_PR0 (toGen F) →
      ∃ F₀ Q_PR : Row 4, Associated (toGen F) (toGen F₀) ∧ Irreducible F₀ ∧ ¬ F₀ ∣ Q_PR ∧
        (F₀, separant F₀) ∈ BadPairs ∧ (F₀, Q_PR) ∈ BadPairs ∧ (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F₀) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (hnot_g2 : ∀ γ ∈ Γ_24K22, γ ∉ GlobalDim2Cont Γ s BadPairs)
    (hnot_g2_24 : ∀ γ ∈ Γ_24K22, γ ∉ GlobalDim2Cont Γ s BadPairs_24)
    (hBad_Q230_sep : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_8K30 W → IsKeptSurface B_PR0 W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_24K22, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs, intersectionIdeal pq.1 pq.2 ≤ W)
    (hBad_Q230_24 : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 →
      IsKeptSurface B_24K22_76 W → toGeneric Q_230 ∈ W →
      (∃ γ ∈ Γ_24K22, W ≤ markIdeal (extend (s γ))) →
      ∀ g : Row 4, toGeneric g ∈ W → toGeneric (separant g) ∉ W → Invariant g W →
        ∃ pq ∈ BadPairs_24, intersectionIdeal pq.1 pq.2 ≤ W ∧
          (K1_13.TrueWeightLE pq.2 2000000000 ∨ toGen pq.2 ∈ (W.comap genToGeo) ^ 3))
    (K_200 : List (Row 4))
    (hK200_irr : ∀ F ∈ K_200, Irreducible F ∧ Irreducible (toGen F))
    (hK200_pw : K_200.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hK200_kept : ∀ F ∈ K_200, IsKeptFactor B_24K200 (toGen F))
    (hK200_w : (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 80)
    (hnot_K200 : ∀ γ ∈ Γ_24K22, ∀ F ∈ K_200, atJet F (extend (s γ)) ≠ 0)
    (hnot_T1 : ∀ γ ∈ Γ_24K22, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      IsKeptFactor B_24K60 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (hnot_PR : ∀ γ ∈ Γ_24K22, ∀ F : Row 4, Irreducible F → Irreducible (toGen F) →
      1 ≤ (shape F).t → IsKeptFactor B_PR0 (toGen F) → atJet F (extend (s γ)) ≠ 0)
    (G230_p_30 P30_G230_np P30_nonG230 : Finset (Row 4))
    (hG230_p30_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K30 (toGen F) →
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true →
      ∃ G ∈ G230_p_30, Associated (toGen F) (toGen G))
    (hP30_np_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K30 (toGen F) →
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = false →
      ∃ G ∈ P30_G230_np, Associated (toGen F) (toGen G))
    (hP30_ng_cov : ∀ F : Row 4, Irreducible F → Irreducible (toGen F) → 1 ≤ (shape F).t →
      ¬ IsKeptFactor B_230 (toGen F) → IsKeptFactor B_8K30 (toGen F) →
      (isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∨
        ((shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3)) →
      ∃ G ∈ P30_nonG230, Associated (toGen F) (toGen G))
    (hcov_22 : ∀ γ ∈ Γ_24K22, ∃ ZP : Ideal GeoJets, ZP.IsPrime ∧ ZP.height = 2 ∧
      IsKeptSurface B_24K22_76 ZP ∧ ZP ≤ markIdeal (extend (s γ))) :
    ∃ (Γ_bad : Finset K) (S_keep : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
      Γ_bad ⊆ Γ_24K22 ∧
      S_keep.card ≤ 20000000 ∧
      Γ_bad.card + 1320000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤
        798600000000000 +
        290000000000 * (∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G)) +
        155000000000 * (∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G)) +
        290000000000 * (∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G)) ∧
      (S_keep : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧
      Γ_24K22 \ Γ_bad = S_keep.biUnion Γ₂ ∧
      ∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
        (Γ₂ W).Nonempty ∧ Γ₂ W ⊆ Γ_24K22 \ Γ_bad ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
        (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
  classical
  have hnot_1_of_not_22 : ∀ F_gen : GenJets, ¬ IsKeptFactor B_24K22_76 F_gen → ¬ IsKeptFactor B_24K1 F_gen := by
    intro F_gen hnot h1
    apply hnot; intro r hr P hP
    have hr' : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
      rw [h1_same_max, h1_sh]; rw [h22_sh] at hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    have h2 := h1 r hr' P (by rw [h1_same_U]; exact hP)
    rw [h22_sh]; rw [h1_sh] at h2
    exact (pow_dvd_pow F_gen (by omega : r - 22 ≤ r - 1)).trans h2
  have hkept22_of_kept1 : ∀ W : Ideal GeoJets, IsKeptSurface B_24K1 W → IsKeptSurface B_24K22_76 W := by
    intro W h1 r hr P hP hPp
    have hr' : r ∈ Finset.Icc (B_24K1.shift + 1) B_24K1.maxOrder := by
      rw [h1_same_max, h1_sh]; rw [h22_sh] at hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    have hmem := h1 r hr' P (by rw [h1_same_U]; exact hP) hPp
    rw [h22_sh]; rw [h1_sh] at hmem
    exact Ideal.pow_le_pow_right (by omega : r - 22 ≤ r - 1) hmem
  have hgeo_to_kept : ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_24K1 W →
      IsKeptSurface B_24K1 W := fun W hWp hWht hgeo =>
    isKeptSurface_of_geoKept_univ B_24K1 (by rw [h1_box]; decide) (by rw [h1_sh, h1_sym, h1_need]; decide) hWp hWht hgeo
  let ZP_of : K → Ideal GeoJets := fun γ => if h : γ ∈ Γ_24K22 then Classical.choose (hcov_22 γ h) else ⊥
  have hZP_in : ∀ γ ∈ Γ_24K22, (ZP_of γ).IsPrime ∧ (ZP_of γ).height = 2 ∧
      IsKeptSurface B_24K22_76 (ZP_of γ) ∧ ZP_of γ ≤ markIdeal (extend (s γ)) := fun γ hγ => by
    dsimp only [ZP_of]; rw [dite_eq_left hγ]; exact Classical.choose_spec (hcov_22 γ hγ)
  let T_R3_all : Finset (Ideal GeoJets) := Γ_24K22.image ZP_of
  have hT_all_spec : ∀ ZP ∈ T_R3_all, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22_76 ZP := fun ZP hZP => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
    have h := hZP_in γ hγ; exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hK200_disj : ∀ F ∈ K_200, ∀ ZP ∈ T_R3_all, toGeneric F ∉ ZP := fun F hF ZP hZP hFZ => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hZP
    exact hnot_K200 γ hγ F hF (K1_13_6_1.mem_markIdeal.mp ((hZP_in γ hγ).2.2.2 hFZ))
  obtain ⟨fs, hfs_irr, hfs_sum, hfs_cov⟩ := w17_extract_24K22_with_200_6976 B_24K22_76 B_24K200
    h22_cols h22_need h22_sh h200_sh h200_same_U h200_same_max T_R3_all hT_all_spec
    K_200 hK200_irr hK200_pw hK200_kept hK200_disj hK200_w
  let fs_nd := dedupAssoc fs
  have hnd_sub := dedupAssoc_subset fs
  have hnd_pw := dedupAssoc_pairwise fs
  have hnd_irr : ∀ F ∈ fs_nd, Irreducible F ∧ Irreducible (toGen F) := fun F hF => hfs_irr F (hnd_sub F hF)
  have hnd_sum : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
      (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 605 := by
    have h1 : (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum ≤
        (fs.map fun F => linWeight 1 7 0 (shape F)).sum :=
      dedupAssoc_sum_le fs (fun F => linWeight 1 7 0 (shape F))
    change (fs.map fun F => linWeight 1 7 0 (shape F)).sum +
      (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 605 at hfs_sum
    omega
  -- Split `fs_nd` into Phase 1 (`t = 0`, `G230`, `isPers24BShape2b`) and Phase 2 (strictly `mode = 2`)!
  let isP1 : Row 4 → Bool := fun F =>
    decide ((shape F).t = 0 ∨ IsKeptFactor B_230 (toGen F) ∨
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∨
      ((shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3 ∧ ¬ IsKeptFactor B_8K30 (toGen F)))
  let fs_p1 := fs_nd.filter isP1
  let fs_p2 := fs_nd.filter fun F => !isP1 F
  let isG230p30 : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let isP30np : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
  let isP30ng : Row 4 → Bool := fun F =>
    decide (1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
      isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
  let costP1 : Row 4 → ℕ := fun F =>
    1320000000000 * linWeight 1 7 0 (shape F) +
    (if isG230p30 F then 290000000000 * linWeight 1 7 0 (shape F) else 0) +
    (if isP30np F then 155000000000 * linWeight 1 7 0 (shape F) else 0) +
    (if isP30ng F then 290000000000 * linWeight 1 7 0 (shape F) else 0)
  let scardF : Row 4 → ℕ := fun F => 32765 * linWeight 1 7 0 (shape F)
  -- Phase 1: peel `fs_p1` sequentially on `Γ_24K22`!
  obtain ⟨Γ_rem, Γ_bad1, S_p1, Γ₂_p1, hrem_sub, hbad1_sub, hdisj_rb1, hrem_ne, hSp1_card, hbad1_card,
      hdisj_p1, hcov_p1, hSp1_spec⟩ :=
    seq_peel_good2b hm B_24K1 fs_p1 Γ_24K22 hsub costP1 scardF (by
      intro F hFp1 Γ_cur hcur_sub hon
      have hFnd : F ∈ fs_nd := (List.mem_filter.mp hFp1).1
      have hF_ir := hnd_irr F hFnd
      have hcur_Γ : Γ_cur ⊆ Γ := hcur_sub.trans hsub
      have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
      have hFW : (shape F).b + 7 * (shape F).j ≤ 605 := by
        have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
        rw [hw_eq] at h1; omega
      have hsc_of_bb : (shape F).b * (shape F).b + (shape F).b * 32160 ≤ scardF F := by
        have hbb : (shape F).b * (shape F).b ≤ (shape F).b * 605 := Nat.mul_le_mul_left _ (by omega)
        dsimp only [scardF]; rw [hw_eq]; omega
      by_cases ht0 : (shape F).t = 0
      · by_cases hd2 : F.degreeOf 2 = 0
        · have h1 := row2_factor_bound_77 hm hcur_Γ hF_ir.1 hF_ir.2 ht0 hd2 (by omega) hon
          refine ⟨∅, ∅, fun _ => ∅, Finset.empty_subset _, Nat.zero_le _, ?_, by simp, by simp,
            fun _ h => absurd h (Finset.notMem_empty _)⟩
          rw [Finset.sdiff_empty]; dsimp only [costP1]; rw [hw_eq]; omega
        · obtain ⟨Γ_k, S_k, H, hksub, hSc, hcard, hH_irr, hHt1, hH_ndvd, hH_box, hSspec, hcovk⟩ :=
            row3_R3_bound_77 hm hcur_Γ B_8K30 B_PR0 B_24K1
              (by rw [h30_box]) (by rw [h30_box]) h30_sh (by rw [h30_sh, h30_sym, h30_need]; decide)
              (by rw [hPR_box]) (by rw [hPR_box]) hPR_sh (by rw [hPR_sh, hPR_sym, hPR_need]; decide)
              (by rw [h1_box]) (by rw [h1_box]) h1_sh hQ230_box hQ230_on BadPairs hBad
              (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
              (fun W hWp hWht h30k hPRk hWQ ⟨γ, hγ, hWle⟩ => hBad_Q230_sep W hWp hWht h30k hPRk hWQ ⟨γ, hcur_sub hγ, hWle⟩)
              hF_ir.1 hF_ir.2 ht0 (by omega) hFW hon
          have hj2 : 2 ≤ (shape F).j := by
            have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF_ir.1.ne_zero
            obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup F.support hne (fun u : Fin 4 →₀ ℕ => u 2)
            rw [← MvPolynomial.degreeOf_eq_sup] at hm_eq
            have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) hm
            rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at hle
            dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hle
            change _ ≤ (shape F).j at hle; omega
          have hFb1 : 1 ≤ (shape F).b := by
            have h := shape4_j_le_two_b_add_t (toGen F); rw [shape4_toGen] at h; omega
          let pickW : K → Ideal GeoJets := fun γ => if h : γ ∈ Γ_k then Classical.choose (hcovk γ h) else ⊥
          let Γ₂ : Ideal GeoJets → Finset K := fun W => Γ_k.filter fun γ => pickW γ = W
          have hpick_sp : ∀ γ (h : γ ∈ Γ_k), pickW γ ∈ S_k ∧ pickW γ ≤ markIdeal (extend (s γ)) ∧
              toGeneric (separant H) ∉ pickW γ ∧ Invariant H (pickW γ) ∧
              toGeneric (K1_13_6.membershipTest H) ∉ pickW γ ∧ atJet (separant H) (extend (s γ)) ≠ 0 ∧
              ∀ C : K1_13_6_3.JetIdeal,
                (divisorIdeal (pickW γ) (K1_13_6.membershipTest H)).IsMinimalPrime C →
                Invariant H C → ¬ C ≤ markIdeal (extend (s γ)) := fun γ h => by
            dsimp only [pickW]; rw [dite_eq_left h]; exact Classical.choose_spec (hcovk γ h)
          refine ⟨Γ_k, S_k, Γ₂, hksub, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [scardF]; rw [hw_eq]; omega
          · dsimp only [costP1]; rw [hw_eq]; omega
          · intro W₁ _ W₂ _ hne; change Disjoint (Γ₂ W₁) (Γ₂ W₂)
            rw [Finset.disjoint_left]; intro γ h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          · ext γ; simp only [Finset.mem_biUnion, Γ₂, Finset.mem_filter]
            exact ⟨fun hγ => ⟨pickW γ, (hpick_sp γ hγ).1, hγ, rfl⟩, fun ⟨_, _, hγ, _⟩ => hγ⟩
          · intro W hW
            have hWs := hSspec W hW
            refine ⟨hWs.1, hWs.2.1, hgeo_to_kept W hWs.1 hWs.2.1 hWs.2.2.1, hWs.2.2.2.1,
              Finset.filter_subset _ _, fun γ hγ => by
                have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1,
              fun hcard2 => ?_⟩
            obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (by omega : 0 < (Γ₂ W).card)
            have hf₀ := Finset.mem_filter.mp hγ₀
            have hsp₀ := hpick_sp γ₀ hf₀.1; rw [hf₀.2] at hsp₀
            have hprod_lt : (shape H).b * (shape F).b < K1.p :=
              (Nat.mul_le_mul hH_box.1 (by omega : (shape F).b ≤ 605)).trans_lt (by decide)
            exact ⟨goodSurface2b_of_witness_le500 hm hWs.1 hWs.2.1
              ((Finset.filter_subset _ _).trans (hksub.trans hcur_Γ))
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1)
              (desc_of_minPrime_pair hH_irr hHt1 hH_ndvd hprod_lt hWs.2.2.2.2)
              ⟨hH_box.1.trans (by decide), hH_box.2.1.trans (by decide), hH_box.2.2.trans (by decide)⟩
              (hWs.2.2.2.2.le (Ideal.subset_span (Or.inl rfl))) hsp₀.2.2.1 hsp₀.2.2.2.1 hsp₀.2.2.2.2.1
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; exact (hpick_sp γ hf.1).2.2.2.2.2.1)
              (fun γ hγ C hCm hCinv => by
                have hf := Finset.mem_filter.mp hγ; rw [← hf.2] at hCm; exact (hpick_sp γ hf.1).2.2.2.2.2.2 C hCm hCinv)⟩
      · have ht1 : 1 ≤ (shape F).t := by omega
        by_cases hPR : IsKeptFactor B_PR0 (toGen F)
        · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
            hnot_PR γ (hcur_sub hγ) F hF_ir.1 hF_ir.2 ht1 hPR (hon γ hγ)
          subst hemp
          exact ⟨∅, ∅, fun _ => ∅, Subset.refl _, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
            fun _ h => absurd h (Finset.notMem_empty _)⟩
        · by_cases h230 : IsKeptFactor B_230 (toGen F)
          · obtain ⟨F₀, Q_PR, hass, hF₀_ir, hprop_pr, hFsep_bp, hQPR_bp, hQb, hQj, hQord⟩ :=
              hPR_pair F hF_ir.1 hF_ir.2 ht1 h230 hPR
            have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
            have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
            have hF₀on : ∀ γ ∈ Γ_cur, atJet F₀ (extend (s γ)) = 0 := fun γ hγ => by
              have hmem : toGeneric F ∈ markIdeal (extend (s γ)) := K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
              exact K1_13_6_1.mem_markIdeal.mp ((mem_ideal_iff_of_associated_toGen hass _).mp hmem)
            have h230₀ : IsKeptFactor B_230 (toGen F₀) := fun r hr P hP =>
              (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h230 r hr P hP)
            by_cases h30 : IsKeptFactor B_8K30 (toGen F)
            · have h30₀ : IsKeptFactor B_8K30 (toGen F₀) := fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (h30 r hr P hP)
              by_cases hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true
              · by_cases hk60 : IsKeptFactor B_24K60 (toGen F)
                · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
                    hnot_T1 γ (hcur_sub hγ) F hF_ir.1 hF_ir.2 ht1 hpers hk60 (hon γ hγ)
                  subst hemp
                  exact ⟨∅, ∅, fun _ => ∅, Subset.refl _, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
                    fun _ h => absurd h (Finset.notMem_empty _)⟩
                · have hnot60₀ : ¬ IsKeptFactor B_24K60 (toGen F₀) := fun hk => hk60 fun r hr P hP =>
                    (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                  have hisp : isG230p30 F = true := by simp [isG230p30, ht1, h230, h30, hpers]
                  obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                    g230_dispatch_pnp_R3_good2b hm hcur_Γ B_230 B_PR0 B_24K0 B_24K60 B_24K1
                      h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh
                      h0_box h0_sym h0_need h0_sh h60_box h60_sh h1_box h1_sh
                      BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                      hF₀_ir hF₀_gen (hsh_eq ▸ ht1) h230₀ (hsh_eq ▸ hpers) hnot60₀
                      hprop_pr hFsep_bp hQPR_bp ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hcur_Γ hγ) hs) hF₀on
                  rw [← hsh_eq] at hSc hcard
                  refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                  · dsimp only [costP1]; rw [hisp, ite_eq_left rfl, hw_eq]; omega
                  · have h := hSspec W hW
                    exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                      (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
              · have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
                  cases h : isPers24BShape2b (shape F).b (shape F).j (shape F).t <;> simp_all
                have hnot22 : ¬ IsKeptFactor B_24K22_76 (toGen F) := fun hk => by
                  have := (isPers24B_of_kept_24K22 B_24K22_76 B_24K60 h22_box h22_sym h22_need h22_sh h60_sh
                    h60_same_U h60_same_max hF_ir.2 ht1 hk).1
                  rw [this] at hnp; exact Bool.noConfusion hnp
                have hnot22₀ : ¬ IsKeptFactor B_24K22_76 (toGen F₀) := fun hk => hnot22 fun r hr P hP =>
                  (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                have his30 : isP30np F = true := by simp [isP30np, ht1, h230, h30, hnp]
                obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                  g230_dispatch_p30_R3_np_good2b hm hcur_Γ B_230 B_PR0 B_8K30 B_24K0 B_24K22_76 B_24K1
                    h230_box h230_sym h230_need h230_sh hPR_box hPR_sym hPR_need hPR_sh
                    h30_box h30_sym h30_need h30_sh h0_box h0_sym h0_need h0_sh h22_box h22_sh h1_box h1_sh
                    BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                    hF₀_ir hF₀_gen (hsh_eq ▸ ht1) h230₀ h30₀ (hsh_eq ▸ hnp) hnot22₀
                    hprop_pr hFsep_bp hQPR_bp ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hcur_Γ hγ) hs) hF₀on
                rw [← hsh_eq] at hSc hcard
                refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                · dsimp only [costP1]; rw [his30, ite_eq_left rfl, hw_eq]; omega
                · have h := hSspec W hW
                  exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                    (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
            · have hnot30₀ : ¬ IsKeptFactor B_8K30 (toGen F₀) := fun hk => h30 fun r hr P hP =>
                (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
              obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                g230_dispatch_not30_R3_good2b hm hcur_Γ B_230 B_8K0 B_8K30 B_24K1
                  h230_box h230_sym h230_need h230_sh h80_box h80_sym h80_need h80_sh
                  h30_box h30_sh h1_box h1_sh
                  BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                  hF₀_ir hF₀_gen (hsh_eq ▸ ht1) h230₀ hnot30₀
                  hprop_pr hFsep_bp hQPR_bp ⟨hQb, hQj⟩ (fun γ hγ hs => hQord γ (hcur_Γ hγ) hs) hF₀on
              rw [← hsh_eq] at hSc hcard
              refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
              · dsimp only [costP1]; rw [hw_eq]; omega
              · have h := hSspec W hW
                exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                  (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
          · -- `1 ≤ t`, `¬ G230`, `isPers24BShape2b = true` OR `(4,11,3) ∧ ¬ B_8K30` (`m0`!)
            have hpers_or : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∨
                ((shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3 ∧ ¬ IsKeptFactor B_8K30 (toGen F)) := by
              have h1 := (List.mem_filter.mp hFp1).2
              simp only [isP1, decide_eq_true_eq] at h1
              rcases h1 with h0 | h2 | hp | h4
              · exact absurd h0 (by omega)
              · exact absurd h2 h230
              · exact Or.inl hp
              · exact Or.inr h4
            by_cases hk60_p : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F)
            · have hemp : Γ_cur = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ =>
                hnot_T1 γ (hcur_sub hγ) F hF_ir.1 hF_ir.2 ht1 hk60_p.1 hk60_p.2 (hon γ hγ)
              subst hemp
              exact ⟨∅, ∅, fun _ => ∅, Subset.refl _, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
                fun _ h => absurd h (Finset.notMem_empty _)⟩
            · have hnot60_of30 : IsKeptFactor B_8K30 (toGen F) → ¬ IsKeptFactor B_24K60 (toGen F) := fun hk30 hk60 => by
                rcases hpers_or with hp | ⟨_, _, _, hnk30⟩
                · exact hk60_p ⟨hp, hk60⟩
                · exact hnk30 hk30
              have hpers_sp : ((shape F).j ≤ 10 ∧ (shape F).t ≤ 3 ∧
                  (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j) ∨
                  ((shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3 ∧ ¬ IsKeptFactor B_8K30 (toGen F)) := by
                rcases hpers_or with hp | h4
                · unfold isPers24BShape2b at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
                  exact Or.inl ⟨hp.1.2, hp.1.1.1.2, hp.2⟩
                · exact Or.inr h4
              by_cases hdvd230 : F ∣ Q_230
              · obtain ⟨F₀, hF₀_mem, hass, hsep_bp, _, _⟩ := hfacs_cov F hF_ir.1 hF_ir.2 ht1 hdvd230
                have hF₀_sp := hfacs_spec F₀ hF₀_mem
                have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
                have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
                have hF₀on : ∀ γ ∈ Γ_cur, atJet F₀ (extend (s γ)) = 0 := fun γ hγ =>
                  K1_13_6_1.mem_markIdeal.mp ((mem_ideal_iff_of_associated_toGen hass _).mp
                    (K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)))
                have hnot230₀ : ¬ IsKeptFactor B_230 (toGen F₀) := fun hk => h230 fun r hr P hP =>
                  (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                have hk30_iff : IsKeptFactor B_8K30 (toGen F₀) ↔ IsKeptFactor B_8K30 (toGen F) :=
                  ⟨fun hk r hr P hP => (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP),
                   fun hk r hr P hP => (pow_dvd_pow_of_dvd hass.symm.dvd _).trans (hk r hr P hP)⟩
                have hnot60₀ : IsKeptFactor B_8K30 (toGen F₀) → ¬ IsKeptFactor B_24K60 (toGen F₀) := fun hk30₀ hk =>
                  hnot60_of30 (hk30_iff.mp hk30₀) fun r hr P hP => (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
                have hpers_sp₀ : ((shape F₀).j ≤ 10 ∧ (shape F₀).t ≤ 3 ∧
                    (shape F₀).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F₀).j) ∨
                    ((shape F₀).b = 4 ∧ (shape F₀).j = 11 ∧ (shape F₀).t = 3 ∧ ¬ IsKeptFactor B_8K30 (toGen F₀)) := by
                  rcases hpers_sp with hp | ⟨hb4, hj11, ht3, hnk30⟩
                  · exact Or.inl (hsh_eq ▸ hp)
                  · exact Or.inr ⟨hsh_eq ▸ hb4, hsh_eq ▸ hj11, hsh_eq ▸ ht3, mt hk30_iff.mp hnk30⟩
                obtain ⟨Q_F, hQF_ndvd, hQF_b, hQF_j, hQF_ord⟩ := exists_cut_of_not_kept_bank B_230 hF₀_gen hnot230₀
                rw [h230_box] at hQF_b hQF_j; dsimp only at hQF_b hQF_j; rw [h230_sh] at hQF_ord
                have hQF_t : (shape Q_F).t ≤ 43 := by
                  have h3 := shape4_three_t_le_j (toGen Q_F); rw [shape4_toGen] at h3; omega
                obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                  m0_dispatch_R3_good2b hm hcur_Γ B_PR0 B_8K30 B_24K60 B_24K1
                    hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sym h30_need h30_sh
                    h60_box h60_sh h1_box h1_sym h1_need h1_sh
                    BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                    BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_sub hγ))
                    (⟨hQF_b, hQF_j, hQF_t⟩ : InBox (shape Q_F) ⟨308, 129, 43⟩)
                    hF₀_sp.1 hF₀_gen (fun γ hγ hs => hQF_ord γ (hcur_Γ hγ) hs) (Or.inr hsep_bp)
                    (fun W hWp hWht h30k hPRk hF₀W _ ⟨γ, hγ, hWle⟩ => by
                      have hQ230W : toGeneric Q_230 ∈ W := by
                        obtain ⟨R, hR⟩ := hF₀_sp.2.2
                        rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
                        exact W.mul_mem_right _ hF₀W
                      exact hBad_Q230_sep W hWp hWht h30k hPRk hQ230W ⟨γ, hcur_sub hγ, hWle⟩)
                    (fun W hWp hWht hk1 hF₀W _ ⟨γ, hγ, hWle⟩ => by
                      have hQ230W : toGeneric Q_230 ∈ W := by
                        obtain ⟨R, hR⟩ := hF₀_sp.2.2
                        rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
                        exact W.mul_mem_right _ hF₀W
                      exact hBad_Q230_24 W hWp hWht (hkept22_of_kept1 W hk1) hQ230W ⟨γ, hcur_sub hγ, hWle⟩)
                    (hsh_eq ▸ ht1) hpers_sp₀ hQF_ndvd hnot60₀ hF₀on
                rw [← hsh_eq] at hSc hcard
                refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                · dsimp only [costP1]; rw [hw_eq]
                  by_cases hk30 : IsKeptFactor B_8K30 (toGen F)
                  · have hp_t : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true :=
                      hpers_or.resolve_right fun h => h.2.2.2 hk30
                    have hisng : isP30ng F = true := by simp [isP30ng, ht1, h230, hk30, hp_t]
                    rw [ite_eq_left (hk30_iff.mpr hk30)] at hcard
                    rw [hisng, ite_eq_left rfl]; omega
                  · rw [ite_eq_right (mt hk30_iff.mp hk30)] at hcard; omega
                · have h := hSspec W hW
                  exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1,
                    (mem_ideal_iff_of_associated_toGen hass W).mpr h.2.2.2.1, h.2.2.2.2⟩
              · obtain ⟨Γ_k, S_k, Γ₂, hksub, hSc, hcard, hdisj, hcov, hSspec⟩ :=
                  m0_dispatch_R3_good2b hm hcur_Γ B_PR0 B_8K30 B_24K60 B_24K1
                    hPR_box hPR_sym hPR_need hPR_sh h30_box h30_sym h30_need h30_sh
                    h60_box h60_sh h1_box h1_sym h1_need h1_sh
                    BadPairs hBad (fun γ hγ => hnot_g2 γ (hcur_sub hγ))
                    BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_sub hγ))
                    hQ230_box hF_ir.1 hF_ir.2
                    (fun γ hγ _ => Koala6978.Jet4.Subcase2bAncillaryCore.orderAt_one_of_atJet_zero_core (hQ230_on γ (hcur_Γ hγ)))
                    (Or.inl fun γ hγ => hQ230_on γ (hcur_Γ hγ))
                    (fun W hWp hWht h30k hPRk _ hQW ⟨γ, hγ, hWle⟩ => hBad_Q230_sep W hWp hWht h30k hPRk hQW ⟨γ, hcur_sub hγ, hWle⟩)
                    (fun W hWp hWht hk1 _ hQW ⟨γ, hγ, hWle⟩ => hBad_Q230_24 W hWp hWht (hkept22_of_kept1 W hk1) hQW ⟨γ, hcur_sub hγ, hWle⟩)
                    ht1 hpers_sp hdvd230 hnot60_of30 hon
                refine ⟨Γ_k, S_k, Γ₂, hksub, hSc.trans hsc_of_bb, ?_, hdisj, hcov, fun W hW => ?_⟩
                · dsimp only [costP1]; rw [hw_eq]
                  by_cases hk30 : IsKeptFactor B_8K30 (toGen F)
                  · have hp_t : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true :=
                      hpers_or.resolve_right fun h => h.2.2.2 hk30
                    have hisng : isP30ng F = true := by simp [isP30ng, ht1, h230, hk30, hp_t]
                    rw [ite_eq_left hk30] at hcard; rw [hisng, ite_eq_left rfl]; omega
                  · rw [ite_eq_right hk30] at hcard; omega
                · have h := hSspec W hW
                  exact ⟨h.1, h.2.1, hgeo_to_kept W h.1 h.2.1 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  -- Phase 2: peel `fs_p2` (`1 ≤ t`, `¬ G230`, `¬ isPers24BShape2b`) via `seq_peel_mode2` + `rung_mode2_split_77`!
  let T_p2 := Γ_rem.image ZP_of
  have hcov_p2 : ∀ γ ∈ Γ_rem, ∃ ZP ∈ T_p2, (∃ F ∈ fs_p2, toGeneric F ∈ ZP) ∧ ZP ≤ markIdeal (extend (s γ)) := by
    intro γ hγ
    obtain ⟨F, hFfs, hFZ⟩ := hfs_cov (ZP_of γ) (Finset.mem_image_of_mem ZP_of (hrem_sub hγ))
    obtain ⟨F', hF'nd, hass⟩ := dedupAssoc_exists fs F hFfs
    have hF'Z : toGeneric F' ∈ ZP_of γ := (mem_ideal_iff_of_associated_toGen hass (ZP_of γ)).mp hFZ
    have hnotp1 : isP1 F' = false := by
      cases hp : isP1 F'
      · rfl
      · exfalso
        exact hrem_ne γ hγ F' (List.mem_filter.mpr ⟨hF'nd, hp⟩)
          (K1_13_6_1.mem_markIdeal.mp ((hZP_in γ (hrem_sub hγ)).2.2.2 hF'Z))
    exact ⟨ZP_of γ, Finset.mem_image_of_mem ZP_of hγ,
      ⟨F', List.mem_filter.mpr ⟨hF'nd, by rw [hnotp1]; rfl⟩, hF'Z⟩, (hZP_in γ (hrem_sub hγ)).2.2.2⟩
  let isP30ng2 : Row 4 → Bool := fun F =>
    decide ((shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3 ∧ IsKeptFactor B_8K30 (toGen F))
  let costP2 : Row 4 → ℕ := fun F =>
    1320000000000 * linWeight 1 7 0 (shape F) +
    (if isP30ng2 F then 290000000000 * linWeight 1 7 0 (shape F) else 0)
  obtain ⟨Γ_bad2, S_p2, Γ₂_p2, hbad2_sub, hSp2_sub, hSp2_card, hbad2_card, hdisj_p2, hcov_p2_eq, hSp2_spec⟩ :=
    seq_peel_mode2 hm B_24K1 fs_p2 Γ_rem (hrem_sub.trans hsub) T_p2 hcov_p2 costP2 scardF (by
      intro F hFp2 Γ_cur T_cur hcur_sub hTcur_sub hTF hcov_cur
      have hFp2f := List.mem_filter.mp hFp2
      have hFnd : F ∈ fs_nd := hFp2f.1
      have hF_ir := hnd_irr F hFnd
      have hnotp1 : ¬ ((shape F).t = 0 ∨ IsKeptFactor B_230 (toGen F) ∨
          isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∨
          ((shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3 ∧ ¬ IsKeptFactor B_8K30 (toGen F))) := by
        have h1 : isP1 F = false := by simpa using hFp2f.2
        simpa [isP1] using h1
      have ht1 : 1 ≤ (shape F).t := by omega
      have hnot230 : ¬ IsKeptFactor B_230 (toGen F) := fun h => hnotp1 (Or.inr (Or.inl h))
      have hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
        cases h : isPers24BShape2b (shape F).b (shape F).j (shape F).t
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inl h))) hnotp1
      have hsh := shape4_toGen F
      have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
      have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
        have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
      have hb1 : 1 ≤ (shape F).b := by omega
      have hw_eq : linWeight 1 7 0 (shape F) = (shape F).b + 7 * (shape F).j := by unfold linWeight; simp
      have hFW : (shape F).b + 7 * (shape F).j ≤ 605 := by
        have h1 : linWeight 1 7 0 (shape F) ≤ (fs_nd.map fun G => linWeight 1 7 0 (shape G)).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨F, hFnd, rfl⟩)
        rw [hw_eq] at h1; omega
      have hcur_22 : Γ_cur ⊆ Γ_24K22 := hcur_sub.trans hrem_sub
      have hcur_Γ : Γ_cur ⊆ Γ := hcur_22.trans hsub
      obtain ⟨tb0, tb1, tj0, tj1, tt0, tt1, mode, M, we,
        hb0', hb1', hj0', hj1', ht0', ht1'', htb1_580, htj1_82, h3tt1, htb0_1, htj0_3, htt0_1, hleaf⟩ :=
        checkRungR3Tree76_sound treeR3_zeroAnc_76 1 584 3 86 1 28
          (shape F).b (shape F).j (shape F).t treeR3_zeroAnc_76_ok
          hb1 (by omega) (by omega) (by omega) ht1 (by omega) hb1 le_rfl h3t hjt hFW
      -- Since `isPers24BShape2b = false`, `mode = 0` is impossible by `maxPersistentB24B_antitone`!
      have hmode2 : 1 ≤ M ∧ 1 ≤ we ∧
          Koala6978.Jet4.Subcase2bBoxUb.checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
            (layerNeed24000_6976 - 22 * 1911342284634230) M we = true ∧
          rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ costP2 F := by
        rcases hleaf with ⟨_, hj10, htt3, hmb⟩ | ⟨_, hM, hwe, hchk, hcost⟩ | ⟨_, hb4, hj11, ht3, hM, hwe, hchk, hcost⟩
        · exfalso
          have hmb' := hmb.trans (maxPersistentB24B_antitone (shape F).j tj1 (by omega) hj1' hj10)
          have htrue : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, by omega⟩, hb1'.trans hmb'⟩
          rw [htrue] at hnp; exact Bool.noConfusion hnp
        · exact ⟨hM, hwe, hchk, hcost.trans (by dsimp only [costP2]; rw [hw_eq]; omega)⟩
        · have hk30 : IsKeptFactor B_8K30 (toGen F) := by
            by_contra hnk30; exact hnotp1 (Or.inr (Or.inr (Or.inr ⟨hb4, hj11, ht3, hnk30⟩)))
          have his2 : isP30ng2 F = true := by simp [isP30ng2, hb4, hj11, ht3, hk30]
          exact ⟨hM, hwe, hchk, hcost.trans (by dsimp only [costP2]; rw [his2, ite_eq_left rfl, hw_eq]; omega)⟩
      have hnot22 : ¬ IsKeptFactor B_24K22_76 (toGen F) := fun hk => by
        have := (isPers24B_of_kept_24K22 B_24K22_76 B_24K60 h22_box h22_sym h22_need h22_sh h60_sh
          h60_same_U h60_same_max hF_ir.2 ht1 hk).1
        rw [this] at hnp; exact Bool.noConfusion hnp
      have hnot1 : ¬ IsKeptFactor B_24K1 (toGen F) := hnot_1_of_not_22 _ hnot22
      have ht_lt : (shape F).t < K1.p := lt_of_le_of_lt (by omega : (shape F).t ≤ 28) (by decide)
      obtain ⟨S_F, hSF_card, _, hSF_cov⟩ := kept_24K1_surfaces_on_factor_card_le B_24K1 h1_box h1_sh
        hF_ir.1 hF_ir.2 ht1 ht_lt hnot1
      have hSF_scard : S_F.card ≤ scardF F := by
        have hbb : (shape F).b * (shape F).b ≤ (shape F).b * 605 := Nat.mul_le_mul_left _ (by omega)
        dsimp only [scardF]; rw [hw_eq]; omega
      have hTcur_all : ∀ ZP ∈ T_cur, ZP.IsPrime ∧ ZP.height = 2 ∧ IsKeptSurface B_24K22_76 ZP ∧
          ∃ γ ∈ Γ_24K22, ZP ≤ markIdeal (extend (s γ)) := fun ZP hZP => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp (hTcur_sub hZP)
        have h := hZP_in γ (hrem_sub hγ)
        exact ⟨h.1, h.2.1, h.2.2.1, γ, hrem_sub hγ, h.2.2.2⟩
      -- Helper converting `(Γ_k, S_k, gOf)` from `rung_mode2_split_77` into pairwise-disjoint `(Γ_k, S_k, Γ₂)` with `GoodSurface2b`!
      have hwrap : ∀ {F' : Row 4} (hF'_irr : Irreducible F') (hF'_t1 : 1 ≤ (shape F').t)
          (hass : Associated (toGen F) (toGen F'))
          (Γ_k : Finset K) (S_k : Finset (Ideal GeoJets)) (gOf : Ideal GeoJets → Row 4),
          Γ_k ⊆ Γ_cur → S_k ⊆ T_cur →
          (Γ_cur \ Γ_k).card ≤ rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 →
          (∀ W ∈ S_k, toGeneric F' ∈ W ∧ IsKeptSurface B_24K1 W ∧
            (∃ Q_d : Row 4, ¬ F' ∣ Q_d ∧ (shape F').b * (shape Q_d).b < K1.p ∧ (intersectionIdeal F' Q_d).IsMinimalPrime W) ∧
            InBox (shape (gOf W)) ⟨tb1, tj1, tt1⟩ ∧ toGeneric (gOf W) ∈ W ∧ toGeneric (separant (gOf W)) ∉ W ∧
            Invariant (gOf W) W ∧ toGeneric (K1_13_6.membershipTest (gOf W)) ∉ W) →
          (∀ γ ∈ Γ_k, ∃ W ∈ S_k, W ≤ markIdeal (extend (s γ)) ∧
            atJet (separant (gOf W)) (extend (s γ)) ≠ 0 ∧
            ∀ C : K1_13_6_3.JetIdeal,
              (divisorIdeal W (K1_13_6.membershipTest (gOf W))).IsMinimalPrime C →
              Invariant (gOf W) C → ¬ C ≤ markIdeal (extend (s γ))) →
          ∃ (Γ_k' : Finset K) (S_k' : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K),
            Γ_k' ⊆ Γ_cur ∧ S_k' ⊆ T_cur ∧ S_k'.card ≤ scardF F ∧ (Γ_cur \ Γ_k').card ≤ costP2 F ∧
            (S_k' : Set (Ideal GeoJets)).PairwiseDisjoint Γ₂ ∧ Γ_k' = S_k'.biUnion Γ₂ ∧
            ∀ W ∈ S_k', W.IsPrime ∧ W.height = 2 ∧ IsKeptSurface B_24K1 W ∧
              Γ₂ W ⊆ Γ_k' ∧ (∀ γ ∈ Γ₂ W, W ≤ markIdeal (extend (s γ))) ∧
              (2 ≤ (Γ₂ W).card → Nonempty (GoodSurface2b hm W (Γ₂ W))) := by
        intro F' hF'_irr hF'_t1 hass Γ_k S_k gOf hksub hSsub hcard hSsp hcovk
        let pickW : K → Ideal GeoJets := fun γ => if h : γ ∈ Γ_k then Classical.choose (hcovk γ h) else ⊥
        let Γ₂ : Ideal GeoJets → Finset K := fun W => Γ_k.filter fun γ => pickW γ = W
        have hpick_sp : ∀ γ (h : γ ∈ Γ_k), pickW γ ∈ S_k ∧ pickW γ ≤ markIdeal (extend (s γ)) ∧
            atJet (separant (gOf (pickW γ))) (extend (s γ)) ≠ 0 ∧
            ∀ C : K1_13_6_3.JetIdeal,
              (divisorIdeal (pickW γ) (K1_13_6.membershipTest (gOf (pickW γ)))).IsMinimalPrime C →
              Invariant (gOf (pickW γ)) C → ¬ C ≤ markIdeal (extend (s γ)) := fun γ h => by
          dsimp only [pickW]; rw [dite_eq_left h]; exact Classical.choose_spec (hcovk γ h)
        have hSk_sub_SF : S_k ⊆ S_F := fun W hW => by
          have hT := hTcur_all W (hSsub hW)
          have hS := hSsp W hW
          exact hSF_cov W hT.1 hT.2.1 hS.2.1 ((mem_ideal_iff_of_associated_toGen hass W).mpr hS.1)
        refine ⟨Γ_k, S_k, Γ₂, hksub, hSsub, (Finset.card_le_card hSk_sub_SF).trans hSF_scard,
          hcard.trans hmode2.2.2.2, ?_, ?_, ?_⟩
        · intro W₁ _ W₂ _ hne; change Disjoint (Γ₂ W₁) (Γ₂ W₂)
          rw [Finset.disjoint_left]; intro γ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · ext γ; simp only [Finset.mem_biUnion, Γ₂, Finset.mem_filter]
          exact ⟨fun hγ => ⟨pickW γ, (hpick_sp γ hγ).1, hγ, rfl⟩, fun ⟨_, _, hγ, _⟩ => hγ⟩
        · intro W hW
          have hT := hTcur_all W (hSsub hW)
          have hS := hSsp W hW
          obtain ⟨Q_d, hndvd_d, hprod_d, hmin_d⟩ := hS.2.2.1
          have hg_box := hS.2.2.2.1
          refine ⟨hT.1, hT.2.1, hS.2.1, Finset.filter_subset _ _,
            fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1,
            fun _ => ⟨goodSurface2b_of_witness_le500 hm hT.1 hT.2.1
              ((Finset.filter_subset _ _).trans (hksub.trans hcur_Γ))
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.1)
              (desc_of_minPrime_pair hF'_irr hF'_t1 hndvd_d hprod_d hmin_d)
              ⟨hg_box.1.trans (by dsimp only; omega), hg_box.2.1.trans (by dsimp only; omega),
                hg_box.2.2.trans (by dsimp only; omega)⟩
              hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2
              (fun γ hγ => by have hf := Finset.mem_filter.mp hγ; rw [← hf.2]; exact (hpick_sp γ hf.1).2.2.1)
              (fun γ hγ C hCm hCinv => by
                have hf := Finset.mem_filter.mp hγ
                have hCm' : (divisorIdeal (pickW γ) (K1_13_6.membershipTest (gOf (pickW γ)))).IsMinimalPrime C := by
                  simpa only [hf.2] using hCm
                have hCinv' : Invariant (gOf (pickW γ)) C := by simpa only [hf.2] using hCinv
                exact (hpick_sp γ hf.1).2.2.2 C hCm' hCinv')⟩⟩
      by_cases hdvd230 : F ∣ Q_230
      · obtain ⟨F₀, hF₀_mem, hass, _, hsep_bp24, hsep_tw2⟩ := hfacs_cov F hF_ir.1 hF_ir.2 ht1 hdvd230
        have hF₀_sp := hfacs_spec F₀ hF₀_mem
        have hF₀_gen : Irreducible (toGen F₀) := hass.irreducible hF_ir.2
        have hsh_eq : shape F = shape F₀ := shape_eq_of_associated_toGen_r hF_ir.1.ne_zero hass
        have hnot230₀ : ¬ IsKeptFactor B_230 (toGen F₀) := fun hk => hnot230 fun r hr P hP =>
          (pow_dvd_pow_of_dvd hass.dvd _).trans (hk r hr P hP)
        obtain ⟨Q_F, hQF_ndvd, hQF_b, hQF_j, hQF_ord⟩ := exists_cut_of_not_kept_bank B_230 hF₀_gen hnot230₀
        rw [h230_box] at hQF_b hQF_j; dsimp only at hQF_b hQF_j; rw [h230_sh] at hQF_ord
        have hQF_t : (shape Q_F).t ≤ 43 := by
          have h3 := shape4_three_t_le_j (toGen Q_F); rw [shape4_toGen] at h3; omega
        obtain ⟨Γ_k, S_k, gOf, hksub, hSsub, hcard, hSsp, hcovk⟩ := rung_mode2_split_77 hm hcur_Γ
          B_24K22_76 B_24K1 2
          (by rw [h22_box]; rfl) (by rw [h22_box]; rfl) (by rw [h22_box]; decide)
          (by rw [h22_box]; decide) (by rw [h22_box]; decide)
          (by rw [h22_sym]; decide) (by rw [h22_need, h22_sh, h22_sym]; decide)
          (c_out := (32160, 13920, 0)) (by rw [h1_box]) (by rw [h1_box])
          ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) h1_sh
          (⟨hQF_b, hQF_j, hQF_t⟩ : InBox (shape Q_F) ⟨308, 129, 43⟩) true
          BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_22 hγ))
          hF₀_sp.1 hF₀_gen hQF_ndvd
          ⟨hsep_bp24, hsep_tw2, fun γ hγ hs => atJet_zero_of_orderAt_pos le_rfl (hQF_ord γ hγ hs)⟩
          (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
          ⟨hsh_eq ▸ hb1', hsh_eq ▸ hj1', hsh_eq ▸ ht1''⟩
          ⟨hsh_eq ▸ hb0', hsh_eq ▸ hj0', hsh_eq ▸ ht0'⟩
          (hsh_eq ▸ ht1) (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
          T_cur (fun ZP hZP => by
            have hT := hTcur_all ZP hZP
            refine ⟨hT.1, hT.2.1, hT.2.2.1, fun _ => ?_⟩
            have hF₀Z : toGeneric F₀ ∈ ZP := (mem_ideal_iff_of_associated_toGen hass ZP).mp (hTF ZP hZP)
            have hQ230Z : toGeneric Q_230 ∈ ZP := by
              obtain ⟨R, hR⟩ := hF₀_sp.2.2
              rw [hR, ← genToGeo_toGen, map_mul, map_mul, genToGeo_toGen, genToGeo_toGen]
              exact ZP.mul_mem_right _ hF₀Z
            exact hBad_Q230_24 ZP hT.1 hT.2.1 hT.2.2.1 hQ230Z hT.2.2.2)
          (fun γ hγ => by
            obtain ⟨ZP, hZP, hZle⟩ := hcov_cur γ hγ
            exact ⟨ZP, hZP, (mem_ideal_iff_of_associated_toGen hass ZP).mp (hTF ZP hZP), hZle⟩)
          hmode2.1 hmode2.2.1
          (by rw [h22_box, h22_sym, h22_need, h22_sh]; exact hmode2.2.2.1)
        rw [h1_sh] at hcard
        exact hwrap hF₀_sp.1 (hsh_eq ▸ ht1) hass Γ_k S_k gOf hksub hSsub hcard hSsp hcovk
      · obtain ⟨Γ_k, S_k, gOf, hksub, hSsub, hcard, hSsp, hcovk⟩ := rung_mode2_split_77 hm hcur_Γ
          B_24K22_76 B_24K1 2
          (by rw [h22_box]; rfl) (by rw [h22_box]; rfl) (by rw [h22_box]; decide)
          (by rw [h22_box]; decide) (by rw [h22_box]; decide)
          (by rw [h22_sym]; decide) (by rw [h22_need, h22_sh, h22_sym]; decide)
          (c_out := (32160, 13920, 0)) (by rw [h1_box]) (by rw [h1_box])
          ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by decide) (by decide) h1_sh
          hQ230_box false
          BadPairs_24 hBad_24 (fun γ hγ => hnot_g2_24 γ (hcur_22 hγ))
          hF_ir.1 hF_ir.2 hdvd230 hQ230_on
          (b0 := tb0) (b1 := tb1) (j0 := tj0) (j1 := tj1) (t0 := tt0) (t1 := tt1)
          ⟨hb1', hj1', ht1''⟩ ⟨hb0', hj0', ht0'⟩
          ht1 (by omega) (by omega) (by omega) h3tt1 (by omega) (by omega)
          T_cur (fun ZP hZP => by
            have hT := hTcur_all ZP hZP
            exact ⟨hT.1, hT.2.1, hT.2.2.1, fun hQ => hBad_Q230_24 ZP hT.1 hT.2.1 hT.2.2.1 hQ hT.2.2.2⟩)
          (fun γ hγ => by
            obtain ⟨ZP, hZP, hZle⟩ := hcov_cur γ hγ
            exact ⟨ZP, hZP, hTF ZP hZP, hZle⟩)
          hmode2.1 hmode2.2.1
          (by rw [h22_box, h22_sym, h22_need, h22_sh]; exact hmode2.2.2.1)
        rw [h1_sh] at hcard
        exact hwrap hF_ir.1 ht1 (Associated.refl _) Γ_k S_k gOf hksub hSsub hcard hSsp hcovk)
  -- Combine Phase 1 (`S_p1`, `Γ₂_p1`) and Phase 2 (`S_p2`, `Γ₂_p2`)!
  have hdisj_S : Disjoint S_p1 S_p2 := by
    rw [Finset.disjoint_left]; intro W h1 h2
    obtain ⟨F, hFp1, hFW⟩ := (hSp1_spec W h1).2.2.2.1
    obtain ⟨γ, hγ⟩ := (hSp2_spec W h2).2.2.2.1
    have hγ_rem : γ ∈ Γ_rem := Finset.sdiff_subset ((hSp2_spec W h2).2.2.2.2.1 hγ)
    exact hrem_ne γ hγ_rem F hFp1 (K1_13_6_1.mem_markIdeal.mp ((hSp2_spec W h2).2.2.2.2.2.1 γ hγ hFW))
  let Γ_bad := Γ_bad1 ∪ Γ_bad2
  let S_keep := S_p1 ∪ S_p2
  let Γ₂ : Ideal GeoJets → Finset K := fun W => if W ∈ S_p1 then Γ₂_p1 W else Γ₂_p2 W
  have h1_sub : Γ_24K22 \ (Γ_rem ∪ Γ_bad1) ⊆ Γ_24K22 \ Γ_bad := fun γ hγ => by
    have hd := Finset.mem_sdiff.mp hγ
    refine Finset.mem_sdiff.mpr ⟨hd.1, fun hb => ?_⟩
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact hd.2 (Finset.mem_union_right _ hb1)
    · exact hd.2 (Finset.mem_union_left _ (hbad2_sub hb2))
  have h2_sub : Γ_rem \ Γ_bad2 ⊆ Γ_24K22 \ Γ_bad := fun γ hγ => by
    have hd := Finset.mem_sdiff.mp hγ
    refine Finset.mem_sdiff.mpr ⟨hrem_sub hd.1, fun hb => ?_⟩
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact Finset.disjoint_left.mp hdisj_rb1 hd.1 hb1
    · exact hd.2 hb2
  have hdisj_k : Disjoint (Γ_24K22 \ (Γ_rem ∪ Γ_bad1)) (Γ_rem \ Γ_bad2) := by
    rw [Finset.disjoint_left]; intro γ h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ (Finset.sdiff_subset h2))
  have hcov_all : Γ_24K22 \ Γ_bad = S_keep.biUnion Γ₂ := by
    have hpart : Γ_24K22 \ Γ_bad = (Γ_24K22 \ (Γ_rem ∪ Γ_bad1)) ∪ (Γ_rem \ Γ_bad2) := by
      ext γ; constructor
      · intro hγ
        have hd := Finset.mem_sdiff.mp hγ
        by_cases hr : γ ∈ Γ_rem
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr, fun hb2 => hd.2 (Finset.mem_union_right _ hb2)⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hd.1, fun hu => by
            rcases Finset.mem_union.mp hu with hr' | hb1; exact hr hr'; exact hd.2 (Finset.mem_union_left _ hb1)⟩)
      · intro hγ; rcases Finset.mem_union.mp hγ with h1 | h2; exact h1_sub h1; exact h2_sub h2
    rw [hpart, hcov_p1, hcov_p2_eq, show S_keep = S_p1 ∪ S_p2 from rfl, Finset.union_biUnion]
    congr 1
    · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_left hW).symm
    · exact Finset.biUnion_congr rfl fun W hW => (ite_eq_right (Finset.disjoint_right.mp hdisj_S hW)).symm
  have hw_split : (fs_p1.map fun F => linWeight 1 7 0 (shape F)).sum +
      (fs_p2.map fun F => linWeight 1 7 0 (shape F)).sum =
      (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum :=
    list_sum_filter_add_not fs_nd isP1 (fun F => linWeight 1 7 0 (shape F))
  have hS_card : S_keep.card ≤ 20000000 := by
    have h1 : S_keep.card ≤ (fs_p1.map scardF).sum + (fs_p2.map scardF).sum :=
      (Finset.card_union_le S_p1 S_p2).trans (Nat.add_le_add hSp1_card hSp2_card)
    have h2 : (fs_p1.map scardF).sum + (fs_p2.map scardF).sum =
        32765 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [scardF]; rw [list_map_mul_sum, list_map_mul_sum, ← Nat.mul_add, hw_split]
    have h3 : 32765 * 605 ≤ 20000000 := by norm_num
    omega
  have hbad_card : Γ_bad.card + 1320000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤
      798600000000000 +
      290000000000 * (∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G)) +
      155000000000 * (∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G)) +
      290000000000 * (∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G)) := by
    have h1 : Γ_bad.card ≤ (fs_p1.map costP1).sum + (fs_p2.map costP2).sum :=
      (Finset.card_union_le Γ_bad1 Γ_bad2).trans (Nat.add_le_add hbad1_card hbad2_card)
    have hp1_eq : (fs_p1.map costP1).sum =
        1320000000000 * (fs_p1.map fun F => linWeight 1 7 0 (shape F)).sum +
        290000000000 * ((fs_p1.filter isG230p30).map fun F => linWeight 1 7 0 (shape F)).sum +
        155000000000 * ((fs_p1.filter isP30np).map fun F => linWeight 1 7 0 (shape F)).sum +
        290000000000 * ((fs_p1.filter isP30ng).map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [costP1]
      rw [list_map_add_sum, list_map_add_sum, list_map_add_sum, list_map_mul_sum,
        list_sum_filter_ite, list_sum_filter_ite, list_sum_filter_ite,
        list_map_mul_sum, list_map_mul_sum, list_map_mul_sum]
    have hp2_eq : (fs_p2.map costP2).sum =
        1320000000000 * (fs_p2.map fun F => linWeight 1 7 0 (shape F)).sum +
        290000000000 * ((fs_p2.filter isP30ng2).map fun F => linWeight 1 7 0 (shape F)).sum := by
      dsimp only [costP2]; rw [list_map_add_sum, list_map_mul_sum, list_sum_filter_ite, list_map_mul_sum]
    have hpw_p1 : fs_p1.Pairwise fun A B => ¬ Associated (toGen A) (toGen B) := hnd_pw.filter isP1
    have h1_le : ((fs_p1.filter isG230p30).map fun F => linWeight 1 7 0 (shape F)).sum ≤
        ∑ G ∈ G230_p_30, linWeight 1 7 0 (shape G) :=
      list_pw_map_w17_le_finset (hpw_p1.filter isG230p30)
        (fun F hF => (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp hF).1).1).1)
        (fun F hF => by
          have hf := List.mem_filter.mp hF
          have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by
            simpa [isG230p30] using hf.2
          have hir := hnd_irr F (List.mem_filter.mp hf.1).1
          exact hG230_p30_cov F hir.1 hir.2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2)
    have h2_le : ((fs_p1.filter isP30np).map fun F => linWeight 1 7 0 (shape F)).sum ≤
        ∑ G ∈ P30_G230_np, linWeight 1 7 0 (shape G) :=
      list_pw_map_w17_le_finset (hpw_p1.filter isP30np)
        (fun F hF => (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp hF).1).1).1)
        (fun F hF => by
          have hf := List.mem_filter.mp hF
          have hsp : 1 ≤ (shape F).t ∧ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = false := by
            simpa [isP30np] using hf.2
          have hir := hnd_irr F (List.mem_filter.mp hf.1).1
          exact hP30_np_cov F hir.1 hir.2 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2)
    have h3_le : ((fs_p1.filter isP30ng).map fun F => linWeight 1 7 0 (shape F)).sum +
        ((fs_p2.filter isP30ng2).map fun F => linWeight 1 7 0 (shape F)).sum ≤
        ∑ G ∈ P30_nonG230, linWeight 1 7 0 (shape G) := by
      rw [← List.sum_append, ← List.map_append]
      have hpw_comb : ((fs_p1.filter isP30ng) ++ (fs_p2.filter isP30ng2)).Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) := by
        refine List.pairwise_append.mpr ⟨hpw_p1.filter isP30ng, (hnd_pw.filter _).filter isP30ng2, fun a ha b hb hass => ?_⟩
        have ha1 := List.mem_filter.mp (List.mem_filter.mp ha).1
        have hb2 := List.mem_filter.mp (List.mem_filter.mp hb).1
        have hne : a ≠ b := fun he => by subst he; simp [ha1.2] at hb2
        have hnot : ∀ l : List (Row 4), l.Pairwise (fun A B => ¬ Associated (toGen A) (toGen B)) →
            ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ¬ Associated (toGen x) (toGen y) := by
          intro l; induction l with
          | nil => simp
          | cons u tl ih =>
            intro hp x hx y hy hxy; rw [List.pairwise_cons] at hp
            rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hp.1 y hy'
            · exact fun h => hp.1 x hx' h.symm
            · exact ih hp.2 x hx' y hy' hxy
        exact hnot fs_nd hnd_pw a ha1.1 b hb2.1 hne hass
      refine list_pw_map_w17_le_finset hpw_comb (fun F hF => ?_) (fun F hF => ?_)
      · rcases List.mem_append.mp hF with h1 | h2
        · exact (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp h1).1).1).1
        · exact (hnd_irr F (List.mem_filter.mp (List.mem_filter.mp h2).1).1).1
      · rcases List.mem_append.mp hF with h1 | h2
        · have hf := List.mem_filter.mp h1
          have hsp : 1 ≤ (shape F).t ∧ ¬ IsKeptFactor B_230 (toGen F) ∧ IsKeptFactor B_8K30 (toGen F) ∧
              isPers24BShape2b (shape F).b (shape F).j (shape F).t = true := by simpa [isP30ng] using hf.2
          have hir := hnd_irr F (List.mem_filter.mp hf.1).1
          exact hP30_ng_cov F hir.1 hir.2 hsp.1 hsp.2.1 hsp.2.2.1 (Or.inl hsp.2.2.2)
        · have hf := List.mem_filter.mp h2
          have hf2 := List.mem_filter.mp hf.1
          have hsp : (shape F).b = 4 ∧ (shape F).j = 11 ∧ (shape F).t = 3 ∧ IsKeptFactor B_8K30 (toGen F) := by
            simpa [isP30ng2] using hf.2
          have hnot230 : ¬ IsKeptFactor B_230 (toGen F) := fun h230 => by
            have h1 : isP1 F = false := by simpa using hf2.2
            have hp1 : isP1 F = true := by simp [isP1, h230]
            rw [hp1] at h1; exact Bool.noConfusion h1
          have hir := hnd_irr F hf2.1
          exact hP30_ng_cov F hir.1 hir.2 (by omega) hnot230 hsp.2.2.2 (Or.inr ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩)
    have h1180 : 1320000000000 * (fs_nd.map fun F => linWeight 1 7 0 (shape F)).sum +
        1320000000000 * (K_200.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 798600000000000 := by
      have hmul := Nat.mul_le_mul_left 1320000000000 hnd_sum
      have : 1320000000000 * 605 = 798600000000000 := by norm_num
      omega
    have hm1 := Nat.mul_le_mul_left 290000000000 h1_le
    have hm2 := Nat.mul_le_mul_left 155000000000 h2_le
    have hm3 := Nat.mul_le_mul_left 290000000000 h3_le
    omega
  refine ⟨Γ_bad, S_keep, Γ₂, Finset.union_subset hbad1_sub (hbad2_sub.trans hrem_sub),
    hS_card, hbad_card, ?_, hcov_all, ?_⟩
  · intro W₁ h1 W₂ h2 hne
    change Disjoint (Γ₂ W₁) (Γ₂ W₂)
    rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
    · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_left h2a]; exact hdisj_p1 h1a h2a hne
    · dsimp only [Γ₂]; rw [ite_eq_left h1a, ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
      exact hdisj_k.mono (hSp1_spec W₁ h1a).2.2.2.2.2.1 (hSp2_spec W₂ h2b).2.2.2.2.1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b), ite_eq_left h2a]
      exact hdisj_k.symm.mono (hSp2_spec W₁ h1b).2.2.2.2.1 (hSp1_spec W₂ h2a).2.2.2.2.2.1
    · dsimp only [Γ₂]; rw [ite_eq_right (Finset.disjoint_right.mp hdisj_S h1b),
        ite_eq_right (Finset.disjoint_right.mp hdisj_S h2b)]
      exact hdisj_p2 h1b h2b hne
  · intro W hW
    rcases Finset.mem_union.mp hW with h1 | h2
    · have h := hSp1_spec W h1
      have hG2 : Γ₂ W = Γ₂_p1 W := ite_eq_left h1
      rw [hG2]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.trans h1_sub, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    · have h := hSp2_spec W h2
      have hG2 : Γ₂ W = Γ₂_p2 W := ite_eq_right (Finset.disjoint_right.mp hdisj_S h2)
      rw [hG2]
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans h2_sub, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end
end Koala6978.Jet4.Subcase2bAncRungs
