import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsD
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsE
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryDefsF
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncillaryCore

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

/-!
# Auxiliary 69.76 Dispatchers (`Jet4_Subcase2bAncillaryCore2`)

Provides:
1. `isPers24B_of_kept_24K22`: every `t ≥ 1` `24K@22`-kept factor is `Pers24B` & `24K@60`-kept (hence in `T1`).
2. `kept_p8k30_factor_shape` & `kept_p8k30_prod_w17_le` (`≤ 97`).
3. `g230_dispatch_k200`: `PR0 \ T1 → T_24K1` at `l1 = 61` (`≤ 1,273 B * W17`, pure BVP, `S_keep.card ≤ 1,500,000`).
4. `g230_dispatch_p30_to22` (`≤ 459 B * W17` → `T_24K22`), `g230_dispatch_p30_R3_np` (`G_230`, `≤ 1,658 B * W17`),
   `g230_dispatch_p30_R3_ng` (`¬ G_230`, `≤ 1,273 B * W17`, zero `BadPairs`).
5. `g230_dispatch_p60_R2` (`G_230`, `≤ 340 B * W17`), `g230_dispatch_p60_R2_ng` (`¬ G_230`, `≤ 219 B * W17`, zero `BadPairs`).
6. `anchor66_row4_ng_bound_76` (`≤ 32 B * W17`), `anchor66_row4_g230_pers_bound_76` (`≤ 56 B * W17`),
   `anchor66_row4_g230_np_bound_76` (`≤ 155 B * W17`).
-/

namespace Koala6978.Jet4.Subcase2bAncillaryCore2

noncomputable section

open Finset MvPolynomial
open K1 (I K)
open K1_13 (Geom Row Shape InBox extend shape atJet OrderAt)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant markIdeal)
open Koala6978.Jet4.Descent (Messages6977 pr714LayerNeed77)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq linWeight)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen shape4_toGen)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data IsKeptFactor)
open Koala6978.Jet4.Subcase2bCase2aCut (IsGeoKeptSurface)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 checkFactorFailBox4Weff
  not_isKeptFactor_of_box4Ub_lt)
open Koala6978.Jet4.Subcase2b5D (GlobalDim2Cont)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bAncillaryDefs
open Koala6978.Jet4.Subcase2bAncillaryCore
open scoped BigOperators Classical

/-! ### Section 1: `24K@22 → Pers24B` & `Pers_8K30` Envelope (`≤ 97`) -/

theorem isPers24B_of_kept_24K22 {Γ : Finset K} {s : K → Polynomial K}
    (B_24K22 B_24K60 : Bank4Data Γ s)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sym : B_24K22.symCount = symCount24000)
    (h22_need : B_24K22.layerNeed = layerNeed24000_6976) (h22_sh : B_24K22.shift = 22)
    (h60_sh : B_24K60.shift = 60) (h_same_U : ∀ r, B_24K60.U r = B_24K22.U r)
    (h_same_max : B_24K60.maxOrder = B_24K22.maxOrder)
    {F : Row 4} (hF : Irreducible (toGen F)) (ht1 : 1 ≤ (shape F).t)
    (hkept22 : IsKeptFactor B_24K22 (toGen F)) :
    isPers24BShape2b (shape F).b (shape F).j (shape F).t = true ∧ IsKeptFactor B_24K60 (toGen F) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hj3 : 3 ≤ (shape F).j := by omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hj10 : (shape F).j ≤ 10 := by
    by_contra hgt; push Not at hgt
    exact not_isKeptFactor_of_box4Ub_lt B_24K22 (toGen F) hF.ne_zero
      (b := 1) (j := 11) (t := 1)
      (by rw [hsh]; exact hb1) (by rw [hsh]; omega) (by rw [hsh]; exact ht1)
      (by simp only [h22_box, h22_sym, h22_need, h22_sh]; exact k24_22_j11_kill) hkept22
  have hb_le : (shape F).b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j := by
    by_contra hgt; push Not at hgt
    have hchk := List.all_eq_true.mp k24_22_maxB_ok ((shape F).j - 3) (List.mem_range.mpr (by omega))
    simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hchk
    exact not_isKeptFactor_of_box4Ub_lt B_24K22 (toGen F) hF.ne_zero
      (b := Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B (shape F).j + 1) (j := (shape F).j) (t := 1)
      (by rw [hsh]; omega) (by rw [hsh]) (by rw [hsh]; exact ht1)
      (by simp only [h22_box, h22_sym, h22_need, h22_sh]; exact hchk) hkept22
  refine ⟨?_, ?_⟩
  · unfold isPers24BShape2b; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨ht1, by omega⟩, h3t⟩, hj10⟩, hb_le⟩
  · intro r hr P hPU
    have hr22 : r ∈ Finset.Icc (B_24K22.shift + 1) B_24K22.maxOrder :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, h_same_max ▸ (Finset.mem_Icc.mp hr).2⟩
    have hd := hkept22 r hr22 P (h_same_U r ▸ hPU)
    exact (pow_dvd_pow (toGen F) (by omega : r - B_24K60.shift ≤ r - B_24K22.shift)).trans hd

theorem kept_p8k30_factor_shape {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 30)
    {P : GenJets} (hP0 : P ≠ 0) (hb1 : 1 ≤ (shape4 P).b) (hkept : IsKeptFactor B P) :
    linWeight 1 7 0 (shape4 P) ≤ 97 ∧
    (1 ≤ (shape4 P).t → 3 ≤ (shape4 P).j ∧ (shape4 P).j ≤ 13 ∧ (shape4 P).b ≤ p8k30MaxB (shape4 P).j) := by
  by_cases ht1 : 1 ≤ (shape4 P).t
  · have h3t := shape4_three_t_le_j P
    have hj3 : 3 ≤ (shape4 P).j := by omega
    have hj13 : (shape4 P).j ≤ 13 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 14) (t := 1) hb1 (by omega) ht1
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k30_j14_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k30MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      have hchk := List.all_eq_true.mp p8k30_maxB_ok ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
      simp only [show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hchk
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k30MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 1)
        (by omega) le_rfl ht1 (by simp only [hBb, hBs, hBn, hBsh]; exact hchk) hkept
    have hw := List.all_eq_true.mp p8k30_w17_le ((shape4 P).j - 3) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, show (shape4 P).j - 3 + 3 = (shape4 P).j by omega] at hw
    exact ⟨by unfold linWeight; omega, fun _ => ⟨hj3, hj13, hb_le⟩⟩
  · have hj13 : (shape4 P).j ≤ 13 := by
      by_contra hgt; push Not at hgt
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := 1) (j := 14) (t := 0) hb1 (by omega) (Nat.zero_le _)
        (by simp only [hBb, hBs, hBn, hBsh]; exact p8k30_t0_j14_kill) hkept
    have hb_le : (shape4 P).b ≤ p8k30T0MaxB (shape4 P).j := by
      by_contra hgt; push Not at hgt
      have hchk := List.all_eq_true.mp p8k30_t0_maxB_ok (shape4 P).j (List.mem_range.mpr (by omega))
      exact not_isKeptFactor_of_box4Ub_lt B P hP0 (b := p8k30T0MaxB (shape4 P).j + 1) (j := (shape4 P).j) (t := 0)
        (by omega) le_rfl (Nat.zero_le _) (by simp only [hBb, hBs, hBn, hBsh]; exact hchk) hkept
    have hw := List.all_eq_true.mp p8k30_t0_w17_le (shape4 P).j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hw
    exact ⟨by unfold linWeight; omega, fun h => absurd h ht1⟩

theorem kept_p8k30_prod_w17_le {Γ : Finset K} {s : K → Polynomial K} (B : Bank4Data Γ s)
    (hBb : B.box = ⟨10667, 4667, 1390⟩) (hBs : B.symCount = symCount8000) (hBn : B.layerNeed = layerNeed8000) (hBsh : B.shift = 30)
    (l : List (Row 4)) (hirr : ∀ F ∈ l, Irreducible (toGen F))
    (hpw : l.Pairwise fun A B => ¬ Associated (toGen A) (toGen B))
    (hkept : ∀ F ∈ l, IsKeptFactor B (toGen F)) :
    (l.map fun F => linWeight 1 7 0 (shape F)).sum ≤ 97 := by
  cases l with
  | nil => simp
  | cons F tl =>
    have hPkept := isKeptFactor_prod B (F :: tl) hirr hpw hkept
    have hshape4_one : shape4 (1 : GenJets) = ⟨0, 0, 0⟩ := by
      have h1 : (1 : GenJets) = toGen (1 : Row 4) := (map_one toGen).symm
      rw [h1, shape4_toGen]; simp [shape, K1_13.indexDegree]
    have hprod_sh : ∀ ls : List (Row 4), (∀ G ∈ ls, Irreducible (toGen G)) →
        (ls.map toGen).prod ≠ 0 ∧
        (shape4 (ls.map toGen).prod).b = (ls.map fun G => (shape G).b).sum ∧
        (shape4 (ls.map toGen).prod).j = (ls.map fun G => (shape G).j).sum := by
      intro ls; induction ls with
      | nil => intro _; simp [hshape4_one]
      | cons G rest ih =>
        intro hi
        have hG := hi G List.mem_cons_self
        obtain ⟨hr0, hrb, hrj⟩ := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hm := shape4_mul_eq hG.ne_zero hr0; rw [shape4_toGen] at hm
        exact ⟨mul_ne_zero hG.ne_zero hr0, by omega, by omega⟩
    obtain ⟨hP0, hPb, hPj⟩ := hprod_sh (F :: tl) hirr
    have hFb1 : 1 ≤ (shape F).b := by
      by_contra h0; push Not at h0
      have htd : (toGen F).totalDegree = 0 := by change (shape4 (toGen F)).b = 0; rw [shape4_toGen]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : (toGen F).coeff 0 ≠ 0 := fun h => (hirr F List.mem_cons_self).ne_zero (by rw [hC, h, map_zero])
      exact (hirr F List.mem_cons_self).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hb1P : 1 ≤ (shape4 ((F :: tl).map toGen).prod).b := by rw [hPb, List.map_cons, List.sum_cons]; omega
    have hres := (kept_p8k30_factor_shape B hBb hBs hBn hBsh hP0 hb1P hPkept).1
    have hsum_eq : ((F :: tl).map fun G => linWeight 1 7 0 (shape G)).sum =
        linWeight 1 7 0 (shape4 ((F :: tl).map toGen).prod) := by
      unfold linWeight; simp only [one_mul, zero_mul, add_zero]; rw [hPb, hPj]
      have haux : ∀ ls : List (Row 4), (ls.map fun G => (shape G).b + 7 * (shape G).j).sum =
          (ls.map fun G => (shape G).b).sum + 7 * (ls.map fun G => (shape G).j).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      exact haux (F :: tl)
    rw [hsum_eq]; exact hres

/-! ### Section 2: Dispatchers for `K_200`, `Pers_8K30`, & `P8k60 \ P8k30 R2` -/

theorem g230_dispatch_k200 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_24K60 B_24K1 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_24K60.box = ⟨32160, 13920, 4320⟩) (h60_sh : B_24K60.shift = 60)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkeptPR : IsKeptFactor B_PR0 (toGen F))
    (hnot60 : ¬ IsKeptFactor B_24K60 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hshPR := kept_pr0_factor_shape B_PR0 hPR_box hPR_sym hPR_need hPR_sh hF_gen.ne_zero (by rwa [hsh]) hkeptPR
  rw [hsh] at hshPR
  have hcov_t := List.all_eq_true.mp k200Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤
      1273000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp k200Tiles_all_ok T hTm
    unfold checkK200Tile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 33 ∧ T.j1 ≤ 9 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : k200Tiles.all (fun t => decide (t.b1 ≤ 33 ∧ t.j1 ≤ 9 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_24K60 hF_gen hnot60
  rw [h60_box] at hQb hQj; dsimp only at hQb hQj; rw [h60_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
    (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := 61) (lZ := 2)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide)
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hFb : (shape F).b ≤ 33 := hTb.2.1.trans hTspec.1
  have hSc' : S_keep.card ≤ 1500000 :=
    hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
  exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p30_to22 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K30 B_24K22 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 459000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30To22Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p30To22Tiles_all_ok T hTm
  unfold checkP30To22Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30To22Tiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
    (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p30_R3_np {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 B_24K0 B_24K22 B_24K1 : Bank4Data Γ s)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h0_box : B_24K0.box = ⟨32160, 13920, 4320⟩) (h0_sym : B_24K0.symCount = symCount24000)
    (h0_need : B_24K0.layerNeed = layerNeed24000_6976) (h0_sh : B_24K0.shift = 0)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot22 : ¬ IsKeptFactor B_24K22 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1658000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30R3NpTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega,
    hnp, Bool.false_eq_true, ↓reduceIte] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p30R3NpTiles_all_ok T hTm
  unfold checkP30R3NpTile at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30R3NpTiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 32160 ∧ (shape Q₁).j ≤ 13920 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    rcases hchk.1.2 with h23 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_24K22 hF_gen hnot22
      rw [h22_box] at hb hj; dsimp only at hb hj; rw [h22_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h23.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_24K0 h0_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [h0_box, h0_sym, h0_need]; exact hw)
      rw [h0_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hFb : (shape F).b ≤ 43 := hTb.2.1.trans hTspec.1
  by_cases hm1 : T.m = 1
  · have hbr := hchk.2; rw [hm1] at hbr; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 2)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · have hbr := hchk.2; simp only [show (T.m == 1) = false from beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr
    obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K1
      (c1 := (32160, 13920, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 2) true
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hchk.1.1.1 hchk.1.1.2
      (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
      (by decide) (by decide) (by rw [h1_sh]) (by decide) BadPairs hBad hnot_g2
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    have hSc' : S_keep.card ≤ 1500000 :=
      hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
    exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hbr.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p30_R3_ng {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K30 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      S_keep.card ≤ 1500000 ∧
      (Γ_F \ Γ_keep).card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K1 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30R3NgTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega,
    hnp, Bool.false_eq_true, ↓reduceIte] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤
      1273000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp p30R3NgTiles_all_ok T hTm
    unfold checkP30R3NgTile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30R3NgTiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_230 hF_gen hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, hSc, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K1
    (c1 := (308, 129, 0)) (c_out := (32160, 13920, 0)) (l1 := 1) (lZ := 2)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) le_rfl
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hFb : (shape F).b ≤ 43 := hTb.2.1.trans hTspec.1
  have hSc' : S_keep.card ≤ 1500000 :=
    hSc.trans ((Nat.add_le_add (Nat.mul_le_mul hFb hFb) (Nat.mul_le_mul_right _ hFb)).trans (by decide))
  exact ⟨Γ_keep, S_keep, hks, hSc', hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p60_R2 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K0 B_8K60 B_8K30 B_24K22 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h80_box : B_8K0.box = ⟨10667, 4667, 1390⟩) (h80_sym : B_8K0.symCount = symCount8000)
    (h80_need : B_8K0.layerNeed = layerNeed8000) (h80_sh : B_8K0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    (BadPairs : Finset (Row 4 × Row 4))
    (hBad : ∀ pq ∈ BadPairs, ∃ b_a j_a t_a : ℕ,
      Irreducible pq.1 ∧ InBox (shape pq.1) ⟨b_a, j_a, t_a⟩ ∧ 1 ≤ (shape pq.1).t ∧
      t_a < K1.p ∧ j_a < K1.p ∧ ¬ (j_a = 3 ∧ t_a = 1) ∧ ¬ pq.1 ∣ pq.2 ∧
      K1_13.TrueWeightLE pq.1 2000000000 ∧ K1_13.TrueWeightLE pq.2 2000000000)
    (hnot_g2 : ∀ γ ∈ Γ_F, γ ∉ GlobalDim2Cont Γ s BadPairs)
    {F Q_PR : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hQPR_pair : (F, Q_PR) ∈ BadPairs) (hQPR_box : (shape Q_PR).b ≤ 4024 ∧ (shape Q_PR).j ≤ 1679)
    (hQPR_ord : ∀ γ ∈ Γ_F, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR (extend (s γ)) 1)
    (ht1 : 1 ≤ (shape F).t) (hkept60 : IsKeptFactor B_8K60 (toGen F))
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F)) (hnot30 : ¬ IsKeptFactor B_8K30 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 340000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh60 := (kept_p8k60_factor_shape B_8K60 h60_box h60_sym h60_need h60_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept60).2 (by rwa [hsh])
  rw [hsh] at hsh60
  have hcov_t := List.all_eq_true.mp p60R2Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p60R2Tiles_all_ok T hTm
  unfold checkP60R2Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 67 ∧ T.j1 ≤ 20 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p60R2Tiles.all (fun t => decide (t.b1 ≤ 67 ∧ t.j1 ≤ 20 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  have hcutPR (h : T.l1 = 1 ∨ checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    rcases h with h1 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, h1 ▸ ho⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hw)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  have hcut8K (h : T.l1 ≤ 31 ∨ checkFactorFailBox4Weff 10667 4667 1390 T.b0 T.j0 T.t0 symCount8000 layerNeed8000 1 T.l1 = true) :
      ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 10667 ∧ (shape Q₁).j ≤ 4667 ∧
        ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    rcases h with h31 | hw
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_8K30 hF_gen hnot30
      rw [h30_box] at hb hj; dsimp only at hb hj; rw [h30_sh] at ho
      exact ⟨Q₁, hp, hb, hj, fun γ hγ hs u hu => h31.trans (ho γ hγ hs u hu)⟩
    · obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_8K0 h80_sh hF_gen hchk.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [h80_box, h80_sym, h80_need]; exact hw)
      rw [h80_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  by_cases hm0 : T.m = 0
  · have hbr := hchk.2; rw [hm0] at hbr; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR hbr.1
    obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
      (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
      rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1
      (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
      hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
      (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
    exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
  · by_cases hm1 : T.m = 1
    · have hbr := hchk.2; rw [hm1] at hbr
      simp only [show ((1 : ℕ) == 0) = false by decide, show ((1 : ℕ) == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
      obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
      obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
        (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
        rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1
        (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
        hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
        (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
      exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
    · by_cases hm2 : T.m = 2
      · have hbr := hchk.2; rw [hm2] at hbr
        simp only [show ((2 : ℕ) == 0) = false by decide, show ((2 : ℕ) == 1) = false by decide,
          show ((2 : ℕ) == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcutPR (Or.inr hbr.1.2)
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hchk.1.1 hchk.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩
      · have hbr := hchk.2
        simp only [show (T.m == 0) = false from beq_false_of_ne hm0,
          show (T.m == 1) = false from beq_false_of_ne hm1,
          show (T.m == 2) = false from beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbr
        obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := hcut8K hbr.1
        obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_enx_sound_factor_bound_76 hm hsub B_24K22
          (c1 := (10667, 4667, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23) true
          rfl (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) hchk.1.1 hchk.1.2
          (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩
          (by decide) (by decide) (by rw [h22_sh]) (by decide) BadPairs hBad hnot_g2
          hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
          hQPR_pair hQPR_box hQPR_ord (fun h => absurd h (by decide))
          (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
        exact ⟨Γ_keep, S_keep, hks, hcard.trans (hbr.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

theorem g230_dispatch_p60_R2_ng {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K60 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sym : B_8K60.symCount = symCount8000)
    (h60_need : B_8K60.layerNeed = layerNeed8000) (h60_sh : B_8K60.shift = 60)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept60 : IsKeptFactor B_8K60 (toGen F))
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh60 := (kept_p8k60_factor_shape B_8K60 h60_box h60_sym h60_need h60_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept60).2 (by rwa [hsh])
  rw [hsh] at hsh60
  have hcov_t := List.all_eq_true.mp p60R2NgTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 23 (32160, 13920, 0) 23 ≤
      219000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp p60R2NgTiles_all_ok T hTm
    unfold checkP60R2NgTile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 67 ∧ T.j1 ≤ 20 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p60R2NgTiles.all (fun t => decide (t.b1 ≤ 67 ∧ t.j1 ≤ 20 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_230 hF_gen hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_24K22
    (c1 := (308, 129, 0)) (c_out := (32160, 13920, 0)) (l1 := 1) (lZ := 23)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) le_rfl
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Γ_keep, S_keep, hks, hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

/-! ### Section 3: `Anchor66` `Row 4` Factor Handlers (`≤ 32` / `≤ 56` / `≤ 155 B/W17`) -/

theorem anchor66_row4_ng_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K60 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb88 : (shape F).b ≤ 88) (hj41 : (shape F).j ≤ 41)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot60 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K60 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 32000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hcov_t := List.all_eq_true.mp ancNgTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk : g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (10667, 4667, 0) 61 (10667, 4667, 0) 61 ≤
      32000000000 * (T.b0 + 7 * T.j0) := by
    have h := List.all_eq_true.mp ancNgTiles_all_ok T hTm
    unfold checkAncNgTile at h; simpa only [decide_eq_true_eq] using h
  have hTspec : T.b1 ≤ 88 ∧ T.j1 ≤ 41 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : ancNgTiles.all (fun t => decide (t.b1 ≤ 88 ∧ t.j1 ≤ 41 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ := exists_cut_of_not_kept_bank B_230 hF_gen hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K60
    (c1 := (308, 129, 0)) (c_out := (10667, 4667, 0)) (l1 := 1) (lZ := 61)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) le_rfl
    (by rw [h60_box]) (by rw [h60_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h60_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot60 γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega)))

theorem anchor66_row4_g230_pers_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_PR0 B_8K60 : Bank4Data Γ s)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hpers : isPers24BShape2b (shape F).b (shape F).j (shape F).t = true)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot60 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K60 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 56000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  unfold isPers24BShape2b at hpers; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
  have hcov_t := List.all_eq_true.mp ancGPersTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp ancGPersTiles_all_ok T hTm
  unfold checkAncGPersTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 38 ∧ T.j1 ≤ 10 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : ancGPersTiles.all (fun t => decide (t.b1 ≤ 38 ∧ t.j1 ≤ 10 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K60
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.l1) (lZ := 61)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h60_box]) (by rw [h60_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h60_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot60 γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega)))

theorem anchor66_row4_g230_np_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_PR0 B_8K60 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sym : B_230.symCount = 16136054)
    (h230_need : B_230.layerNeed = 10544360) (h230_sh : B_230.shift = 0)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (h60_box : B_8K60.box = ⟨10667, 4667, 1390⟩) (h60_sh : B_8K60.shift = 60)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb88 : (shape F).b ≤ 88)
    (hkept230 : IsKeptFactor B_230 (toGen F))
    (hnp : isPers24BShape2b (shape F).b (shape F).j (shape F).t = false)
    (hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot60 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K60 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 155000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hsh230 := kept_g230_factor_shape B_230 h230_box h230_sym h230_need h230_sh hF_gen.ne_zero (by rwa [hsh]) hkept230
  rw [hsh] at hsh230
  have hcov_t := List.all_eq_true.mp ancGNpTiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega,
    hnp, Bool.false_eq_true, ↓reduceIte] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp ancGNpTiles_all_ok T hTm
  unfold checkAncGNpTile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 88 ∧ T.j1 ≤ 31 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : ancGNpTiles.all (fun t => decide (t.b1 ≤ 88 ∧ t.j1 ≤ 31 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_not_kept_bank B_PR0 hF_gen hnotPR
      rw [hPR_box] at hb hj; dsimp only at hb hj; rw [hPR_sh] at ho; exact ⟨Q₁, hp, hb, hj, hl1_eq ▸ ho⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, ho⟩ := exists_cut_of_bank_weff1 B_PR0 hPR_sh hF_gen hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1
        (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_8K60
    (c1 := (4024, 1679, 0)) (c_out := (10667, 4667, 0)) (l1 := T.l1) (lZ := 61)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h60_box]) (by rw [h60_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h60_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot60 γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega)))

/-! ### Section 4: `P8k30 → T_24K22` with `BadPairs`-Ready `Q_PR` & Shrunk Mode-0 Handlers -/

theorem g230_dispatch_p30_to22_badpair {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_8K30 B_PR0 B_24K22 : Bank4Data Γ s)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sym : B_8K30.symCount = symCount8000)
    (h30_need : B_8K30.layerNeed = layerNeed8000) (h30_sh : B_8K30.shift = 30)
    (hPR_box : B_PR0.box = ⟨4024, 1679, 500⟩) (hPR_sym : B_PR0.symCount = 427286700047)
    (hPR_need : B_PR0.layerNeed = pr714LayerNeed77) (hPR_sh : B_PR0.shift = 0)
    (rgPR : ∀ r ∈ Finset.Icc 1 B_PR0.maxOrder, Fin (B_PR0.d r) → Row 4)
    (hspanPR : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder),
      Submodule.span GenericField (Set.range (fun i => toGen (rgPR r hr i))) = B_PR0.U r)
    (hrgPR_props : ∀ r (hr : r ∈ Finset.Icc 1 B_PR0.maxOrder) (i : Fin (B_PR0.d r)),
      rgPR r hr i ≠ 0 ∧ InBox (shape (rgPR r hr i)) B_PR0.box ∧ K1_13.TrueWeightLE (rgPR r hr i) 2000000000 ∧
      ∀ γ ∈ Γ, OrderAt (rgPR r hr i) (extend (s γ)) r)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hkept30 : IsKeptFactor B_8K30 (toGen F))
    (_hnotPR : ¬ IsKeptFactor B_PR0 (toGen F))
    (Q_PR0_def : Row 4) (hQ0_ndvd : ¬ F ∣ Q_PR0_def) (hQ0_box : InBox (shape Q_PR0_def) B_PR0.box)
    (hQ0_tw : K1_13.TrueWeightLE Q_PR0_def 2000000000)
    (hQ0_ord : ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q_PR0_def (extend (s γ)) 1)
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0) :
    ∃ (Q_PR : Row 4) (Γ_keep : Finset K) (S_keep : Finset (Ideal GeoJets)),
      ¬ F ∣ Q_PR ∧ (shape Q_PR).b ≤ 4024 ∧ K1_13.TrueWeightLE Q_PR 2000000000 ∧
      Γ_keep ⊆ Γ_F ∧
      (Γ_F \ Γ_keep).card ≤ 459000000000 * ((shape F).b + 7 * (shape F).j) ∧
      (∀ W ∈ S_keep, W.IsPrime ∧ W.height = 2 ∧ IsGeoKeptSurface B_24K22 W ∧
        (K1_13_6.intersectionIdeal F (separant F) ≤ W ∨ K1_13_6.intersectionIdeal F Q_PR ≤ W)) ∧
      ∀ γ ∈ Γ_keep, ∃ W ∈ S_keep, W ≤ markIdeal (extend (s γ)) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  have hb1 : 1 ≤ (shape F).b := by omega
  have hsh30 := (kept_p8k30_factor_shape B_8K30 h30_box h30_sym h30_need h30_sh hF_gen.ne_zero
    (by rwa [hsh]) hkept30).2 (by rwa [hsh])
  rw [hsh] at hsh30
  have hcov_t := List.all_eq_true.mp p30To22Tiles_cover ((shape F).j - 3) (List.mem_range.mpr (by omega))
  simp only [show (shape F).j - 3 + 3 = (shape F).j by omega] at hcov_t
  have hcov_t2 := List.all_eq_true.mp hcov_t ((shape F).t - 1) (List.mem_range.mpr (by omega))
  simp only [show (shape F).t - 1 + 1 = (shape F).t by omega] at hcov_t2
  have hcov_t3 := List.all_eq_true.mp hcov_t2 ((shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2)) (List.mem_range.mpr (by omega))
  simp only [show (shape F).b - max 1 (((shape F).j - (shape F).t + 1) / 2) + max 1 (((shape F).j - (shape F).t + 1) / 2) = (shape F).b by omega] at hcov_t3
  obtain ⟨T, hTm, hTb⟩ := List.any_eq_true.mp hcov_t3
  simp only [decide_eq_true_eq] at hTb
  have hchk := List.all_eq_true.mp p30To22Tiles_all_ok T hTm
  unfold checkP30To22Tile at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hTspec : T.b1 ≤ 43 ∧ T.j1 ≤ 13 ∧ 1 ≤ T.t1 ∧ 3 * T.t1 ≤ T.j1 := by
    have h1 : p30To22Tiles.all (fun t => decide (t.b1 ≤ 43 ∧ t.j1 ≤ 13 ∧ 1 ≤ t.t1 ∧ 3 * t.t1 ≤ t.j1)) = true := by decide +kernel
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h1 T hTm
  obtain ⟨Q₁, hprop₁, hQb, hQj, hQtw, hQord⟩ : ∃ Q₁ : Row 4, ¬ F ∣ Q₁ ∧ (shape Q₁).b ≤ 4024 ∧ (shape Q₁).j ≤ 1679 ∧
      K1_13.TrueWeightLE Q₁ 2000000000 ∧
      ∀ γ ∈ Γ, atJet (separant F) (extend (s γ)) ≠ 0 → OrderAt Q₁ (extend (s γ)) T.l1 := by
    by_cases hm0 : T.m = 0
    · have hl1_eq : T.l1 = 1 := by have := hchk.1.2; simp [hm0] at this; exact this
      rw [hPR_box] at hQ0_box
      exact ⟨Q_PR0_def, hQ0_ndvd, hQ0_box.1, hQ0_box.2.1, hQ0_tw, hl1_eq ▸ hQ0_ord⟩
    · have hweff : checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1 = true := by
        have := hchk.1.2; simp [show (T.m == 0) = false from beq_false_of_ne hm0] at this; exact this
      obtain ⟨Q₁, hp, hb, hj, htw, ho⟩ := exists_cut_of_rg_weff1_tw B_PR0 hPR_sh rgPR hspanPR hrgPR_props
        hF hF_gen ht1 hchk.1.1.1 hTb.1 hTb.2.2.1 hTb.2.2.2.2.1 (by simp only [hPR_box, hPR_sym, hPR_need]; exact hweff)
      rw [hPR_box] at hb hj; exact ⟨Q₁, hp, hb, hj, htw, ho⟩
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76_pair hm hsub B_24K22
    (c1 := (4024, 1679, 0)) (c_out := (32160, 13920, 0)) (l1 := T.l1) (lZ := 23)
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) hchk.1.1.1
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    hF hprop₁ hQb hQj (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := T.b1) (j1 := T.j1) (t1 := T.t1) ⟨hTb.2.1, hTb.2.2.2.1, hTb.2.2.2.2.2⟩ ht1 (by omega) (by omega) hTspec.2.2.1 hTspec.2.2.2 hon
  exact ⟨Q₁, Γ_keep, S_keep, hprop₁, hQb, hQtw, hks, hcard.trans (hchk.2.trans (Nat.mul_le_mul_left _ (by omega))), hS, hcov⟩

private theorem shrunk_m0_generic_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_out : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    {c_out : Koala6978.Jet4.Case2C.BJHCap} {lZ rate bmax jmax tmax : ℕ}
    (hBout_b : B_out.box.b = c_out.1) (hBout_j : B_out.box.j = c_out.2.1)
    (hch_out : Koala6978.Jet4.Case2C.Chamber3 c_out) (hc_out_t0 : c_out.2.2 = 0)
    (hc_out_pos : (c_out.1 = 10667 ∨ c_out.1 = 32160) ∧ (c_out.2.1 = 4667 ∨ c_out.2.1 = 13920))
    (hBout_sh : B_out.shift + 1 = lZ)
    (hbmax : bmax ≤ 308) (hjmax : jmax ≤ 129) (htmax : jmax / 3 ≤ tmax)
    (tr : ShrunkM0Tree)
    (htr_ok : checkShrunkM0Tree c_out lZ rate 1 bmax 3 jmax 1 tmax tr = true)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ bmax) (hj_le : (shape F).j ≤ jmax)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot_out : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_out W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ rate * 1000000000 * ((shape F).b + 7 * (shape F).j) := by
  have hsh := shape4_toGen F
  have h3t : 3 * (shape F).t ≤ (shape F).j := by have := shape4_three_t_le_j (toGen F); rwa [hsh] at this
  have hjt : (shape F).j - (shape F).t ≤ 2 * (shape F).b := by
    have := shape4_j_le_two_b_add_t (toGen F); rw [hsh] at this; omega
  obtain ⟨tb0, tb1, tj0, tj1, tt1, htb0, htb1, htj0, htj1, htt1, htb1_le, htj1_le, htt1_1, h3tt1, hchk⟩ :=
    checkShrunkM0Tree_sound tr 1 bmax 3 jmax 1 tmax htr_ok
      (shape F).b (shape F).j (shape F).t ht1 h3t hjt (by omega) hb_le (by omega) hj_le ht1 (by omega)
  obtain ⟨Q₁, hprop₁, hQb, hQj, _, hQord⟩ := exists_cut_of_not_kept_bank_shrunk B_230 hF_gen (by rw [h230_sh]; exact hall230) hnot230
  rw [h230_box] at hQb hQj; dsimp only at hQb hQj; rw [h230_sh] at hQord
  let c1b := max (max 1 (308 - tb0)) (max 1 (129 - tj0))
  let c1j := max 1 (129 - tj0)
  obtain ⟨Γ_keep, S_keep, hks, _, hcard, hS, hcov⟩ := g230_bvp_out_factor_bound_76 hm hsub B_out
    (c1 := (c1b, c1j, 0)) (c_out := c_out) (l1 := 1) (lZ := lZ)
    rfl (le_max_right _ _) ⟨by dsimp only [c1b]; omega, by dsimp only [c1j]; omega⟩ (by dsimp only [c1b]; omega) le_rfl
    hBout_b hBout_j hch_out hc_out_t0 hc_out_pos hBout_sh
    hF hprop₁ (by dsimp only [c1b]; omega) (by dsimp only [c1j]; omega) (fun γ hγ hs => hQord γ (hsub hγ) hs)
    (b1 := tb1) (j1 := tj1) (t1 := tt1) ⟨htb1, htj1, htt1⟩ ht1 (by omega) (by omega) htt1_1 h3tt1 hon
  have hemp : Γ_keep = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
    obtain ⟨W, hWS, hWle⟩ := hcov γ hγ
    have hW := hS W hWS
    exact hnot_out γ (hks hγ) W hW.1 hW.2.1 hW.2.2 hWle
  rw [hemp, Finset.sdiff_empty] at hcard
  exact hcard.trans (hchk.trans (Nat.mul_le_mul_left _ (by omega)))

theorem shrunk_m0_R1_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_8K30 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h30_box : B_8K30.box = ⟨10667, 4667, 1390⟩) (h30_sh : B_8K30.shift = 30)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ 281) (hj_le : (shape F).j ≤ 83)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot30 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_8K30 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 124000000000 * ((shape F).b + 7 * (shape F).j) :=
  shrunk_m0_generic_76 hm hsub B_230 B_8K30 h230_box h230_sh (c_out := (10667, 4667, 0)) (lZ := 31) (rate := 124) (bmax := 281) (jmax := 83) (tmax := 27)
    (by rw [h30_box]) (by rw [h30_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h30_sh])
    (by decide) (by decide) (by decide) r1m0Tree r1m0Tree_ok
    hF hF_gen ht1 hb_le hj_le hall230 hnot230 hon hnot30

theorem shrunk_m0_R2_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_24K22 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h22_box : B_24K22.box = ⟨32160, 13920, 4320⟩) (h22_sh : B_24K22.shift = 22)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ 141) (hj_le : (shape F).j ≤ 36)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot22 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_24K22 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 219000000000 * ((shape F).b + 7 * (shape F).j) :=
  shrunk_m0_generic_76 hm hsub B_230 B_24K22 h230_box h230_sh (c_out := (32160, 13920, 0)) (lZ := 23) (rate := 219) (bmax := 141) (jmax := 36) (tmax := 12)
    (by rw [h22_box]) (by rw [h22_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h22_sh])
    (by decide) (by decide) (by decide) r2m0Tree r2m0Tree_ok
    hF hF_gen ht1 hb_le hj_le hall230 hnot230 hon hnot22

theorem shrunk_m0_R3_bound_76 {w_msg : I → K} {Γ Γ_F : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w_msg Γ s) (hsub : Γ_F ⊆ Γ)
    (B_230 B_24K1 : Bank4Data Γ s)
    (h230_box : B_230.box = ⟨308, 129, 43⟩) (h230_sh : B_230.shift = 0)
    (h1_box : B_24K1.box = ⟨32160, 13920, 4320⟩) (h1_sh : B_24K1.shift = 1)
    {F : Row 4} (hF : Irreducible F) (hF_gen : Irreducible (toGen F))
    (ht1 : 1 ≤ (shape F).t) (hb_le : (shape F).b ≤ 73) (hj_le : (shape F).j ≤ 13)
    (hall230 : ∀ r ∈ Finset.Icc 1 B_230.maxOrder, ∀ P ∈ B_230.U r, toGen F ∣ P)
    (hnot230 : ¬ IsKeptFactor B_230 (toGen F))
    (hon : ∀ γ ∈ Γ_F, atJet F (extend (s γ)) = 0)
    (hnot1 : ∀ γ ∈ Γ_F, ∀ W : Ideal GeoJets, W.IsPrime → W.height = 2 → IsGeoKeptSurface B_24K1 W → ¬ W ≤ markIdeal (extend (s γ))) :
    Γ_F.card ≤ 1273000000000 * ((shape F).b + 7 * (shape F).j) :=
  shrunk_m0_generic_76 hm hsub B_230 B_24K1 h230_box h230_sh (c_out := (32160, 13920, 0)) (lZ := 2) (rate := 1273) (bmax := 73) (jmax := 13) (tmax := 4)
    (by rw [h1_box]) (by rw [h1_box]) ⟨by decide, by decide⟩ rfl ⟨by decide, by decide⟩ (by rw [h1_sh])
    (by decide) (by decide) (by decide) r3m0Tree r3m0Tree_ok
    hF hF_gen ht1 hb_le hj_le hall230 hnot230 hon hnot1

end
end Koala6978.Jet4.Subcase2bAncillaryCore2
