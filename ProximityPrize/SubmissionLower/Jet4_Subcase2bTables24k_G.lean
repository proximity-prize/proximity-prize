import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_GBase
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_G0
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_G1
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_G2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_G3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bTables24k_G

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Subcase2bTables24k_GBase
open Koala6978.Jet4.Subcase2bTables24k_G0 Koala6978.Jet4.Subcase2bTables24k_G1
open Koala6978.Jet4.Subcase2bTables24k_G2 Koala6978.Jet4.Subcase2bTables24k_G3
open K1_13 (Shape InBox)

export Koala6978.Jet4.Subcase2bTables24k_GBase (globalOwnW24k)

private def gownBoxesForT : ℕ → List ℕ
  | 1 => gbT_1
  | 2 => gbT_2
  | 3 => gbT_3
  | 4 => gbT_4
  | 5 => gbT_5
  | 6 => gbT_6
  | 7 => gbT_7
  | 8 => gbT_8
  | 9 => gbT_9
  | 10 => gbT_10
  | 11 => gbT_11
  | 12 => gbT_12
  | 13 => gbT_13
  | 14 => gbT_14
  | 15 => gbT_15
  | 16 => gbT_16
  | 17 => gbT_17
  | 18 => gbT_18
  | 19 => gbT_19
  | 20 => gbT_20
  | 21 => gbT_21
  | 22 => gbT_22
  | _ => []

private theorem gown_boxes_forT_ok {t : ℕ} (ht1 : 1 ≤ t) (ht22 : t ≤ 22) :
    ((gownBoxesForT t).all (checkPacked16 t 16)) = true := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · omega
  · exact gown_boxes_t1
  · exact gown_boxes_t2
  · exact gown_boxes_t3
  · exact gown_boxes_t4
  · exact gown_boxes_t5
  · exact gown_boxes_t6
  · exact gown_boxes_t7
  · exact gown_boxes_t8
  · exact gown_boxes_t9
  · exact gown_boxes_t10
  · exact gown_boxes_t11
  · exact gown_boxes_t12
  · exact gown_boxes_t13
  · exact gown_boxes_t14
  · exact gown_boxes_t15
  · exact gown_boxes_t16
  · exact gown_boxes_t17
  · exact gown_boxes_t18
  · exact gown_boxes_t19
  · exact gown_boxes_t20
  · exact gown_boxes_t21
  · exact gown_boxes_t22
  · omega

private theorem gown_cov_forT_ok {t : ℕ} (ht1 : 1 ≤ t) (ht22 : t ≤ 22) :
    checkGOwnCoverT t (gownBoxesForT t) = true := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · omega
  · exact gown_cov_1
  · exact gown_cov_2
  · exact gown_cov_3
  · exact gown_cov_4
  · exact gown_cov_5
  · exact gown_cov_6
  · exact gown_cov_7
  · exact gown_cov_8
  · exact gown_cov_9
  · exact gown_cov_10
  · exact gown_cov_11
  · exact gown_cov_12
  · exact gown_cov_13
  · exact gown_cov_14
  · exact gown_cov_15
  · exact gown_cov_16
  · exact gown_cov_17
  · exact gown_cov_18
  · exact gown_cov_19
  · exact gown_cov_20
  · exact gown_cov_21
  · exact gown_cov_22
  · omega

private theorem slopeVal_t0_ge_endpoints (k b j u : ℕ) (hu : b + 5 * j = u)
    (hj1 : 1 ≤ j) (hjb : j ≤ 2 * b) :
    min (slopeVal k (u - 5) 1 0) (slopeVal k (u - 5 * min ((u - 1) / 5) ((2 * u) / 11)) (min ((u - 1) / 5) ((2 * u) / 11)) 0)
      ≤ slopeVal k b j 0 := by
  have hj_le : j ≤ min ((u - 1) / 5) ((2 * u) / 11) := by omega
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [slopeVal] <;> omega

theorem globalOwnW24k_valid {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    (hbent_sub : ∀ (T' : Finset ι), T' ⊆ ctx.T → ∀ (g0_box : Shape) (g0 : MvPolynomial (Fin 4) k),
      Irreducible g0 → 1 ≤ (shape4 g0).t → (shape4 g0).t < K1.p →
      (∀ i ∈ T', g0 ∈ ctx.P i) → InBox (shape4 g0) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', ctx.vP i f₁ * ctx.vP i f₂ * ctx.w i) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)))
    {W_lo : ℕ} (hW1 : 1 ≤ W_lo) (hWle : W_lo ≤ ctx.CW) (hWmax : W_lo ≤ 554) :
    GOwnRowValid24k ctx.T ctx.w ctx.vP W_lo globalOwnW24k[W_lo - 1]! := by
  classical
  refine ⟨globalOwnW24k_row_size (by omega), ?_⟩
  intro q hq_irred hqW _hqt kIdx hkIdx
  set b := (shape4 q).b
  set j := (shape4 q).j
  set t := (shape4 q).t
  set u := linWeight 1 5 9 (shape4 q)
  have hCW_def : ctx.CW = linWeight 1 5 9 (shape4 ctx.g0) := rfl
  have hu_eq : u = b + 5 * j + 9 * t := by simp [u, b, j, t, linWeight]
  have hu_le : u ≤ W_lo - 1 := by omega
  have hu_max : u ≤ 554 := by omega
  have hg_mono : (globalOwnW24k[u]!)[kIdx]! ≤ (globalOwnW24k[W_lo - 1]!)[kIdx]! :=
    globalOwnW24k_mono hu_le (by omega) hkIdx
  by_cases hj0 : j = 0
  · have hz : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [ctx.vP_eq_zero_of_j_eq_zero hi hq_irred.ne_zero hj0, zero_mul]
    rw [hz, mul_zero]; exact Nat.zero_le _
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have h3tj : 3 * t ≤ j := shape4_three_t_le_j q
  have hj2bt : j ≤ 2 * b + t := shape4_j_le_two_b_add_t q
  set Tq := ctx.T.filter fun i => q ∈ ctx.P i
  have hsum_Tq : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i = ∑ i ∈ Tq, ctx.vP i q * ctx.w i := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
    have hnm : q ∉ ctx.P i := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [ctx.vP_zero_of_not_mem i hi q hnm, zero_mul]
  have hTq_mass : ctx.mass Tq ≤ capW8000 u * CAP_UNIT :=
    ctx.ih_cap Tq (Finset.filter_subset _ _) u (by omega) ⟨q, hq_irred.ne_zero,
      fun i hi => (Finset.mem_filter.mp hi).2, le_rfl⟩
  by_cases ht0 : t = 0
  · have hsum_le : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i ≤ ctx.mass Tq := by
      rw [hsum_Tq]; refine Finset.sum_le_sum fun i hi => ?_
      have h1 := ctx.vP_row3_le_one i (Finset.filter_subset _ _ hi) q hq_irred ht0
      calc ctx.vP i q * ctx.w i ≤ 1 * ctx.w i := Nat.mul_le_mul_right _ h1
        _ = ctx.w i := one_mul _
    have hu_b5j : b + 5 * j = u := by omega
    have h1 := globalOwnW24k_t0_bound (u := u) (k := kIdx) (by omega) (by omega) hkIdx
    dsimp only at h1
    have h2 := slopeVal_t0_ge_endpoints kIdx b j u hu_b5j hj1 (by omega)
    have h3 : 1000000 * capW8000 u ≤ (globalOwnW24k[W_lo - 1]!)[kIdx]! * slopeVal kIdx b j t := by
      rw [ht0]; exact h1.trans (Nat.mul_le_mul hg_mono h2)
    calc 1000000 * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i)
        ≤ 1000000 * (capW8000 u * CAP_UNIT) := Nat.mul_le_mul_left _ (hsum_le.trans hTq_mass)
      _ = (1000000 * capW8000 u) * CAP_UNIT := by ring
      _ ≤ ((globalOwnW24k[W_lo - 1]!)[kIdx]! * slopeVal kIdx b j t) * CAP_UNIT := Nat.mul_le_mul_right _ h3
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have ht22 : t ≤ 22 := by omega
    have hcov := gown_cov_forT_ok ht1 ht22
    unfold checkGOwnCoverT at hcov
    have hcovJ := List.all_eq_true.mp hcov j (List.mem_range.mpr (by omega))
    rw [ite_eq_right (by omega : ¬ j < 3 * t)] at hcovJ
    rw [ite_eq_right (by omega : ¬ (554 - 5 * j - 9 * t < (j - t + 1) / 2))] at hcovJ
    obtain ⟨p, hbox_ok, hblo, hbhi, hjlo, hjhi⟩ :=
      sweepBPacked_sound t j _ (gownBoxesForT t) _ b (gown_boxes_forT_ok ht1 ht22) hcovJ (by omega) (by omega)
    set blo := p &&& 1023
    set bhi := (p >>> 10) &&& 1023
    set jlo := (p >>> 20) &&& 127
    set jhi := (p >>> 20) >>> 7
    set tlo := t; set thi := t
    have htlo : tlo ≤ t := le_rfl
    have hthi : t ≤ thi := le_rfl
    unfold checkGOwnBoxT at hbox_ok; dsimp only at hbox_ok
    set u_lo := blo + 5 * jlo + 9 * t
    set u_hi := min 554 (bhi + 5 * jhi + 9 * t)
    have hulo_le_u : u_lo ≤ u := by omega
    have hu_le_uhi : u ≤ u_hi := by omega
    have hulo_max : ¬ (u_lo > 554) := by omega
    rw [ite_eq_right hulo_max] at hbox_ok
    rw [uHiTree_eq (by omega)] at hbox_ok; dsimp only at hbox_ok
    have hlen_u : kIdx < (goTree u_lo).length := by
      rw [goTree_eq (by omega), Array.length_toList, globalOwnW24k_row_size (by omega)]; exact hkIdx
    have hk_disj := checkSlopes14_sound blo jlo t (r7OwnSum u_hi) (capW8000 u_hi)
      (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0) (baSelfNat (g0Box bhi jhi t))
      (goTree u_lo) 0 kIdx hbox_ok hlen_u
    dsimp only at hk_disj; rw [Nat.zero_add] at hk_disj
    have hget_ulo : (goTree u_lo)[kIdx] = (globalOwnW24k[u_lo]!)[kIdx]! := by
      rw [getElem!_pos (globalOwnW24k[u_lo]!) kIdx (by rw [globalOwnW24k_row_size (by omega)]; exact hkIdx)]
      simp only [goTree_eq (by omega : u_lo < 555)]; rfl
    rw [hget_ulo] at hk_disj
    set E := ∑ i ∈ Tq, (ctx.vP i q - 1) * ctx.w i
    have hsum_split : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i = ctx.mass Tq + E := by
      rw [hsum_Tq]; dsimp only [Subcase2bCtx.mass, E]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos := ctx.vP_pos_of_mem i (Finset.filter_subset _ _ hi) q (Finset.mem_filter.mp hi).2 hq_irred.ne_zero
      have : ctx.vP i q = 1 + (ctx.vP i q - 1) := by omega
      conv_lhs => rw [this]; rw [add_mul, one_mul]
    set T2 := Tq.filter fun i => 2 ≤ ctx.vP i q
    have htp : t < K1.p := by
      have hkp : 15000 < K1.p := by decide
      omega
    have hp3_ne : MvPolynomial.pderiv 3 q ≠ 0 := (pderiv3_ne_zero_and_t ht1 htp).1
    have hp3_W : linWeight 1 5 9 (shape4 (MvPolynomial.pderiv 3 q)) ≤ u - 25 := by
      have hle := shape4_pderiv3_le q; simp only [linWeight]; omega
    have hT2_mass : ctx.mass T2 ≤ (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0) * CAP_UNIT := by
      have hu25 : 25 ≤ u := by omega
      have huhi25 : 25 ≤ u_hi := by omega
      rw [ite_eq_left huhi25]
      have h1 := ctx.ih_cap T2 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (u - 25) (by omega)
        ⟨MvPolynomial.pderiv 3 q, hp3_ne, fun i hi => by
          have hiT := (Finset.filter_subset _ _) ((Finset.filter_subset _ _) hi)
          have hv2 := (Finset.mem_filter.mp hi).2
          have hdv := ctx.vP_deriv3 i hiT q hq_irred.ne_zero hp3_ne
          by_contra hnot; have hz := ctx.vP_zero_of_not_mem i hiT _ hnot; omega, hp3_W⟩
      exact h1.trans (Nat.mul_le_mul_right _ (capW8000_mono (by omega)))
    have hslope_le : slopeVal kIdx blo jlo tlo ≤ slopeVal kIdx b j t := slopeVal_mono kIdx hblo hjlo htlo
    have hg_le : (globalOwnW24k[u_lo]!)[kIdx]! ≤ (globalOwnW24k[W_lo - 1]!)[kIdx]! :=
      globalOwnW24k_mono (hulo_le_u.trans hu_le) (by omega) hkIdx
    rcases hk_disj with hr7_ok | ⟨hc1_ok, hq_or⟩
    · have hE_le : E ≤ (r7OwnSum u_hi - capW8000 u_hi) * CAP_UNIT := by
        have hE_tail : E = ∑ m ∈ Finset.Icc 2 ((2 * u) / 11), ctx.mass (Tq.filter fun i => m ≤ ctx.vP i q) := by
          dsimp only [E, Subcase2bCtx.mass]
          have h1 : ∀ i ∈ Tq, (ctx.vP i q - 1) * ctx.w i =
              ∑ m ∈ Finset.Icc 2 ((2 * u) / 11), if m ≤ ctx.vP i q then ctx.w i else 0 := by
            intro i hi
            have hiT := Finset.filter_subset _ _ hi
            have hvp_le : ctx.vP i q ≤ (2 * u) / 11 := by
              by_contra hgt; push Not at hgt
              have hemp := ctx.tail_empty_of_high_order (T' := {i}) (Finset.singleton_subset_iff.mpr hiT) hq_irred.ne_zero
                (j := ctx.vP i q) (by simp) (by
                  have hdiv : 2 * u < 11 * ((2 * u) / 11 + 1) := Nat.lt_mul_div_succ (2 * u) (by decide)
                  omega)
              exact Finset.singleton_ne_empty i hemp
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            congr 1
            have hfc : (Finset.Icc 2 ((2 * u) / 11)).filter (fun m => m ≤ ctx.vP i q) = Finset.Icc 2 (ctx.vP i q) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [hfc, Nat.card_Icc]; omega
          calc ∑ i ∈ Tq, (ctx.vP i q - 1) * ctx.w i
              = ∑ i ∈ Tq, ∑ m ∈ Finset.Icc 2 ((2 * u) / 11), if m ≤ ctx.vP i q then ctx.w i else 0 := Finset.sum_congr rfl h1
            _ = ∑ m ∈ Finset.Icc 2 ((2 * u) / 11), ∑ i ∈ Tq, if m ≤ ctx.vP i q then ctx.w i else 0 := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun m _ => (Finset.sum_filter _ _).symm
        rw [hE_tail]
        have h2u : 2 ≤ (2 * u) / 11 := by omega
        have hsp2 : Finset.Icc 2 ((2 * u) / 11) = insert 2 (Finset.Icc 3 ((2 * u) / 11)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp2, Finset.sum_insert (by simp)]
        have htail3 : ∑ m ∈ Finset.Icc 3 ((2 * u) / 11), ctx.mass (Tq.filter fun i => m ≤ ctx.vP i q) ≤
            (∑ m ∈ Finset.Icc 3 ((2 * u_hi) / 11), capW8000 ((2 * u_hi) / m)) * CAP_UNIT := by
          rw [Finset.sum_mul]
          have hsubI : Finset.Icc 3 ((2 * u) / 11) ⊆ Finset.Icc 3 ((2 * u_hi) / 11) :=
            Finset.Icc_subset_Icc_right (Nat.div_le_div_right (by omega))
          refine (Finset.sum_le_sum fun m hm => ?_).trans (Finset.sum_le_sum_of_subset hsubI)
          have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
          set Tm := Tq.filter fun i => m ≤ ctx.vP i q
          by_cases hemp : Tm = ∅
          · rw [hemp]; simp [Subcase2bCtx.mass]
          · have hex_g : ∃ g : MvPolynomial (Fin 4) k, g ≠ 0 ∧ (∀ i ∈ Tm, g ∈ ctx.P i) ∧
                linWeight 1 5 9 (shape4 g) ≤ (2 * u) / m := by
              by_contra hno; push Not at hno
              have hr7 := ctx.vP_r7_W_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                hq_irred.ne_zero (j := m) (C_W' := (2 * u) / m + 1)
                (fun i hi => (Finset.mem_filter.mp hi).2)
                (fun g hg0 hall => Nat.succ_le_of_lt (hno g hg0 hall))
              have hdiv : 2 * u < m * ((2 * u) / m + 1) := Nat.lt_mul_div_succ (2 * u) (by omega)
              omega
            have hltW : (2 * u) / m < ctx.CW := by
              have : (2 * u) / m < u := Nat.div_lt_of_lt_mul (by nlinarith)
              omega
            have hcap := ctx.ih_cap Tm ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ((2 * u) / m) (by omega) hex_g
            exact hcap.trans (Nat.mul_le_mul_right _ (capW8000_mono (Nat.div_le_div_right (by omega))))
        have hr7_eq : r7OwnSum u_hi = capW8000 u_hi + (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0) +
            ∑ m ∈ Finset.Icc 3 ((2 * u_hi) / 11), capW8000 ((2 * u_hi) / m) := by
          unfold r7OwnSum; dsimp only
          rw [capTree_eq (by omega)]
          have hcap25 : (if 25 ≤ u_hi then capTree (u_hi - 25) else 0) = (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0) := by
            split_ifs with h25
            · exact capTree_eq (by omega)
            · rfl
          rw [hcap25]
          by_cases hlt3 : (2 * u_hi) / 11 < 3
          · rw [ite_eq_left hlt3]
            have : Finset.Icc 3 ((2 * u_hi) / 11) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [this, Finset.sum_empty, add_zero]
          · rw [ite_eq_right hlt3]
            rw [r7OwnLoop_eq u_hi (by omega) ((2 * u_hi) / 11 - 2) 3 _ (by omega)]
            congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hr7_eq, add_assoc, Nat.add_sub_cancel_left, add_mul]
        exact Nat.add_le_add hT2_mass htail3
      have hM1_le : ctx.mass Tq ≤ capW8000 u_hi * CAP_UNIT :=
        hTq_mass.trans (Nat.mul_le_mul_right _ (capW8000_mono hu_le_uhi))
      have hr7_ge : capW8000 u_hi ≤ r7OwnSum u_hi := by
        unfold r7OwnSum; dsimp only; rw [capTree_eq (by omega)]
        by_cases hlt3 : (2 * u_hi) / 11 < 3
        · rw [ite_eq_left hlt3]; omega
        · rw [ite_eq_right hlt3, r7OwnLoop_eq u_hi (by omega) ((2 * u_hi) / 11 - 2) 3 _ (by omega)]; omega
      have htot : ctx.mass Tq + E ≤ r7OwnSum u_hi * CAP_UNIT := by
        calc ctx.mass Tq + E ≤ capW8000 u_hi * CAP_UNIT + (r7OwnSum u_hi - capW8000 u_hi) * CAP_UNIT := Nat.add_le_add hM1_le hE_le
          _ = (capW8000 u_hi + (r7OwnSum u_hi - capW8000 u_hi)) * CAP_UNIT := (add_mul _ _ _).symm
          _ = r7OwnSum u_hi * CAP_UNIT := by rw [Nat.add_sub_cancel' hr7_ge]
      rw [hsum_split]
      calc 1000000 * (ctx.mass Tq + E) ≤ (1000000 * r7OwnSum u_hi) * CAP_UNIT := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left _ htot
        _ ≤ ((globalOwnW24k[u_lo]!)[kIdx]! * slopeVal kIdx blo jlo tlo) * CAP_UNIT := Nat.mul_le_mul_right _ hr7_ok
        _ ≤ ((globalOwnW24k[W_lo - 1]!)[kIdx]! * slopeVal kIdx b j t) * CAP_UNIT :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hg_le hslope_le)
    · set g0B := g0Box bhi jhi thi
      have hg0B_ch := g0Box_chamber (b_hi := bhi) (j_hi := jhi) (t_hi := thi) (by omega)
      have hba_eq : baSelfNat g0B = B_A g0B g0B g0B := baSelfNat_eq_B_A hg0B_ch.1 hg0B_ch.2.1 hg0B_ch.2.2
      rw [hba_eq] at hq_or
      have hM1_le : ctx.mass Tq ≤ capW8000 u_hi * CAP_UNIT :=
        hTq_mass.trans (Nat.mul_le_mul_right _ (capW8000_mono hu_le_uhi))
      set F := (globalOwnW24k[u_lo]!)[kIdx]! * slopeVal kIdx blo jlo tlo - 1000000 * capW8000 u_hi
      have hE_bound : 1000000 * E ≤ F * CAP_UNIT := by
        by_cases hMs0 : ctx.mass T2 = 0
        · have hE0 : E = 0 := Finset.sum_eq_zero fun i hi => by
            by_cases h2 : 2 ≤ ctx.vP i q
            · have hmem : i ∈ T2 := Finset.mem_filter.mpr ⟨hi, h2⟩
              have hw0 : ctx.w i = 0 := Finset.sum_eq_zero_iff.mp hMs0 i hmem
              rw [hw0, mul_zero]
            · have : ctx.vP i q - 1 = 0 := by omega
              rw [this, zero_mul]
          rw [hE0, mul_zero]; exact Nat.zero_le _
        · have hMs_pos : 0 < ctx.mass T2 := Nat.pos_of_ne_zero hMs0
          have hms_ne : (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0) ≠ 0 := by
            intro hz; rw [hz, zero_mul] at hT2_mass; omega
          have hq_chk : 1000000 * 1000000 * (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0) * B_A g0B g0B g0B ≤
              1920 * CAP_UNIT * F * (F + 1000000 * (if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0)) :=
            hq_or.resolve_left hms_ne
          have hrel := isRelPrime_pderiv3 hq_irred ht1 htp
          have hq_in : InBox (shape4 q) g0B := inBox_g0Box hbhi hjhi hthi
          have hbent := hbent_sub Tq (Finset.filter_subset _ _) g0B q hq_irred ht1 htp
            (fun i hi => (Finset.mem_filter.mp hi).2) hq_in hg0B_ch.1 hg0B_ch.2.1 hg0B_ch.2.2
            q (MvPolynomial.pderiv 3 q) hq_irred.ne_zero hp3_ne hrel
          have hBA_le : B_A g0B (chShape (shape4 q)) (chShape (shape4 (MvPolynomial.pderiv 3 q))) ≤ B_A g0B g0B g0B := by
            have hg0_3t : 3 * g0B.t ≤ g0B.j := by
              have h3 := hg0B_ch.2.2; dsimp only [g0B]; omega
            have hch1 : InBox (chShape (shape4 q)) g0B :=
              ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
                hjhi.trans (le_max_left _ _), hthi⟩
            have hdp := shape4_pderiv3_le q
            have hch2 : InBox (chShape (shape4 (MvPolynomial.pderiv 3 q))) g0B :=
              ⟨max_le ((hdp.1.trans (Nat.sub_le _ _)).trans (hbhi.trans (le_max_left _ _)))
                  ((hdp.2.1.trans (Nat.sub_le _ _)).trans (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _)))),
                (hdp.2.1.trans (Nat.sub_le _ _)).trans (hjhi.trans (le_max_left _ _)),
                (hdp.2.2.trans (Nat.sub_le _ _)).trans hthi⟩
            exact B_A_mono hg0B_ch.1 hg0B_ch.2.1 hg0B_ch.2.2
              (chShape_chamber (shape4_three_t_le_j (MvPolynomial.pderiv 3 q))) ⟨hg0B_ch.1, hg0_3t⟩ hch1 hch2
          have hE_eq : E = ∑ i ∈ T2, (ctx.vP i q - 1) * ctx.w i := by
            dsimp only [E, T2]; rw [Finset.sum_filter (s := Tq)]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs with h2
            · rfl
            · have : ctx.vP i q - 1 = 0 := by omega
              rw [this, zero_mul]
          have hsum_sq : ∑ i ∈ T2, (ctx.vP i q - 1) ^ 2 * ctx.w i + E ≤
              ∑ i ∈ Tq, ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i := by
            rw [hE_eq, ← Finset.sum_add_distrib]
            calc ∑ i ∈ T2, ((ctx.vP i q - 1) ^ 2 * ctx.w i + (ctx.vP i q - 1) * ctx.w i)
                ≤ ∑ i ∈ T2, ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have h2 : 2 ≤ ctx.vP i q := (Finset.mem_filter.mp hi).2
                  have hd := ctx.vP_deriv3 i ((Finset.filter_subset _ _) ((Finset.filter_subset _ _) hi)) q hq_irred.ne_zero hp3_ne
                  have hmul : (ctx.vP i q - 1) ^ 2 + (ctx.vP i q - 1) = ctx.vP i q * (ctx.vP i q - 1) := by
                    zify [show 1 ≤ ctx.vP i q by omega]; ring
                  calc (ctx.vP i q - 1) ^ 2 * ctx.w i + (ctx.vP i q - 1) * ctx.w i
                      = ((ctx.vP i q - 1) ^ 2 + (ctx.vP i q - 1)) * ctx.w i := by ring
                    _ = ctx.vP i q * (ctx.vP i q - 1) * ctx.w i := by rw [hmul]
                    _ ≤ ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
              _ ≤ ∑ i ∈ Tq, ctx.vP i q * ctx.vP i (MvPolynomial.pderiv 3 q) * ctx.w i :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hcs := nat_weighted_cauchy_schwarz T2 (fun i => ctx.vP i q - 1) ctx.w
          rw [← hE_eq] at hcs
          have hE_quad : 1920 * E * (E + ctx.mass T2) ≤ ctx.mass T2 * B_A g0B g0B g0B := by
            have h1 : 1920 * (∑ i ∈ T2, (ctx.vP i q - 1) ^ 2 * ctx.w i + E) ≤ B_A g0B g0B g0B :=
              (Nat.mul_le_mul_left 1920 hsum_sq).trans (hbent.trans hBA_le)
            calc 1920 * E * (E + ctx.mass T2) = 1920 * (E ^ 2 + E * ctx.mass T2) := by ring
              _ ≤ 1920 * (ctx.mass T2 * (∑ i ∈ T2, (ctx.vP i q - 1) ^ 2 * ctx.w i) + E * ctx.mass T2) :=
                  Nat.mul_le_mul_left _ (Nat.add_le_add_right hcs _)
              _ = ctx.mass T2 * (1920 * (∑ i ∈ T2, (ctx.vP i q - 1) ^ 2 * ctx.w i + E)) := by ring
              _ ≤ ctx.mass T2 * B_A g0B g0B g0B := Nat.mul_le_mul_left _ h1
          set ms := if 25 ≤ u_hi then capW8000 (u_hi - 25) else 0
          by_contra hgt; push Not at hgt
          have h1 : (1920 * CAP_UNIT * F * (F + 1000000 * ms)) * ctx.mass T2 <
              1920 * (1000000 * E) * (1000000 * E + 1000000 * ctx.mass T2) * ms := by
            have hlt1 : F * CAP_UNIT < 1000000 * E := hgt
            have hle2 : ctx.mass T2 ≤ ms * CAP_UNIT := hT2_mass
            have hms_pos : 0 < ms := Nat.pos_of_ne_zero hms_ne
            have ht1_le : (F * CAP_UNIT) * F * ctx.mass T2 ≤ (1000000 * E) * (1000000 * E) * ms := by
              calc (F * CAP_UNIT) * F * ctx.mass T2
                  ≤ (F * CAP_UNIT) * F * (ms * CAP_UNIT) := Nat.mul_le_mul_left _ hle2
                _ = (F * CAP_UNIT) * (F * CAP_UNIT) * ms := by ring
                _ ≤ (1000000 * E) * (1000000 * E) * ms := Nat.mul_le_mul_right _ (Nat.mul_le_mul hlt1.le hlt1.le)
            have ht2_lt : (F * CAP_UNIT) * (1000000 * ms) * ctx.mass T2 <
                (1000000 * E) * (1000000 * ms) * ctx.mass T2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlt1 (by omega)) hMs_pos
            have hsum_lt : (F * CAP_UNIT) * F * ctx.mass T2 + (F * CAP_UNIT) * (1000000 * ms) * ctx.mass T2 <
                (1000000 * E) * (1000000 * E) * ms + (1000000 * E) * (1000000 * ms) * ctx.mass T2 :=
              Nat.add_lt_add_of_le_of_lt ht1_le ht2_lt
            have hlhs : (1920 * CAP_UNIT * F * (F + 1000000 * ms)) * ctx.mass T2 =
                1920 * ((F * CAP_UNIT) * F * ctx.mass T2 + (F * CAP_UNIT) * (1000000 * ms) * ctx.mass T2) := by ring
            have hrhs : 1920 * (1000000 * E) * (1000000 * E + 1000000 * ctx.mass T2) * ms =
                1920 * ((1000000 * E) * (1000000 * E) * ms + (1000000 * E) * (1000000 * ms) * ctx.mass T2) := by ring
            rw [hlhs, hrhs]
            exact Nat.mul_lt_mul_of_pos_left hsum_lt (by decide)
          have h2 : 1920 * (1000000 * E) * (1000000 * E + 1000000 * ctx.mass T2) * ms ≤
              (1000000 * 1000000 * ms * B_A g0B g0B g0B) * ctx.mass T2 := by
            calc 1920 * (1000000 * E) * (1000000 * E + 1000000 * ctx.mass T2) * ms
                = (1000000 * 1000000 * ms) * (1920 * E * (E + ctx.mass T2)) := by ring
              _ ≤ (1000000 * 1000000 * ms) * (ctx.mass T2 * B_A g0B g0B g0B) := Nat.mul_le_mul_left _ hE_quad
              _ = (1000000 * 1000000 * ms * B_A g0B g0B g0B) * ctx.mass T2 := by ring
          have h3 : (1000000 * 1000000 * ms * B_A g0B g0B g0B) * ctx.mass T2 ≤
              (1920 * CAP_UNIT * F * (F + 1000000 * ms)) * ctx.mass T2 := Nat.mul_le_mul_right _ hq_chk
          omega
      rw [hsum_split]
      have hadd : 1000000 * capW8000 u_hi + F = (globalOwnW24k[u_lo]!)[kIdx]! * slopeVal kIdx blo jlo tlo := by
        dsimp only [F, tlo]; omega
      calc 1000000 * (ctx.mass Tq + E) = 1000000 * ctx.mass Tq + 1000000 * E := by ring
        _ ≤ 1000000 * (capW8000 u_hi * CAP_UNIT) + F * CAP_UNIT := Nat.add_le_add (Nat.mul_le_mul_left _ hM1_le) hE_bound
        _ = (1000000 * capW8000 u_hi + F) * CAP_UNIT := by ring
        _ = ((globalOwnW24k[u_lo]!)[kIdx]! * slopeVal kIdx blo jlo tlo) * CAP_UNIT := by rw [hadd]
        _ ≤ ((globalOwnW24k[W_lo - 1]!)[kIdx]! * slopeVal kIdx b j t) * CAP_UNIT :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hg_le hslope_le)

end Koala6978.Jet4.Subcase2bTables24k_G
