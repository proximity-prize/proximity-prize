-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart065
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace CoreMode1Hodge7014.Balanced
open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 BranchContact7000 MobileSystem7000
open CoreMode0Hodge7000 LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]
section Case1SmallDifferent
lemma mode1_exc_control (t x : ℚ) (ht : 1 / 2 ≤ t) (hx0 : 0 ≤ x)
    (hx : x ≤ (100 / 20 : ℚ) * (134 / 500 : ℚ)) :
    2 * t * x ≤ ((80 / 20 : ℚ) * t + max 0 (1 - t) - x) ^ 2 := by
  let c1 : ℚ := (100 / 20 : ℚ) * (134 / 500 : ℚ)
  have hx_c1 : x ≤ c1 := hx
  by_cases ht1 : t ≤ 1
  · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t)]
    have hid : ((80 / 20 : ℚ) * t + (1 - t) - x) ^ 2 - 2 * t * x =
        (t - 1 / 2) * ((60 / 20 : ℚ) ^ 2 * t - 2 * (1 - x) ^ 2) +
        2 * t * ((100 / 40 - x) ^ 2 - x) := by ring
    have h1 : 0 ≤ (60 / 20 : ℚ) ^ 2 * t - 2 * (1 - x) ^ 2 := by
      have hB : (1 - x) ^ 2 ≤ 1 := by
        have hlo : -1 ≤ 1 - x := by dsimp only [c1] at hx_c1; linarith
        have hhi : 1 - x ≤ 1 := by linarith
        nlinarith
      nlinarith
    have h2 : 0 ≤ (100 / 40 - x) ^ 2 - x := by
      have hg : (100 / 40 - x) ^ 2 - x =
          ((100 / 40 - c1) ^ 2 - c1) + (c1 - x) * (120 / 20 - x - c1) := by ring
      have hc0 : (0 : ℚ) ≤ (100 / 40 - c1) ^ 2 - c1 := by dsimp only [c1]; norm_num
      have hlin : (0 : ℚ) ≤ 120 / 20 - x - c1 := by dsimp only [c1] at hx_c1 ⊢; linarith
      rw [hg]; nlinarith
    have hdiff : 0 ≤ ((80 / 20 : ℚ) * t + (1 - t) - x) ^ 2 - 2 * t * x := by
      rw [hid]; nlinarith
    linarith
  · push Not at ht1
    rw [max_eq_left (by linarith : 1 - t ≤ 0)]
    have hid : ((80 / 20 : ℚ) * t + 0 - x) ^ 2 - 2 * t * x =
        (t - 1) * ((80 / 20 : ℚ) ^ 2 * t - x ^ 2) +
        t * ((80 / 20 - x) ^ 2 - 2 * x) := by ring
    have h1 : 0 ≤ (80 / 20 : ℚ) ^ 2 * t - x ^ 2 := by
      have hx2 : x ^ 2 ≤ c1 ^ 2 := by nlinarith
      have hc2 : c1 ^ 2 ≤ (80 / 20 : ℚ) ^ 2 := by dsimp only [c1]; norm_num
      nlinarith
    have h2 : 0 ≤ (80 / 20 - x) ^ 2 - 2 * x := by
      have hg : (80 / 20 - x) ^ 2 - 2 * x =
          ((80 / 20 - c1) ^ 2 - 2 * c1) + (c1 - x) * (100 / 10 - x - c1) := by ring
      have hc0 : (0 : ℚ) ≤ (80 / 20 - c1) ^ 2 - 2 * c1 := by dsimp only [c1]; norm_num
      have hlin : (0 : ℚ) ≤ 100 / 10 - x - c1 := by dsimp only [c1] at hx_c1 ⊢; linarith
      rw [hg]; nlinarith
    have hdiff : 0 ≤ ((80 / 20 : ℚ) * t + 0 - x) ^ 2 - 2 * t * x := by
      rw [hid]; nlinarith
    linarith
theorem core_mode1_case1_small_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hsmall : ringChar C = 0 ∨
      500 * inter S (differentDiv S) (poleDivZ S) ≤
        134 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (a c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    ((I.card + c_missing : ℕ) : ℚ) ≤ (100 / 10 : ℚ) * (a : ℚ) := by
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  let L_div : S.Div := (80 : ℤ) • R + (20 : ℤ) • D
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  obtain ⟨hRR_nn, hDD_le, hRD_le, hDA_le, hDB_le, hDB_nn⟩ := horiz_different_self_inter_bounds hnef
  have hR_split : R = R_h + E := differentDiv_eq_horiz_add_vert S
  have hE_nn : 0 ≤ E := vertDifferent_nonneg S
  have hRE_nn : 0 ≤ inter S R E := by
    conv_rhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (E W) = (E W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    exact mul_nonneg (div_nonneg_apply hE_nn W) (hnef W)
  have hLA_le : inter S L_div A ≤ 100 * inter S R A - 20 * inter S E A := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_pos : 0 < inter S L_div B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_le : inter S L_div B ≤ 100 * inter S R B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  let x : ℚ := (inter S L_div B : ℚ) / d
  have hx_pos : (0 : ℚ) < x := div_pos (Int.cast_pos.mpr hLB_pos) hd_pos

  let I_ram := I.filter fun i => ¬ IsUnramifiedShift S (z i)
  let I_unr := I.filter fun i => IsUnramifiedShift S (z i)
  have hI_card : I.card = I_ram.card + I_unr.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun i => IsUnramifiedShift S (z i))
    dsimp only [I_ram, I_unr]; omega
  have hram_le : (I_ram.card : ℤ) ≤ inter S E A :=
    ramified_shifts_card_le_Hv hnoX hnoZ I z hz_inj
  let isNonExc : ι → Prop := fun i =>
    ringChar C = 0 ∨
      inter S D (Finsupp.single (C_i i) 1) + inter S R (Finsupp.single (C_i i) 1) < (ringChar C : ℤ)
  let I_0 := I_unr.filter isNonExc
  let I_exc := I_unr.filter fun i => ¬ isNonExc i
  have hIunr_sub : I_unr ⊆ I := Finset.filter_subset _ _
  have hI0_sub : I_0 ⊆ I_unr := Finset.filter_subset _ _
  have hIexc_sub : I_exc ⊆ I_unr := Finset.filter_subset _ _

  have hI0_inj : Set.InjOn z I_0 := hz_inj.mono (Finset.coe_subset.mpr (hI0_sub.trans hIunr_sub))
  have hI0_G : ∀ i ∈ I_0, IsRatLiftGraph S (z i) (C_i i) := fun i hi => hG i (hIunr_sub (hI0_sub hi))
  have hI0_unr : ∀ i ∈ I_0, IsUnramifiedShift S (z i) := fun i hi => (Finset.mem_filter.mp (hI0_sub hi)).2
  have hI0_ne : ∀ i ∈ I_0, isNonExc i := fun i hi => (Finset.mem_filter.mp hi).2
  have hU_D0 : ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) ≤ inter S D (R + D) := by
    have hDsupp : D.support = R_h.support := redHorizDifferent_support S
    have hD_exp : ∀ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) =
        ∑ D_j ∈ R_h.support, inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) := fun i _ => by
      conv_lhs => arg 1; arg 2; rw [← Finsupp.sum_single D]
      rw [Finsupp.sum, hDsupp, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j hDj => ?_
      rw [redHorizDifferent_apply, ite_eq_left hDj]
    rw [Finset.sum_congr rfl hD_exp, Finset.sum_comm]
    have hRHS_exp : inter S D (R + D) = ∑ D_j ∈ R_h.support, inter S (Finsupp.single D_j 1) (R + D) := by
      conv_lhs => arg 1; arg 2; rw [← Finsupp.sum_single D]
      rw [Finsupp.sum, hDsupp, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j hDj => ?_
      rw [redHorizDifferent_apply, ite_eq_left hDj]
    rw [hRHS_exp]
    exact Finset.sum_le_sum fun D_j hDj =>
      horizontal_contact_bound hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne
  have hU_Rh0 : ∑ i ∈ I_0, inter S R_h (Finsupp.single (C_i i) 1) ≤ inter S R_h (R + D) := by
    have hRh_exp : ∀ i ∈ I_0, inter S R_h (Finsupp.single (C_i i) 1) =
        ∑ D_j ∈ R_h.support, R_h D_j * inter S (Finsupp.single D_j 1) (Finsupp.single (C_i i) 1) := fun i _ => by
      conv_lhs => rw [← Finsupp.sum_single R_h]
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j _ => ?_
      rw [show Finsupp.single D_j (R_h D_j) = (R_h D_j) • Finsupp.single D_j 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hRh_exp, Finset.sum_comm]
    have hRHS_exp : inter S R_h (R + D) =
        ∑ D_j ∈ R_h.support, R_h D_j * inter S (Finsupp.single D_j 1) (R + D) := by
      conv_lhs => rw [← Finsupp.sum_single R_h]
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun D_j _ => ?_
      rw [show Finsupp.single D_j (R_h D_j) = (R_h D_j) • Finsupp.single D_j 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rw [hRHS_exp]
    refine Finset.sum_le_sum fun D_j hDj => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (horizontal_contact_bound hnoX hnoZ htame hDj I_0 z C_i hI0_inj hI0_G hI0_unr hI0_ne)
      (div_nonneg_apply (horizDifferent_nonneg S) D_j)
  have hU_E0 : ∑ i ∈ I_0, inter S E (Finsupp.single (C_i i) 1) ≤ inter S D E :=
    sum_vertDifferent_inter_ratLiftGraph_le hnoX hnoZ hAA hBB hAB hnef I_0 z C_i hI0_inj hI0_G hI0_unr
  have hU_0 : ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) ≤ inter S R R + inter S R D := by
    have hsum_eq : ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) =
        ∑ i ∈ I_0, inter S R_h (Finsupp.single (C_i i) 1) +
        ∑ i ∈ I_0, inter S E (Finsupp.single (C_i i) 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hR_split, map_add, LinearMap.add_apply]
    have hRHS : inter S R_h (R + D) + inter S D E = inter S R R - inter S R E + inter S R D := by
      have hRh_eq : R_h = R - E := by rw [hR_split]; abel
      rw [hRh_eq]
      simp only [map_add, map_sub, LinearMap.sub_apply]
      rw [inter_comm S E R, inter_comm S D E]
      ring
    linarith
  have hU_D0' : ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) ≤ inter S R D + inter S D D := by
    rw [map_add, inter_comm S D R] at hU_D0; exact hU_D0

  have hL_quad : 0 ≤ (inter S L_div L_div : ℚ) -
      40 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) -
      400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    have hL2 : inter S L_div L_div = 6400 * inter S R R + 3200 * inter S R D + 400 * inter S D D := by
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        inter_comm S D R]; ring
    have hUL : ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) =
        80 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) +
        20 * ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hint : 0 ≤ inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) := by
      linarith
    have hcast : (0 : ℚ) ≤ ((inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by exact_mod_cast hint
    push_cast at hcast; exact hcast

  have hexc_term : ∀ i ∈ I_exc,
      0 < (inter S R (Finsupp.single (C_i i) 1) : ℚ) ∧
      40 * x ≤ ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := fun i hi => by
    have hi_unr : i ∈ I_unr := hIexc_sub hi
    have hi_I : i ∈ I := hIunr_sub hi_unr
    have hunr_i : IsUnramifiedShift S (z i) := (Finset.mem_filter.mp hi_unr).2
    have hnot_ne : ¬ isNonExc i := (Finset.mem_filter.mp hi).2
    dsimp only [isNonExc] at hnot_ne; push Not at hnot_ne
    obtain ⟨hp_ne0, hge_p⟩ := hnot_ne
    have hp_pos_q : (0 : ℚ) < (ringChar C : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp_ne0)
    have h500G_le : 500 * inter S R B ≤ 134 * (ringChar C : ℤ) * inter S A B :=
      hsmall.resolve_left hp_ne0
    have hx_le : x ≤ 100 * 134 * (ringChar C : ℚ) / 500 := by
      dsimp only [x]
      rw [div_le_iff₀ hd_pos]
      have h1 : (inter S L_div B : ℚ) ≤ 100 * (inter S R B : ℚ) := by exact_mod_cast hLB_le
      have h2 : 500 * (inter S R B : ℚ) ≤ 134 * (ringChar C : ℚ) * d := by
        dsimp only [d]; exact_mod_cast h500G_le
      nlinarith

    have hDC_nn : 0 ≤ inter S D (Finsupp.single (C_i i) 1) := by
      have hRC0 : R (C_i i) = 0 := isUnramifiedShift_differentDiv_zero (hG i hi_I) hunr_i
      have hDC0 : D (C_i i) = 0 := by
        have hle : D (C_i i) ≤ R_h (C_i i) := redHorizDifferent_le_horizDifferent S (C_i i)
        have hRh0 : R_h (C_i i) = 0 := by
          have h1 : R (C_i i) = R_h (C_i i) + E (C_i i) := by rw [hR_split, Finsupp.add_apply]
          have h2 : 0 ≤ R_h (C_i i) := div_nonneg_apply (horizDifferent_nonneg S) (C_i i)
          have h3 : 0 ≤ E (C_i i) := div_nonneg_apply hE_nn (C_i i); omega
        have h4 : 0 ≤ D (C_i i) := div_nonneg_apply (redHorizDifferent_nonneg S) (C_i i); omega
      refine inter_nonneg_of_effective_disjoint (redHorizDifferent_nonneg S)
        (Finsupp.single_nonneg.mpr (by omega)) (Finset.disjoint_right.mpr fun W hW => ?_)
      have hEq : W = C_i i := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
      subst hEq; exact Finsupp.notMem_support_iff.mpr hDC0
    have hDC_le_RC : inter S D (Finsupp.single (C_i i) 1) ≤ inter S R (Finsupp.single (C_i i) 1) := by
      have hRsubD_nn : 0 ≤ R - D := fun W => by
        change (0 : ℤ) ≤ R W - D W
        have h1 : R W = R_h W + E W := by rw [hR_split, Finsupp.add_apply]
        have h2 : D W ≤ R_h W := redHorizDifferent_le_horizDifferent S W
        have h3 : 0 ≤ E W := div_nonneg_apply hE_nn W; omega
      have hRC0 : R (C_i i) = 0 := isUnramifiedShift_differentDiv_zero (hG i hi_I) hunr_i
      have hRsubD_0 : (R - D) (C_i i) = 0 := by
        have h1 : 0 ≤ (R - D) (C_i i) := div_nonneg_apply hRsubD_nn (C_i i)
        have h2 : 0 ≤ D (C_i i) := div_nonneg_apply (redHorizDifferent_nonneg S) (C_i i)
        rw [Finsupp.sub_apply] at h1 ⊢; omega
      have hnn : 0 ≤ inter S (R - D) (Finsupp.single (C_i i) 1) := by
        refine inter_nonneg_of_effective_disjoint hRsubD_nn (Finsupp.single_nonneg.mpr (by omega))
          (Finset.disjoint_right.mpr fun W hW => ?_)
        have hEq : W = C_i i := Finset.mem_singleton.mp (Finsupp.support_single_subset hW)
        subst hEq; exact Finsupp.notMem_support_iff.mpr hRsubD_0
      rw [map_sub, LinearMap.sub_apply] at hnn; omega
    have hLC_eq : (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) =
        80 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
        20 * (inter S D (Finsupp.single (C_i i) 1) : ℚ) := by
      dsimp only [L_div]
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    set ℓ : ℚ := (inter S R (Finsupp.single (C_i i) 1) : ℚ)
    set δ : ℚ := (inter S D (Finsupp.single (C_i i) 1) : ℚ)
    set p_q : ℚ := (ringChar C : ℚ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; exact_mod_cast hDC_nn
    have hδ_le_ℓ : δ ≤ ℓ := by dsimp only [δ, ℓ]; exact_mod_cast hDC_le_RC
    have hp_le : p_q ≤ δ + ℓ := by
      have hcast : ((ringChar C : ℤ) : ℚ) ≤
          ((inter S D (Finsupp.single (C_i i) 1) + inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by
        exact_mod_cast hge_p
      push_cast at hcast; exact hcast
    have hℓ_pos : 0 < ℓ := by linarith
    refine ⟨hℓ_pos, ?_⟩
    rw [le_div_iff₀ hℓ_pos, hLC_eq]

    let t_q : ℚ := ℓ / p_q
    let X_q : ℚ := x / (20 * p_q)
    have ht_ge : 1 / 2 ≤ t_q := by
      dsimp only [t_q]; rw [le_div_iff₀ hp_pos_q]; linarith
    have hX_nn : 0 ≤ X_q := by dsimp only [X_q]; positivity
    have hX_le : X_q ≤ (100 / 20 : ℚ) * (134 / 500 : ℚ) := by
      dsimp only [X_q]
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < 20 * p_q)]
      linarith
    have hctrl := mode1_exc_control t_q X_q ht_ge hX_nn hX_le
    have hbase_nn : 0 ≤ (80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q := by
      by_cases ht1 : t_q ≤ 1
      · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t_q)]; linarith
      · rw [max_eq_left (by linarith : 1 - t_q ≤ 0)]; linarith
    have hbase_le : 20 * p_q * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ≤
        80 * ℓ + 20 * δ - x := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      have hmax_le : p_q * max 0 (1 - t_q) ≤ δ := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hp_pos_q), mul_zero]
        refine max_le hδ_nn ?_
        have h1 : p_q * (1 - t_q) = p_q - ℓ := by dsimp only [t_q]; field_simp [hp_ne]
        linarith
      have heq : 20 * p_q * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) =
          80 * ℓ + 20 * (p_q * max 0 (1 - t_q)) - x := by
        dsimp only [t_q, X_q]; field_simp [hp_ne]
      linarith
    have hsq_le : (20 * p_q * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 ≤
        (80 * ℓ + 20 * δ - x) ^ 2 := by
      have h0 : 0 ≤ 20 * p_q * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) :=
        mul_nonneg (by positivity) hbase_nn
      nlinarith
    have hmul_eq : (20 * p_q) ^ 2 * (2 * t_q * X_q) = 40 * x * ℓ := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      dsimp only [t_q, X_q]; field_simp [hp_ne]; ring
    have hmul_le : (20 * p_q) ^ 2 * (2 * t_q * X_q) ≤
        (20 * p_q * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 := by
      calc (20 * p_q) ^ 2 * (2 * t_q * X_q)
          ≤ (20 * p_q) ^ 2 * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ^ 2 :=
            mul_le_mul_of_nonneg_left hctrl (sq_nonneg _)
        _ = (20 * p_q * ((80 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 :=
            (mul_pow _ _ 2).symm
    linarith

  let w : ι → ℚ := fun i =>
    if isNonExc i then -20
    else ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) /
      (inter S R (Finsupp.single (C_i i) 1) : ℚ)
  have hIunr_inj : Set.InjOn z I_unr := hz_inj.mono (Finset.coe_subset.mpr hIunr_sub)
  have hIunr_G : ∀ i ∈ I_unr, IsRatLiftGraph S (z i) (C_i i) := fun i hi => hG i (hIunr_sub hi)
  have hHodge := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB L_div I_unr z C_i hIunr_inj hIunr_G w
  have hsplit_sum : ∀ f : ι → ℚ, ∑ i ∈ I_unr, f i = ∑ i ∈ I_0, f i + ∑ i ∈ I_exc, f i := fun f =>
    (Finset.sum_filter_add_sum_filter_not I_unr isNonExc f).symm
  have hlin_sum : 2 * ∑ i ∈ I_unr, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
      ∑ i ∈ I_unr, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) =
      (-40 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) -
        400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
        40 * (I_0.card : ℚ) * x) +
      ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    rw [hsplit_sum (fun i => w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x)),
      hsplit_sum (fun i => (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ))]
    have hI0_1 : ∑ i ∈ I_0, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) =
        -20 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) + 20 * (I_0.card : ℚ) * x := by
      have hterm : ∀ i ∈ I_0, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) =
          -20 * (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) + 20 * x := fun i hi => by
        dsimp only [w]; rw [ite_eq_left (hI0_ne i hi)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]; ring
    have hI0_2 : ∑ i ∈ I_0, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) =
        400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp only [w]; rw [ite_eq_left (hI0_ne i hi)]; ring
    have hIexc_comb : 2 * ∑ i ∈ I_exc, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
        ∑ i ∈ I_exc, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) =
        ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
          (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : ¬ isNonExc i := (Finset.mem_filter.mp hi).2
      have hℓ0 : (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≠ 0 := ne_of_gt (hexc_term i hi).1
      dsimp only [w]; rw [ite_eq_right hnot]; field_simp [hℓ0]; ring
    linarith
  have hexc_sum_ge : 40 * (I_exc.card : ℚ) * x ≤
      ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    calc 40 * (I_exc.card : ℚ) * x = ∑ _ ∈ I_exc, (40 * x) := by simp; ring
      _ ≤ ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
            (inter S R (Finsupp.single (C_i i) 1) : ℚ) :=
          Finset.sum_le_sum fun i hi => (hexc_term i hi).2
  have hIunr_card : (I_unr.card : ℚ) = (I_0.card : ℚ) + (I_exc.card : ℚ) := by
    have h := Finset.card_filter_add_card_filter_not (s := I_unr) (p := isNonExc)
    exact_mod_cast h.symm
  have hIunr_le_LA : 20 * (I_unr.card : ℚ) ≤ (inter S L_div A : ℚ) := by
    have h2x_le : 2 * x * (20 * (I_unr.card : ℚ) - (inter S L_div A : ℚ)) ≤ 0 := by
      have hHodge' : (inter S L_div L_div : ℚ) - 2 * (inter S L_div A : ℚ) * x +
          (2 * ∑ i ∈ I_unr, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
           ∑ i ∈ I_unr, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ)) ≤ 0 := by
        dsimp only [A, B, R, d, x] at hHodge ⊢; linarith
      rw [hlin_sum] at hHodge'
      have hcard_mul : 40 * (I_0.card : ℚ) * x + 40 * (I_exc.card : ℚ) * x =
          2 * x * (20 * (I_unr.card : ℚ)) := by
        rw [hIunr_card]; ring
      linarith
    nlinarith

  have hLA_le_q : (inter S L_div A : ℚ) ≤ 100 * (inter S R A : ℚ) - 20 * (inter S E A : ℚ) := by
    exact_mod_cast hLA_le
  have hram_le_q : (I_ram.card : ℚ) ≤ (inter S E A : ℚ) := by exact_mod_cast hram_le
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by exact_mod_cast hmiss
  have hI_card_q : (I.card : ℚ) = (I_ram.card : ℚ) + (I_unr.card : ℚ) := by exact_mod_cast hI_card
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
  push_cast; linarith
end Case1SmallDifferent
section Case2LargeDifferent
private lemma case2_u_elimination_mode1 (N a H_q c_m ε u : ℚ)
    (ha_nn : 0 ≤ a) (hHq_nn : 0 ≤ H_q) (hHq_le1 : H_q ≤ 1)
    (hcm_le_a : c_m ≤ a) (hcm_le_Hq : c_m ≤ a * (1 - H_q))
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hIneq1 : N * (u - 1) ^ 2 ≤ 4 * a * H_q * u)
    (hIneq2 : N * ε ^ 2 ≤ 4 * a * u) :
    (N + c_m) * ε ^ 2 ≤ 4 * (1 + ε) * a := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hε2_leε : ε ^ 2 ≤ ε := by nlinarith
  have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
  by_cases hu_le1 : u ≤ 1
  · have hNε2 : N * ε ^ 2 ≤ 4 * a := by nlinarith
    have hcmε2 : c_m * ε ^ 2 ≤ 4 * ε * a := by nlinarith
    linarith
  · push Not at hu_le1
    let t : ℚ := (u - 1) / ε
    have ht_pos : 0 < t := div_pos (by linarith) hε_pos
    have hu_eq : u = 1 + ε * t := by dsimp only [t]; field_simp [ne_of_gt hε_pos]; ring
    have hu_sub1 : u - 1 = ε * t := by rw [hu_eq]; ring
    by_cases ht2_le : t ^ 2 ≤ H_q
    · have ht_le1 : t ≤ 1 := by
        by_contra hgt; push Not at hgt
        have : (1 : ℚ) < t ^ 2 := by nlinarith
        linarith
      have hNε2 : N * ε ^ 2 ≤ 4 * a * (1 + ε * t) := by rw [← hu_eq]; exact hIneq2
      have hcm_t : c_m ≤ a * (1 - t ^ 2) := by
        have : a * (1 - H_q) ≤ a * (1 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ha_nn
        exact le_trans hcm_le_Hq this
      have hpoly : 4 * (1 + ε * t) + ε ^ 2 * (1 - t ^ 2) ≤ 4 * (1 + ε) := by
        have hid : 4 * (1 + ε) - (4 * (1 + ε * t) + ε ^ 2 * (1 - t ^ 2)) =
            (1 - t) * (4 * ε - ε ^ 2 * (1 + t)) := by ring
        have hfac1 : 0 ≤ 1 - t := by linarith
        have hfac2 : 0 ≤ 4 * ε - ε ^ 2 * (1 + t) := by nlinarith
        nlinarith
      have hcmε2 : c_m * ε ^ 2 ≤ a * (ε ^ 2 * (1 - t ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_right hcm_t (le_of_lt hε2_pos)
        linarith
      have hmul_poly := mul_le_mul_of_nonneg_left hpoly ha_nn
      linarith
    · push Not at ht2_le
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      let r : ℚ := H_q / t ^ 2
      have hr_nn : 0 ≤ r := div_nonneg hHq_nn (le_of_lt ht2_pos)
      have hr_lt1 : r < 1 := (div_lt_one ht2_pos).mpr ht2_le
      have hHq_eq : H_q = r * t ^ 2 := by dsimp only [r]; field_simp [ne_of_gt ht2_pos]
      have hNε2 : N * ε ^ 2 ≤ 4 * a * r * (1 + ε * t) := by
        rw [← mul_le_mul_iff_left₀ ht2_pos]
        calc (N * ε ^ 2) * t ^ 2 = N * (u - 1) ^ 2 := by rw [hu_sub1]; ring
          _ ≤ 4 * a * H_q * u := hIneq1
          _ = (4 * a * r * (1 + ε * t)) * t ^ 2 := by rw [hHq_eq, hu_eq]; ring
      have hrt_le1 : r * t ≤ 1 := by
        have hsq_nn : 0 ≤ r * (t - 1) ^ 2 := mul_nonneg hr_nn (sq_nonneg _)
        have ham : 2 * r * t ≤ r + r * t ^ 2 := by linarith
        rw [← hHq_eq] at ham
        linarith
      have hpoly : 4 * r * (1 + ε * t) + ε ^ 2 * (1 - r * t ^ 2) ≤ 4 * (1 + ε) := by
        have h1 : 4 * ε ^ 2 * (1 - r) ≤ 4 * (1 - r) := by nlinarith
        have h2 : 4 * ε ^ 2 * (1 - r * t) ≤ 4 * ε * (1 - r * t) := by nlinarith
        have hid : 4 * (1 - r) + 4 * (1 - r * t) - (1 - r * t ^ 2) =
            6 * (1 - r) + (1 - r * t ^ 2) + 2 * r * (t - 1) ^ 2 := by ring
        have hinner : 0 ≤ 4 * (1 - r) + 4 * (1 - r * t) - (1 - r * t ^ 2) := by
          rw [hid]
          have hrt2_le : r * t ^ 2 ≤ 1 := by rw [← hHq_eq]; exact hHq_le1
          have hsq : 0 ≤ 2 * r * (t - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          linarith
        have hmul := mul_nonneg (le_of_lt hε2_pos) hinner
        linarith
      have hcmε2 : c_m * ε ^ 2 ≤ a * (ε ^ 2 * (1 - r * t ^ 2)) := by
        rw [hHq_eq] at hcm_le_Hq
        have h1 := mul_le_mul_of_nonneg_right hcm_le_Hq (le_of_lt hε2_pos)
        linarith
      have hmul_poly := mul_le_mul_of_nonneg_left hpoly ha_nn
      linarith
private lemma case2_rational_elimination_mode1 (N a H c_m x y ε U B0 S_DC lam : ℚ)
    (hN_pos : 0 < N) (ha_nn : 0 ≤ a) (hH_nn : 0 ≤ H) (hcm_nn : 0 ≤ c_m)
    (hmiss : 2 * c_m + H ≤ 2 * a)
    (hx_pos : 0 < x) (hy_pos : 0 < y)
    (h2y_ge_x : x ≤ 2 * y) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hU_pos : 0 < U) (hB0_nn : 0 ≤ B0) (hB0_le_2ay : B0 ≤ 2 * a * y)
    (hlam_lt : lam ≤ (1 - ε) * y) (hS_DC_le : S_DC ≤ N * lam + B0)
    (hHodge1 : (U - N * x) ^ 2 ≤ 2 * H * x * U)
    (hHodge2 : (N * y - S_DC) ^ 2 ≤ (2 * a * y - B0) * U) :
    N + c_m ≤ (4 * (1 + ε) / ε ^ 2) * a := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have ha_pos : 0 < a := by
    by_contra ha_le
    have ha0 : a = 0 := le_antisymm (not_lt.mp ha_le) ha_nn
    have hB0_0 : B0 = 0 := le_antisymm (by rw [ha0] at hB0_le_2ay; linarith) hB0_nn
    rw [ha0, hB0_0] at hHodge2
    rw [hB0_0] at hS_DC_le
    have hsq0 : (N * y - S_DC) ^ 2 ≤ 0 := by linarith
    have heq0 : N * y - S_DC = 0 := by nlinarith [sq_nonneg (N * y - S_DC)]
    have hNεy_pos : 0 < N * ε * y := by positivity
    nlinarith
  have hcm_le_a : c_m ≤ a := by linarith
  have h4_ge : 4 * a / ε + a ≤ (4 * (1 + ε) / ε ^ 2) * a := by
    have h1 : 4 / ε + 1 ≤ 4 * (1 + ε) / ε ^ 2 := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
      rw [show 4 / ε + 1 = (4 * ε + ε ^ 2) / ε ^ 2 by field_simp [hε_ne],
        div_le_div_iff_of_pos_right hε2_pos]
      nlinarith
    calc 4 * a / ε + a = (4 / ε + 1) * a := by ring
      _ ≤ (4 * (1 + ε) / ε ^ 2) * a := mul_le_mul_of_nonneg_right h1 ha_nn
  by_cases hB0_big : N * ε * y ≤ B0
  · have hN_le : N ≤ 4 * a / ε := by
      rw [le_div_iff₀ hε_pos]; nlinarith
    linarith
  · push Not at hB0_big
    have hgap : N * ε * y - B0 ≤ N * y - S_DC := by nlinarith
    have hquad : (N * ε * y - B0) ^ 2 ≤ (2 * a * y - B0) * U :=
      le_trans (by nlinarith) hHodge2
    by_cases hU_small : U ≤ 8 * a * y
    · have hNε_le : N * ε * y ≤ 4 * a * y := by
        by_contra hgt; push Not at hgt
        have hsq_gt : (4 * a * y - B0) ^ 2 < (N * ε * y - B0) ^ 2 := by nlinarith
        have h2ay_sub_nn : 0 ≤ 2 * a * y - B0 := by linarith
        have hmul_le : (2 * a * y - B0) * U ≤ (2 * a * y - B0) * (8 * a * y) :=
          mul_le_mul_of_nonneg_left hU_small h2ay_sub_nn
        nlinarith [sq_nonneg B0]
      have hN_le : N ≤ 4 * a / ε := by
        rw [le_div_iff₀ hε_pos]; nlinarith
      linarith
    · push Not at hU_small
      have hNε2_le : (N * ε * y) ^ 2 ≤ 2 * a * y * U := by
        by_cases hmid : 2 * N * ε * y ≤ U + B0
        · nlinarith
        · push Not at hmid
          have h1 : U - B0 < 2 * (N * ε * y - B0) := by linarith
          have h2 : 0 ≤ U - B0 := by linarith
          have hsq : (U - B0) ^ 2 < 4 * (N * ε * y - B0) ^ 2 := by nlinarith
          nlinarith [sq_nonneg B0]
      let H_q : ℚ := H / (2 * a)
      have hHq_nn : 0 ≤ H_q := div_nonneg hH_nn (by positivity)
      have hHq_le1 : H_q ≤ 1 := by
        dsimp only [H_q]; rw [div_le_one (by positivity : (0 : ℚ) < 2 * a)]; linarith
      have hH_eq : H = 2 * a * H_q := by
        dsimp only [H_q]; field_simp [ne_of_gt ha_pos]
      have hcm_le_Hq : c_m ≤ a * (1 - H_q) := by
        rw [hH_eq] at hmiss; linarith
      let u : ℚ := U / (N * x)
      have hNx_pos : 0 < N * x := mul_pos hN_pos hx_pos
      have hu_pos : 0 < u := div_pos hU_pos hNx_pos
      have hU_eq : U = N * x * u := by dsimp only [u]; field_simp [ne_of_gt hNx_pos]
      have hIneq1 : N * (u - 1) ^ 2 ≤ 4 * a * H_q * u := by
        have hNx2 : 0 < N * x ^ 2 := mul_pos hN_pos (sq_pos_of_pos hx_pos)
        rw [← mul_le_mul_iff_left₀ hNx2]
        calc (N * (u - 1) ^ 2) * (N * x ^ 2) = (U - N * x) ^ 2 := by rw [hU_eq]; ring
          _ ≤ 2 * H * x * U := hHodge1
          _ = (4 * a * H_q * u) * (N * x ^ 2) := by rw [hU_eq, hH_eq]; ring
      have hIneq2 : N * ε ^ 2 ≤ 4 * a * u := by
        have h1 : N ^ 2 * ε ^ 2 * y ≤ 2 * a * U := by
          rw [← mul_le_mul_iff_left₀ hy_pos]
          calc (N ^ 2 * ε ^ 2 * y) * y = (N * ε * y) ^ 2 := by ring
            _ ≤ 2 * a * y * U := hNε2_le
            _ = (2 * a * U) * y := by ring
        rw [← mul_le_mul_iff_left₀ hNx_pos]
        calc (N * ε ^ 2) * (N * x) = (N ^ 2 * ε ^ 2) * x := by ring
          _ ≤ (N ^ 2 * ε ^ 2) * (2 * y) := mul_le_mul_of_nonneg_left h2y_ge_x (by positivity)
          _ = 2 * (N ^ 2 * ε ^ 2 * y) := by ring
          _ ≤ 2 * (2 * a * U) := by linarith
          _ = (4 * a * u) * (N * x) := by rw [hU_eq]; ring

      rw [show (4 * (1 + ε) / ε ^ 2) * a = 4 * (1 + ε) * a / ε ^ 2 by ring,
        le_div_iff₀ hε2_pos]
      exact case2_u_elimination_mode1 N a H_q c_m ε u ha_nn hHq_nn hHq_le1 hcm_le_a
        hcm_le_Hq hε_pos hε_le_one hIneq1 hIneq2
theorem core_mode1_case2_large_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hlarge : 0 < ringChar C ∧
      134 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) <
        500 * inter S (differentDiv S) (poleDivZ S))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (mobileDiv S S_fin hne) (poleDivX S) ≤ (a : ℤ))
    (hDB : inter S (mobileDiv S S_fin hne) (poleDivZ S) = (b_0 : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 1000 * lam < 134 * ringChar C)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q)))
    (c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (134 * (ringChar C : ℚ))
    ((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  let p_q : ℚ := (ringChar C : ℚ)
  have hp_pos : (0 : ℚ) < p_q := Nat.cast_pos.mpr hlarge.1
  let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (134 * p_q)
  have hε_pos : (0 : ℚ) < ε := by
    dsimp only [ε]
    rw [sub_pos, div_lt_one (by positivity : (0 : ℚ) < 134 * p_q)]
    have hlt : ((1000 * lam : ℕ) : ℚ) < ((134 * ringChar C : ℕ) : ℚ) := Nat.cast_lt.mpr heps_pos
    push_cast at hlt; exact hlt
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]
    have hnn : (0 : ℚ) ≤ (1000 * (lam : ℚ)) / (134 * p_q) := by positivity
    linarith
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
  have hRA_nn : 0 ≤ inter S (differentDiv S) (poleDivX S) := by
    rw [inter_comm]
    conv_rhs => rw [← Finsupp.sum_single (differentDiv S)]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun W _ => ?_
    rw [show Finsupp.single W (differentDiv S W) = (differentDiv S W) • Finsupp.single W 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, smul_eq_mul]
    refine mul_nonneg (div_nonneg_apply (differentDiv_nonneg S) W) ?_
    rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
  have hRA_nn_q : (0 : ℚ) ≤ (inter S (differentDiv S) (poleDivX S) : ℚ) := by exact_mod_cast hRA_nn
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S (differentDiv S) (poleDivX S) : ℚ) ≤ 2 * (a : ℚ) := by
    exact_mod_cast hmiss

  by_cases hI0 : I.card = 0
  · push_cast; rw [hI0, Nat.cast_zero, zero_add]
    have hcm_le_a : (c_missing : ℚ) ≤ (a : ℚ) := by linarith
    have h1_le : (1 : ℚ) ≤ 4 * (1 + ε) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε_pos)]; nlinarith
    calc (c_missing : ℚ) ≤ 1 * (a : ℚ) := by linarith
      _ ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := mul_le_mul_of_nonneg_right h1_le ha_nn
  have hN_pos : (0 : ℚ) < (I.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let D_S := mobileDiv S S_fin hne
  let d : ℚ := (inter S A B : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  let N : ℚ := (I.card : ℚ)
  let x : ℚ := (inter S R B : ℚ) / d
  let y : ℚ := (b_0 : ℚ) / d
  have hx_gt : 134 * p_q / 500 < x := by
    dsimp only [x]
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    have hlt : 134 * p_q * d < 500 * (inter S R B : ℚ) := by
      dsimp only [p_q, d, A, B, R]
      have hcast : ((134 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) : ℤ) : ℚ) <
          ((500 * inter S (differentDiv S) (poleDivZ S) : ℤ) : ℚ) := Int.cast_lt.mpr hlarge.2
      push_cast at hcast; exact hcast
    linarith
  have hx_pos : (0 : ℚ) < x := lt_trans (by positivity) hx_gt
  have h2y_ge_x : x ≤ 2 * y := by
    dsimp only [x, y]
    rw [show 2 * ((b_0 : ℚ) / d) = (2 * (b_0 : ℚ)) / d by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
  have hy_gt : 134 * p_q / 1000 < y := by linarith
  have hy_pos : (0 : ℚ) < y := lt_trans (by positivity) hy_gt
  have hlam_lt : (lam : ℚ) ≤ (1 - ε) * y := by
    have hlam_eq : (lam : ℚ) = (1 - ε) * (134 * p_q / 1000) := by
      dsimp only [ε]; field_simp [ne_of_gt hp_pos]; ring
    rw [hlam_eq]
    have h1m_nn : 0 ≤ 1 - ε := by linarith
    nlinarith
  have hℓ_pos : ∀ i ∈ I, (1 : ℚ) ≤ (inter S R (Finsupp.single (C_i i) 1) : ℚ) := fun i hi => by
    have hpos : (1 : ℤ) ≤ inter S R (Finsupp.single (C_i i) 1) :=
      ratLiftGraph_ell_pos_of_G_pos hnoX hnoZ hAA hBB (TameJung7000.inter_poleDivX_poleDivZ S hnoX)
        hnef hG_pos (hG i hi)
    exact_mod_cast hpos
  let U : ℚ := ∑ i ∈ I, (inter S R (Finsupp.single (C_i i) 1) : ℚ)
  have hU_ge_N : N ≤ U := by
    calc N = ∑ _ ∈ I, (1 : ℚ) := by simp [N]
      _ ≤ U := Finset.sum_le_sum hℓ_pos
  have hU_pos : (0 : ℚ) < U := lt_of_lt_of_le hN_pos hU_ge_N
  have hU_ne0 : U ≠ 0 := ne_of_gt hU_pos

  obtain ⟨B_0_nat, hB0_le_DS2, hsum_DS_le⟩ :=
    resolve_basepoints_mobile_system_scaled hnoX hnoZ S_fin hne h0 I z C_i hz_inj hG lam hpoly
  let B0 : ℚ := (B_0_nat : ℚ)
  have hB0_nn : (0 : ℚ) ≤ B0 := Nat.cast_nonneg B_0_nat
  have hB0_le_DS2_q : B0 ≤ (inter S D_S D_S : ℚ) := by
    dsimp only [B0, D_S]; exact_mod_cast hB0_le_DS2
  have hDA_q : (inter S D_S A : ℚ) ≤ (a : ℚ) := by exact_mod_cast hDA
  have hDS2_le_2ay : (inter S D_S D_S : ℚ) ≤ 2 * (a : ℚ) * y := by
    have h := P2CechHodge7000.inter_self_le_two_mul_AB_div S A B D_S hAA hBB hAB
    rw [hDB] at h
    dsimp only [y, d]
    have h2 : 2 * (inter S D_S A : ℚ) * ((b_0 : ℚ) / (inter S A B : ℚ)) ≤
        2 * (a : ℚ) * ((b_0 : ℚ) / (inter S A B : ℚ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg b_0) (le_of_lt hd_pos))
    have hcast : (inter S D_S D_S : ℚ) ≤ 2 * (inter S D_S A : ℚ) * ((b_0 : ℚ) / (inter S A B : ℚ)) := by
      push_cast at h ⊢; rw [← mul_div_assoc]; exact h
    exact le_trans hcast h2
  have hB0_le_2ay : B0 ≤ 2 * (a : ℚ) * y := le_trans hB0_le_DS2_q hDS2_le_2ay
  have hRR_nn : (0 : ℚ) ≤ (inter S R R : ℚ) := by
    have h := (horiz_different_self_inter_bounds hnef).1
    exact_mod_cast h

  have hHodge1 : (U - N * x) ^ 2 ≤ 2 * (inter S R A : ℚ) * x * U := by
    let w1 : ℚ := (U - N * x) / U
    have hH := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB R I z C_i hz_inj hG (fun _ => w1)
    have hsum1 : ∑ i ∈ I, w1 * ((inter S R (Finsupp.single (C_i i) 1) : ℚ) - x) = w1 * (U - N * x) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ I, w1 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) = w1 ^ 2 * U := by
      rw [← Finset.mul_sum]
    change (inter S R R : ℚ) - 2 * (inter S R A : ℚ) * x +
        2 * ∑ i ∈ I, w1 * ((inter S R (Finsupp.single (C_i i) 1) : ℚ) - x) -
        ∑ i ∈ I, w1 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 at hH
    rw [hsum1, hsum2] at hH
    have hcomb : 2 * (w1 * (U - N * x)) - w1 ^ 2 * U = (U - N * x) ^ 2 / U := by
      dsimp only [w1]; field_simp [hU_ne0]; ring
    have hdiv_le : (U - N * x) ^ 2 / U ≤ 2 * (inter S R A : ℚ) * x := by linarith
    rwa [div_le_iff₀ hU_pos] at hdiv_le

  let S_DC : ℚ := ∑ i ∈ I, (inter S D_S (Finsupp.single (C_i i) 1) : ℚ)
  have hHodge2 : (N * y - S_DC) ^ 2 ≤ (2 * (a : ℚ) * y - B0) * U := by
    let w2 : ℚ := (S_DC - N * y) / U
    have hH := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB D_S I z C_i hz_inj hG (fun _ => w2)
    have hDB_q : (inter S D_S B : ℚ) / d = y := by rw [hDB]; rfl
    have hsum1 : ∑ i ∈ I, w2 * ((inter S D_S (Finsupp.single (C_i i) 1) : ℚ) - y) = w2 * (S_DC - N * y) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ I, w2 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) = w2 ^ 2 * U := by
      rw [← Finset.mul_sum]
    change (inter S D_S D_S : ℚ) - 2 * (inter S D_S A : ℚ) * ((inter S D_S B : ℚ) / d) +
        2 * ∑ i ∈ I, w2 * ((inter S D_S (Finsupp.single (C_i i) 1) : ℚ) - (inter S D_S B : ℚ) / d) -
        ∑ i ∈ I, w2 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 at hH
    rw [hDB_q, hsum1, hsum2] at hH
    have hcomb : 2 * (w2 * (S_DC - N * y)) - w2 ^ 2 * U = (N * y - S_DC) ^ 2 / U := by
      dsimp only [w2]; field_simp [hU_ne0]; ring
    have h2DA_le : 2 * (inter S D_S A : ℚ) * y ≤ 2 * (a : ℚ) * y :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hy_pos)
    have hdiv_le : (N * y - S_DC) ^ 2 / U ≤ 2 * (a : ℚ) * y - B0 := by linarith
    rwa [div_le_iff₀ hU_pos] at hdiv_le
  have hS_DC_le : S_DC ≤ N * (lam : ℚ) + B0 := by
    dsimp only [S_DC, N, B0, D_S]
    have hcast : ((∑ i ∈ I, inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1) : ℤ) : ℚ) ≤
        (((I.card : ℤ) * (lam : ℤ) + (B_0_nat : ℤ) : ℤ) : ℚ) := Int.cast_le.mpr hsum_DS_le
    push_cast at hcast; exact hcast
  push_cast
  exact case2_rational_elimination_mode1 N (a : ℚ) (inter S R A : ℚ) (c_missing : ℚ) x y ε U B0 S_DC (lam : ℚ)
    hN_pos ha_nn hRA_nn_q hcm_nn hmiss_q hx_pos hy_pos h2y_ge_x hε_pos hε_le_one hU_pos
    hB0_nn hB0_le_2ay hlam_lt hS_DC_le hHodge1 hHodge2
end Case2LargeDifferent
section UnifiedCoreMode1
theorem core_mode1_surface_bound {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hp_pos : 0 < ringChar C)
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (mobileDiv S S_fin hne) (poleDivX S) ≤ (a : ℤ))
    (hDB : inter S (mobileDiv S S_fin hne) (poleDivZ S) = (b_0 : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 1000 * lam < 134 * ringChar C)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q)))
    (c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (134 * (ringChar C : ℚ))
    ((I.card + c_missing : ℕ) : ℚ) ≤ max (100 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  by_cases hsmall : 500 * inter S (differentDiv S) (poleDivZ S) ≤
      134 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S)
  · have h1 := core_mode1_case1_small_different hnoX hnoZ htame hnef hAA hBB hAB hG_pos
      (Or.inr hsmall) I z C_i hz_inj hG a c_missing hmiss
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
  · push Not at hsmall
    have h2 := core_mode1_case2_large_different hnoX hnoZ hnef hAA hBB hAB hG_pos
      ⟨hp_pos, hsmall⟩ S_fin hne h0 a b_0 hDA hDB hG_le lam heps_pos I z C_i hz_inj hG
      hpoly c_missing hmiss
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)
end UnifiedCoreMode1
end
end CoreMode1Hodge7014.Balanced
end
