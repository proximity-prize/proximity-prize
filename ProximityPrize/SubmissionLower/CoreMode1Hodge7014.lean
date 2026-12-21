import ProximityPrize.SubmissionLower.P2CechHodge7000
import ProximityPrize.SubmissionLower.BranchContact7000
import ProximityPrize.SubmissionLower.MobileSystem7000
import ProximityPrize.SubmissionLower.CoreMode0Hodge7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Core Mode 1 Surface Hodge-Index Bounds (`CoreMode1Hodge7014.lean`)

This module upgrades `CoreMode0Hodge7000.lean` to the sharp Mode 1 contact bound
(`S = 89/20`, `ALPHA = 69/20`, `CUTOFF = 129/500`, `κ = max(89/10, 4(1 + ε)/ε²)` with
`ε = 1 - 1000 * lam / (129 * p)`), using 100% pure rational `ℚ` algebra (zero `Real.sqrt`!)
and supporting general nonempty mobile linear systems with common polynomial scaling `g_i : C[X]`:

1. **Exact arithmetic controls (`mode1_alpha_quad`, `mode1_cutoff_quad`, `mode1_exc_control`)**:
   formalize `α² - 2α - 5 = 1/400`, `s(y - 1)² - 2y = 13049/332820` (`y = 250/129`), and
   `(α t + max 0 (1 - t) - x)² ≥ 2 t x` for `t ≥ 1/2`, `0 ≤ x ≤ s c`.
2. **`core_mode1_case1_small_different`**: when `ringChar C = 0 ∨ 500 * G ≤ 129 * ringChar C * d`,
   uses `L_div = 69 • R + 20 • D` (`20 * ((69/20) R + D)`) and a single `{A, B}^⊥` Hodge
   projection with weights `-20` on `I_0` and `(L_div · C_i - x_1) / ℓ_i` on `I_exc` to prove
   `((I.card + c_missing : ℕ) : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ)`.
3. **General mobile divisor `mobileDiv` & scaled basepoint resolution
   (`resolve_basepoints_mobile_system_scaled`)**:
   supports ANY nonempty `S_fin : Finset K` (`∀ m ∈ S_fin, m ≠ 0`, not requiring `1 ∈ S_fin`)
   with divisor `mobileDiv S S_fin hne W = sup_{m ∈ S_fin} (-S.ordVal W m)` (allowing negative
   coefficients at common zeros, linearly equivalent to `poleDivMobile` of `S_fin / m₀`) and
   scaled polynomial restriction `res(m) = aeval (res X) (g_i * q_m)` (`deg q_m ≤ lam`, with some
   `m_* ∈ S_fin` having `res(m_*) ≠ 0` along `C_i`).
4. **`core_mode1_case2_large_different`**: when `0 < ringChar C ∧ 129 * ringChar C * d < 500 * G`,
   retains `H_q = (R · A) / (2 a) ∈ [0, 1]` and `c_missing ≤ a (1 - H_q)` in pure-`ℚ` elimination
   to prove `((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`.
5. **`core_mode1_surface_bound`**: unified Mode 1 surface counting theorem proving
   `((I.card + c_missing : ℕ) : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`.
-/

namespace CoreMode1Hodge7014

open SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000 SurfaceCanonical7000
open CurveFiberDeg7000 TameJung7000 P2CechHodge7000
open BranchContactCore7000 BranchContactHoriz7000 BranchContact7000 MobileSystem7000
open CoreMode0Hodge7000 LocalSurface2D7000 IsLocalRing
open scoped BigOperators Classical Polynomial

noncomputable section

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
  [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

/-! ## Section 1: Exact Mode 1 Arithmetic Controls & Case 1 (`500 * G ≤ 129 * p * d`) -/

section Case1SmallDifferent

lemma mode1_alpha_quad : (69 / 20 : ℚ) ^ 2 - 2 * (69 / 20 : ℚ) - 5 = 1 / 400 := by norm_num

lemma mode1_cutoff_quad :
    (89 / 20 : ℚ) * ((250 / 129 : ℚ) - 1) ^ 2 - 2 * (250 / 129 : ℚ) = 13049 / 332820 := by
  norm_num

/-- Exact pure-`ℚ` Mode 1 exceptional-shift control:
for `α = 69/20`, `s = 89/20`, `c = 129/500`, every `t ≥ 1/2` and `0 ≤ x ≤ s * c` satisfy
`2 * t * x ≤ (α * t + max 0 (1 - t) - x) ^ 2`. -/
lemma mode1_exc_control (t x : ℚ) (ht : 1 / 2 ≤ t) (hx0 : 0 ≤ x)
    (hx : x ≤ (89 / 20 : ℚ) * (129 / 500 : ℚ)) :
    2 * t * x ≤ ((69 / 20 : ℚ) * t + max 0 (1 - t) - x) ^ 2 := by
  let c1 : ℚ := (89 / 20 : ℚ) * (129 / 500 : ℚ)
  have hx_c1 : x ≤ c1 := hx
  by_cases ht1 : t ≤ 1
  · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t)]
    have hid : ((69 / 20 : ℚ) * t + (1 - t) - x) ^ 2 - 2 * t * x =
        (t - 1 / 2) * ((49 / 20 : ℚ) ^ 2 * t - 2 * (1 - x) ^ 2) +
        2 * t * ((89 / 40 - x) ^ 2 - x) := by ring
    have h1 : 0 ≤ (49 / 20 : ℚ) ^ 2 * t - 2 * (1 - x) ^ 2 := by
      have hB : (1 - x) ^ 2 ≤ 1 := by
        have hlo : -1 ≤ 1 - x := by dsimp only [c1] at hx_c1; linarith
        have hhi : 1 - x ≤ 1 := by linarith
        nlinarith
      nlinarith
    have h2 : 0 ≤ (89 / 40 - x) ^ 2 - x := by
      have hg : (89 / 40 - x) ^ 2 - x =
          ((89 / 40 - c1) ^ 2 - c1) + (c1 - x) * (109 / 20 - x - c1) := by ring
      have hc0 : (0 : ℚ) ≤ (89 / 40 - c1) ^ 2 - c1 := by dsimp only [c1]; norm_num
      have hlin : (0 : ℚ) ≤ 109 / 20 - x - c1 := by dsimp only [c1] at hx_c1 ⊢; linarith
      rw [hg]; nlinarith
    have hdiff : 0 ≤ ((69 / 20 : ℚ) * t + (1 - t) - x) ^ 2 - 2 * t * x := by
      rw [hid]; nlinarith
    linarith
  · push Not at ht1
    rw [max_eq_left (by linarith : 1 - t ≤ 0)]
    have hid : ((69 / 20 : ℚ) * t + 0 - x) ^ 2 - 2 * t * x =
        (t - 1) * ((69 / 20 : ℚ) ^ 2 * t - x ^ 2) +
        t * ((69 / 20 - x) ^ 2 - 2 * x) := by ring
    have h1 : 0 ≤ (69 / 20 : ℚ) ^ 2 * t - x ^ 2 := by
      have hx2 : x ^ 2 ≤ c1 ^ 2 := by nlinarith
      have hc2 : c1 ^ 2 ≤ (69 / 20 : ℚ) ^ 2 := by dsimp only [c1]; norm_num
      nlinarith
    have h2 : 0 ≤ (69 / 20 - x) ^ 2 - 2 * x := by
      have hg : (69 / 20 - x) ^ 2 - 2 * x =
          ((69 / 20 - c1) ^ 2 - 2 * c1) + (c1 - x) * (89 / 10 - x - c1) := by ring
      have hc0 : (0 : ℚ) ≤ (69 / 20 - c1) ^ 2 - 2 * c1 := by dsimp only [c1]; norm_num
      have hlin : (0 : ℚ) ≤ 89 / 10 - x - c1 := by dsimp only [c1] at hx_c1 ⊢; linarith
      rw [hg]; nlinarith
    have hdiff : 0 ≤ ((69 / 20 : ℚ) * t + 0 - x) ^ 2 - 2 * t * x := by
      rw [hid]; nlinarith
    linarith

/-- **Core Mode 1, Case 1 (`ringChar C = 0 ∨ 500 * G ≤ 129 * ringChar C * d`)**:
Using `L_div = 69 • R + 20 • D` (`20 * ((69/20) R + D)`), horizontal + vertical contact bounds on
non-exceptional shifts, direct Mode 1 quadratic domination on exceptional shifts via
`mode1_exc_control`, and a single `{A, B}^⊥` Hodge projection, proves
`((I.card + c_missing : ℕ) : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ)`! -/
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
        129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (a c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    ((I.card + c_missing : ℕ) : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ) := by
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  let L_div : S.Div := (69 : ℤ) • R + (20 : ℤ) • D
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
  have hLA_le : inter S L_div A ≤ 89 * inter S R A - 20 * inter S E A := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_pos : 0 < inter S L_div B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_le : inter S L_div B ≤ 89 * inter S R B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  let x : ℚ := (inter S L_div B : ℚ) / d
  have hx_pos : (0 : ℚ) < x := div_pos (Int.cast_pos.mpr hLB_pos) hd_pos
  -- Split `I = I_ram ∪ I_unr`, then `I_unr = I_0 ∪ I_exc`:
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
  -- Step 1: Bound `U_0 = ∑ i ∈ I_0, R · C_i` and `U_D0 = ∑ i ∈ I_0, D · C_i` via horizontal + vertical contact!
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
  -- Combine into `0 ≤ L_div² - 40 U_L - 400 U_0` (matching `α² - 2α - 5 = 1/400 > 0`):
  have hL_quad : 0 ≤ (inter S L_div L_div : ℚ) -
      40 * ∑ i ∈ I_0, (inter S L_div (Finsupp.single (C_i i) 1) : ℚ) -
      400 * ∑ i ∈ I_0, (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    have hL2 : inter S L_div L_div = 4761 * inter S R R + 2760 * inter S R D + 400 * inter S D D := by
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        inter_comm S D R]; ring
    have hUL : ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) =
        69 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) +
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
  -- Step 2: On `I_exc`, every `i ∈ I_exc` has `ℓ_i > 0` and `(L_div · C_i - x)² / ℓ_i ≥ 40 x`!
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
    have h500G_le : 500 * inter S R B ≤ 129 * (ringChar C : ℤ) * inter S A B :=
      hsmall.resolve_left hp_ne0
    have hx_le : x ≤ 89 * 129 * (ringChar C : ℚ) / 500 := by
      dsimp only [x]
      rw [div_le_iff₀ hd_pos]
      have h1 : (inter S L_div B : ℚ) ≤ 89 * (inter S R B : ℚ) := by exact_mod_cast hLB_le
      have h2 : 500 * (inter S R B : ℚ) ≤ 129 * (ringChar C : ℚ) * d := by
        dsimp only [d]; exact_mod_cast h500G_le
      nlinarith
    -- Since `i ∈ I_unr`, `R C_i = 0`, so `0 ≤ D · C_i ≤ R · C_i`!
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
        69 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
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
    -- Apply `mode1_exc_control` to `t = ℓ / p_q ≥ 1/2` and `X = x / (20 * p_q) ∈ (0, s * c]`:
    let t_q : ℚ := ℓ / p_q
    let X_q : ℚ := x / (20 * p_q)
    have ht_ge : 1 / 2 ≤ t_q := by
      dsimp only [t_q]; rw [le_div_iff₀ hp_pos_q]; linarith
    have hX_nn : 0 ≤ X_q := by dsimp only [X_q]; positivity
    have hX_le : X_q ≤ (89 / 20 : ℚ) * (129 / 500 : ℚ) := by
      dsimp only [X_q]
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < 20 * p_q)]
      linarith
    have hctrl := mode1_exc_control t_q X_q ht_ge hX_nn hX_le
    have hbase_nn : 0 ≤ (69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q := by
      by_cases ht1 : t_q ≤ 1
      · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t_q)]; linarith
      · rw [max_eq_left (by linarith : 1 - t_q ≤ 0)]; linarith
    have hbase_le : 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ≤
        69 * ℓ + 20 * δ - x := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      have hmax_le : p_q * max 0 (1 - t_q) ≤ δ := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hp_pos_q), mul_zero]
        refine max_le hδ_nn ?_
        have h1 : p_q * (1 - t_q) = p_q - ℓ := by dsimp only [t_q]; field_simp [hp_ne]
        linarith
      have heq : 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) =
          69 * ℓ + 20 * (p_q * max 0 (1 - t_q)) - x := by
        dsimp only [t_q, X_q]; field_simp [hp_ne]
      linarith
    have hsq_le : (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 ≤
        (69 * ℓ + 20 * δ - x) ^ 2 := by
      have h0 : 0 ≤ 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) :=
        mul_nonneg (by positivity) hbase_nn
      nlinarith
    have hmul_eq : (20 * p_q) ^ 2 * (2 * t_q * X_q) = 40 * x * ℓ := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      dsimp only [t_q, X_q]; field_simp [hp_ne]; ring
    have hmul_le : (20 * p_q) ^ 2 * (2 * t_q * X_q) ≤
        (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 := by
      calc (20 * p_q) ^ 2 * (2 * t_q * X_q)
          ≤ (20 * p_q) ^ 2 * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ^ 2 :=
            mul_le_mul_of_nonneg_left hctrl (sq_nonneg _)
        _ = (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 :=
            (mul_pow _ _ 2).symm
    linarith
  -- Step 3: Single Hodge projection on `I_unr` with weights `-20` on `I_0` and `(L_div · C_i - x) / ℓ_i` on `I_exc`!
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
  -- Step 4: Combine `20 I_unr ≤ 89 H - 20 H_v`, `20 I_ram ≤ 20 H_v`, and `2 c_missing + H ≤ 2 a` -> `(89/10) a`!
  have hLA_le_q : (inter S L_div A : ℚ) ≤ 89 * (inter S R A : ℚ) - 20 * (inter S E A : ℚ) := by
    exact_mod_cast hLA_le
  have hram_le_q : (I_ram.card : ℚ) ≤ (inter S E A : ℚ) := by exact_mod_cast hram_le
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by exact_mod_cast hmiss
  have hI_card_q : (I.card : ℚ) = (I_ram.card : ℚ) + (I_unr.card : ℚ) := by exact_mod_cast hI_card
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
  push_cast; linarith

end Case1SmallDifferent

/-! ## Section 2: General Mobile Divisors & Scaled Polynomial Basepoint Resolution -/

section ScaledMobileSystem

/-- General mobile divisor `mobileDiv S S_fin hne` of any finite nonempty set `S_fin ⊆ K`:
`W ↦ sup_{m ∈ S_fin} (-S.ordVal W m)`. Allows negative coefficients at common zeros and agrees
with `poleDivMobile S S_fin ⟨1, h1⟩` whenever `1 ∈ S_fin`. -/
def mobileDiv (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty) : S.Div :=
  Finsupp.onFinset (S_fin.biUnion fun m => (S.principalDiv m).support)
    (fun W => S_fin.sup' hne fun m => -S.ordVal W m)
    (fun W hW => by
      by_contra hnot
      apply hW
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m hm
        have hm_not : W ∉ (S.principalDiv m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : S.principalDiv m W = 0 := Finsupp.notMem_support_iff.mp hm_not
        by_cases hm0 : m = 0
        · subst hm0
          have : S.ordVal W 0 = 0 := by
            unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd; simp
          rw [this, neg_zero]
        · rw [S.principalDiv_apply hm0] at h0
          rw [h0, neg_zero]
      · obtain ⟨m, hm⟩ := hne
        have hm_not : W ∉ (S.principalDiv m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : S.principalDiv m W = 0 := Finsupp.notMem_support_iff.mp hm_not
        have hord0 : -S.ordVal W m = 0 := by
          by_cases hm0 : m = 0
          · subst hm0; unfold SmoothProjSurface.ordVal SurfaceAtlas7000.dvrOrd; simp
          · rw [S.principalDiv_apply hm0] at h0; omega
        rw [← hord0]
        exact Finset.le_sup' (fun m => -S.ordVal W m) hm)

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma mobileDiv_apply (S : SmoothProjSurface C K) (S_fin : Finset K) (hne : S_fin.Nonempty)
    (W : S.toProjModel.PrimeDiv) :
    mobileDiv S S_fin hne W = S_fin.sup' hne fun m => -S.ordVal W m := rfl

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Normalizing a nonempty nonzero `S_fin` by any `m₀ ∈ S_fin` shifts `mobileDiv` by
`S.principalDiv m₀` to a standard `poleDivMobile` containing `1`. -/
lemma mobileDiv_add_principalDiv (S : SmoothProjSurface C K) (S_fin : Finset K)
    (h0 : ∀ m ∈ S_fin, m ≠ 0) {m₀ : K} (hm₀ : m₀ ∈ S_fin) :
    let S_norm : Finset K := S_fin.image (· / m₀)
    have h1 : (1 : K) ∈ S_norm :=
      Finset.mem_image.mpr ⟨m₀, hm₀, div_self (h0 m₀ hm₀)⟩
    mobileDiv S S_fin ⟨m₀, hm₀⟩ + S.principalDiv m₀ = poleDivMobile S S_norm ⟨1, h1⟩ := by
  dsimp only
  have hm₀_ne : m₀ ≠ 0 := h0 m₀ hm₀
  have h1 : (1 : K) ∈ S_fin.image (· / m₀) :=
    Finset.mem_image.mpr ⟨m₀, hm₀, div_self hm₀_ne⟩
  ext W
  rw [Finsupp.add_apply, mobileDiv_apply S S_fin ⟨m₀, hm₀⟩ W, S.principalDiv_apply hm₀_ne,
    poleDivMobile_apply S (S_fin.image (· / m₀)) ⟨1, h1⟩ W]
  have hord_div : ∀ m ∈ S_fin, -S.ordVal W (m / m₀) = -S.ordVal W m + S.ordVal W m₀ := fun m hm => by
    unfold SmoothProjSurface.ordVal
    rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 (h0 m hm) (inv_ne_zero hm₀_ne),
      SurfaceAtlas7000.dvrOrd_inv W.1 m₀]; ring
  apply le_antisymm
  · rw [← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun m hm => ?_
    have hmem : m / m₀ ∈ S_fin.image (· / m₀) := Finset.mem_image_of_mem _ hm
    have hle := Finset.le_sup' (f := fun u => max 0 (-S.ordVal W u)) hmem
    have hmax := le_max_right (0 : ℤ) (-S.ordVal W (m / m₀))
    have hd := hord_div m hm
    omega
  · refine Finset.sup'_le _ _ fun u hu => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    rw [hord_div m hm]
    refine max_le ?_ ?_
    · have hle := Finset.le_sup' (f := fun x => -S.ordVal W x) hm₀
      omega
    · have hle := Finset.le_sup' (f := fun x => -S.ordVal W x) hm
      omega

omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
lemma mobileDiv_eq_poleDivMobile_of_one_mem (S : SmoothProjSurface C K) (S_fin : Finset K)
    (h1 : (1 : K) ∈ S_fin) :
    mobileDiv S S_fin ⟨1, h1⟩ = poleDivMobile S S_fin ⟨1, h1⟩ := by
  ext W
  rw [mobileDiv_apply S S_fin ⟨1, h1⟩ W, poleDivMobile_apply S S_fin ⟨1, h1⟩ W]
  have hord1 : -S.ordVal W 1 = 0 := by
    rw [show S.ordVal W 1 = 0 from SurfaceAtlas7000.dvrOrd_one W.1, neg_zero]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun m hm => ?_
    exact le_trans (le_max_right 0 _) (Finset.le_sup' (fun x => max 0 (-S.ordVal W x)) hm)
  · refine Finset.sup'_le _ _ fun m hm => ?_
    refine max_le ?_ (Finset.le_sup' (fun x => -S.ordVal W x) hm)
    rw [← hord1]; exact Finset.le_sup' (fun x => -S.ordVal W x) h1

/-- General 1D curve mobile divisor `v ↦ sup_{m ∈ S_fin} (-Place.ord F L v m)` (allowing
negative coefficients at common zeros). -/
def mobileDivCurve (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) : CurveRR7000.Divisor F L :=
  Finsupp.onFinset (S_fin.biUnion fun m => (CurveRR7000.principalDiv F L m).support)
    (fun v => S_fin.sup' hne fun m => -CurveRR7000.Place.ord F L v m)
    (fun v hv => by
      by_contra hnot
      apply hv
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro m hm
        have hm_not : v ∉ (CurveRR7000.principalDiv F L m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : CurveRR7000.principalDiv F L m v = 0 := Finsupp.notMem_support_iff.mp hm_not
        by_cases hm0 : m = 0
        · subst hm0; simp [CurveRR7000.Place.ord]
        · rw [CurveRR7000.principalDiv_apply F L hm0] at h0; rw [h0, neg_zero]
      · obtain ⟨m, hm⟩ := hne
        have hm_not : v ∉ (CurveRR7000.principalDiv F L m).support := fun hmem =>
          hnot (Finset.mem_biUnion.mpr ⟨m, hm, hmem⟩)
        have h0 : CurveRR7000.principalDiv F L m v = 0 := Finsupp.notMem_support_iff.mp hm_not
        have hord0 : -CurveRR7000.Place.ord F L v m = 0 := by
          by_cases hm0 : m = 0
          · subst hm0; simp [CurveRR7000.Place.ord]
          · rw [CurveRR7000.principalDiv_apply F L hm0] at h0; omega
        rw [← hord0]
        exact Finset.le_sup' (fun m => -CurveRR7000.Place.ord F L v m) hm)

lemma mobileDivCurve_apply (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) (v : CurveRR7000.Place F L) :
    mobileDivCurve F L S_fin hne v =
      S_fin.sup' hne fun m => -CurveRR7000.Place.ord F L v m := rfl

lemma mem_rrSpace_mobileDivCurve (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L] [IsScalarTower F F[X] L]
    [Algebra (CurveRR7000.InftyRing F) L]
    [IsScalarTower (CurveRR7000.InftyRing F) (RatFunc F) L]
    [IsScalarTower F (CurveRR7000.InftyRing F) L]
    [FiniteDimensional (RatFunc F) L] [Algebra.IsSeparable (RatFunc F) L]
    (S_fin : Finset L) (hne : S_fin.Nonempty) {m : L} (hm : m ∈ S_fin) :
    m ∈ CurveRR7000.rrSpace F L (mobileDivCurve F L S_fin hne) := fun v => by
  by_cases hm0 : m = 0
  · rw [hm0, map_zero]; exact bot_le
  · rw [CurveRR7000.Place.val_le_exp_iff F L v hm0, mobileDivCurve_apply]
    have hle := Finset.le_sup' (f := fun z => -CurveRR7000.Place.ord F L v z) hm
    omega

/-- **Exact `X`-Fiber Mobile Degree (`mobileDiv S S_fin hne · A = deg_{FiberX} (mobileDivCurve ...)`)**. -/
theorem mobileDiv_inter_poleDivX (S : SmoothProjSurface C K)
    (hnoX : NoBasePt S (Xk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) :
    inter S (mobileDiv S S_fin hne) (poleDivX S) =
      CurveRR7000.Divisor.deg (RatFunc C) (FiberX C K)
        (mobileDivCurve (RatFunc C) (FiberX C K)
          (S_fin.image (toFX C K)) (hne.image (toFX C K))) := by
  refine TameJung7000.inter_div_poleDivX_eq_curve_deg S hnoX _ _ fun D hD => ?_
  rw [mobileDiv_apply, mobileDivCurve_apply, Finset.sup'_image]
  refine Finset.sup'_congr hne rfl fun m _ => ?_
  rw [Function.comp_apply, horizPrimeDivEquivPlace_ord S hnoX ⟨D, hD⟩ m]

/-- **Exact `z`-Fiber Mobile Degree (`mobileDiv S S_fin hne · B = deg_{FiberZ} (mobileDivCurve ...)`)**. -/
theorem mobileDiv_inter_poleDivZ (S : SmoothProjSurface C K)
    (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) :
    let S_fin_sw : Finset (SwapK C K) := S_fin
    inter S (mobileDiv S S_fin hne) (poleDivZ S) =
      CurveRR7000.Divisor.deg (RatFunc C) (FiberZ C K)
        (mobileDivCurve (RatFunc C) (FiberZ C K)
          (S_fin_sw.image (toFX C (SwapK C K))) (hne.image (toFX C (SwapK C K)))) := by
  dsimp only
  have hnoX_sw : NoBasePt (SwapK.toSwap S) (Xk C (SwapK C K)) := fun P => by
    change algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C) ∈ P.1 ∨
      (algebraMap (K0Field C) (SwapK C K) (K0Field.X0 C))⁻¹ ∈ P.1
    rw [SwapK.algebraMap_X0 C K]
    exact hnoZ P
  have h := mobileDiv_inter_poleDivX (C := C) (K := SwapK C K) (SwapK.toSwap S) hnoX_sw S_fin hne
  have hpx : poleDivX (SwapK.toSwap S) = poleDivZ S := SwapK.poleDivX_eq C K S
  rw [hpx] at h
  exact h

omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- On a closed point `Q` with `Xk⁻¹ ∈ maximalIdeal Q.1`, the reversed polynomial
`(Xk⁻¹)^d * q(Xk)` (`d = q.natDegree`, `q ≠ 0`) is a unit in `Q.1`! -/
private lemma isUnit_poly_rev_at_infty {R : Subalgebra C K} [IsLocalRing R]
    {x : K} (hx0 : x ≠ 0) (hxinv : x⁻¹ ∈ R)
    (hxinv_m : (⟨x⁻¹, hxinv⟩ : R) ∈ maximalIdeal R)
    {q : C[X]} (hq : q ≠ 0) :
    IsUnit (⟨(x⁻¹) ^ q.natDegree * Polynomial.aeval x q,
      poly_rev_mem_of_inv_mem hx0 hxinv q q.natDegree le_rfl⟩ : R) := by
  let d := q.natDegree
  let rev : R := ⟨(x⁻¹) ^ d * Polynomial.aeval x q,
    poly_rev_mem_of_inv_mem hx0 hxinv q d le_rfl⟩
  let xinvR : R := ⟨x⁻¹, hxinv⟩
  have hsum_eq : rev = algebraMap C R q.leadingCoeff +
      ∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k) := by
    apply Subtype.ext
    change (x⁻¹) ^ d * Polynomial.aeval x q =
      algebraMap C K q.leadingCoeff +
      R.val (∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k))
    rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum,
      Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Algebra.smul_def, Polynomial.leadingCoeff]
      calc (x⁻¹) ^ d * (algebraMap C K (q.coeff d) * x ^ d)
          = algebraMap C K (q.coeff d) * ((x⁻¹ * x) ^ d) := by rw [mul_pow]; ring
        _ = algebraMap C K (q.coeff d) := by rw [inv_mul_cancel₀ hx0, one_pow, mul_one]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
      rw [Algebra.smul_def]
      change (x⁻¹) ^ d * (algebraMap C K (q.coeff k) * x ^ k) =
        algebraMap C K (q.coeff k) * (x⁻¹) ^ (d - k)
      calc (x⁻¹) ^ d * (algebraMap C K (q.coeff k) * x ^ k)
          = algebraMap C K (q.coeff k) * ((x⁻¹) ^ d * x ^ k) := by ring
        _ = algebraMap C K (q.coeff k) * (x⁻¹) ^ (d - k) := by
            congr 1
            have hd : d - k + k = d := Nat.sub_add_cancel hkd
            conv_lhs => rw [← hd, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
  have htail_m : (∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k)) ∈
      maximalIdeal R := by
    refine (maximalIdeal R).sum_mem fun k hk => ?_
    have hpos : 0 < d - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
    exact (maximalIdeal R).mul_mem_left _
      ((maximalIdeal R).pow_mem_of_mem hxinv_m (d - k) (by omega))
  have hlc_u : IsUnit (algebraMap C R q.leadingCoeff) :=
    (IsUnit.mk0 q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)).map (algebraMap C R)
  have hrev_not_m : rev ∉ maximalIdeal R := fun hrev_m => by
    have hlc_m : algebraMap C R q.leadingCoeff ∈ maximalIdeal R := by
      have heq : algebraMap C R q.leadingCoeff =
          rev - ∑ k ∈ Finset.range d, algebraMap C R (q.coeff k) * xinvR ^ (d - k) := by
        rw [hsum_eq]; ring
      rw [heq]; exact (maximalIdeal R).sub_mem hrev_m htail_m
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hlc_m hlc_u)
  by_contra hnu
  exact hrev_not_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu)

omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- **Scaled Basepoint-Free Polynomial Restriction Bound**:
On a smooth projective surface `S'` with `NoBasePt S' (Xk C K)`, suppose `S_fin` is a finite set
of nonzero elements containing `m_*`, `S_+ = S_fin.image (· / m_*)`, `(S_+, Dm')` is a
basepoint-free mobile linear system, and `C_i'` is a rational lift graph on which `res(m_*) ≠ 0`
and every `m ∈ S_fin` satisfies `res(m) = aeval (res X) (g * q_m)` with `q_m.natDegree ≤ lam`
(for a common `g : C[X]`). Then `inter S' Dm' (Finsupp.single C_i' 1) ≤ lam`! -/
theorem inter_mobile_ratLiftGraph_le_of_basePtFree_scaled {S' : SmoothProjSurface C K}
    (hnoX : NoBasePt S' (Xk C K))
    {S_fin : Finset K} (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {m_star : K} (hm_star : m_star ∈ S_fin)
    {Dm' : S'.Div}
    (hmob : IsMobileSystem S' (S_fin.image (· / m_star)) Dm')
    (hbpf : IsBasePtFree S' (S_fin.image (· / m_star)) Dm')
    {z_i : C} {C_i' : S'.toProjModel.PrimeDiv}
    (hG : IsRatLiftGraph S' z_i C_i')
    (lam : ℕ) (g : C[X])
    (hstar_ne : ∃ hmC : m_star ∈ C_i'.1, IsLocalRing.residue C_i'.1 ⟨m_star, hmC⟩ ≠ 0)
    (hpoly : ∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ C_i'.1) (hXC : Xk C K ∈ C_i'.1),
      q.natDegree ≤ lam ∧
      IsLocalRing.residue C_i'.1 ⟨m, hmC⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q)) :
    inter S' Dm' (Finsupp.single C_i' 1) ≤ (lam : ℤ) := by
  let S_plus := S_fin.image (· / m_star)
  have hm_star_ne0 : m_star ≠ 0 := h0 m_star hm_star
  have hD_nn : 0 ≤ Dm' := hmob.nonneg
  obtain ⟨q_star, hm_star_C, hXC_star, hq_star_deg, hq_star_res⟩ := hpoly m_star hm_star
  obtain ⟨hm_star_C', hres_star_ne0'⟩ := hstar_ne
  have hres_star_ne0 : IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ ≠ 0 := hres_star_ne0'
  have hord_star : S'.ordVal C_i' m_star = 0 := by
    have hnn : 0 ≤ S'.ordVal C_i' m_star :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hm_star_ne0).mpr hm_star_C
    by_contra hne0
    have hpos : 0 < S'.ordVal C_i' m_star := by omega
    exact hres_star_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hm_star_ne0).mp hpos).2)
  have hres_aeval : ∀ (hXC : Xk C K ∈ C_i'.1) (p : C[X]),
      IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) p, poly_aeval_mem_of_mem hXC p⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) p := by
    intro hXC p
    induction p using Polynomial.induction_on' with
    | add f₁ f₂ hf₁ hf₂ =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (f₁ + f₂), poly_aeval_mem_of_mem hXC (f₁ + f₂)⟩ : C_i'.1) =
          ⟨Polynomial.aeval (Xk C K) f₁, poly_aeval_mem_of_mem hXC f₁⟩ +
          ⟨Polynomial.aeval (Xk C K) f₂, poly_aeval_mem_of_mem hXC f₂⟩ := Subtype.ext (map_add _ f₁ f₂)
      rw [h1, map_add, map_add, hf₁, hf₂]
    | monomial n c =>
      have h1 : (⟨Polynomial.aeval (Xk C K) (Polynomial.monomial n c),
            poly_aeval_mem_of_mem hXC _⟩ : C_i'.1) =
          algebraMap C C_i'.1 c * ⟨Xk C K, hXC⟩ ^ n := Subtype.ext (by
            change Polynomial.aeval (Xk C K) (Polynomial.monomial n c) =
              algebraMap C K c * (Xk C K) ^ n
            rw [Polynomial.aeval_monomial])
      rw [h1, map_mul, map_pow, Polynomial.aeval_monomial]; rfl
  have hq_star_res_ne0 : Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC_star⟩) q_star ≠ 0 := by
    intro h0_q
    apply hres_star_ne0
    rw [hq_star_res, map_mul, h0_q, mul_zero]
  have hq_star_ne0 : q_star ≠ 0 := fun h0_q => hq_star_res_ne0 (by rw [h0_q, map_zero])
  let d_star : ℕ := q_star.natDegree
  let qK : K := Polynomial.aeval (Xk C K) q_star
  have hqK_in_C : qK ∈ C_i'.1 := poly_aeval_mem_of_mem hXC_star q_star
  have hqK_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ ≠ 0 := by
    rw [hres_aeval hXC_star q_star]; exact hq_star_res_ne0
  have hqK_ne0 : qK ≠ 0 := fun h0_q => hqK_res_ne0 (by
    rw [show (⟨qK, hqK_in_C⟩ : C_i'.1) = 0 from Subtype.ext h0_q, map_zero])
  have hqK_ordC : S'.ordVal C_i' qK = 0 := by
    have hnn : 0 ≤ S'.ordVal C_i' qK :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hqK_ne0).mpr hqK_in_C
    by_contra hne0
    have hpos : 0 < S'.ordVal C_i' qK := by omega
    exact hqK_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hqK_ne0).mp hpos).2)
  -- Step 1: `Dm' C_i' = 0`!
  have hDC_zero : Dm' C_i' = 0 := by
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := hmob.2.2 C_i'
    obtain ⟨m₀, hm₀_mem, rfl⟩ := Finset.mem_image.mp hu₀_mem
    obtain ⟨_, hm₀_C, _, _, _⟩ := hpoly m₀ hm₀_mem
    have hu₀_ne0 : m₀ / m_star ≠ 0 := div_ne_zero (h0 m₀ hm₀_mem) hm_star_ne0
    have hord_m₀ : 0 ≤ S'.ordVal C_i' m₀ :=
      (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 (h0 m₀ hm₀_mem)).mpr hm₀_C
    have hord_u₀ : 0 ≤ S'.ordVal C_i' (m₀ / m_star) := by
      unfold SmoothProjSurface.ordVal
      rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul C_i'.1 (h0 m₀ hm₀_mem) (inv_ne_zero hm_star_ne0),
        SurfaceAtlas7000.dvrOrd_inv C_i'.1 m_star]
      change 0 ≤ S'.ordVal C_i' m₀ + -S'.ordVal C_i' m_star
      omega
    rw [Finsupp.add_apply, S'.principalDiv_apply hu₀_ne0] at hu₀_eq
    have hnn := div_nonneg_apply hD_nn C_i'
    omega
  have hCi_not_supp : C_i' ∉ Dm'.support := Finsupp.notMem_support_iff.mpr hDC_zero
  -- Auxiliary effective divisor `D_q = d_star • A' + div(qK)` controlling finite zeros of `q_star(X)` along `C_i'`!
  let D_q : S'.Div := (d_star : ℤ) • poleDivX S' + S'.principalDiv qK
  have hDq_nn : 0 ≤ D_q := fun W => by
    change (0 : ℤ) ≤ (d_star : ℤ) * poleDivX S' W + S'.principalDiv qK W
    rw [S'.principalDiv_apply hqK_ne0, poleDivX_apply]
    by_cases hXW : Xk C K ∈ W.1
    · have hqW : qK ∈ W.1 := poly_aeval_mem_of_mem hXW q_star
      have hord : 0 ≤ S'.ordVal W qK := (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 hqK_ne0).mpr hqW
      have hmax : 0 ≤ max 0 (-S'.ordVal W (Xk C K)) := le_max_left 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      nlinarith
    · have hXinvW : (Xk C K)⁻¹ ∈ W.1 := by
        have hlt : S'.ordVal W (Xk C K) < 0 := by
          by_contra hge; push Not at hge
          exact hXW ((SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mp hge)
        have hinv_nn : 0 ≤ S'.ordVal W (Xk C K)⁻¹ := by
          unfold SmoothProjSurface.ordVal at hlt ⊢
          rw [SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)]; omega
        exact (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mp hinv_nn
      have hrevW : (Xk C K)⁻¹ ^ d_star * qK ∈ W.1 :=
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvW q_star d_star le_rfl
      have hord_rev : 0 ≤ S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) :=
        (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1
          (mul_ne_zero (pow_ne_zero d_star (inv_ne_zero Xk_ne_zero)) hqK_ne0)).mpr hrevW
      have hord_pow : ∀ n : ℕ, S'.ordVal W ((Xk C K)⁻¹ ^ n) = -(n : ℤ) * S'.ordVal W (Xk C K) := by
        intro n; induction n with
        | zero =>
          rw [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
          exact SurfaceAtlas7000.dvrOrd_one W.1
        | succ k ih =>
          rw [pow_succ]
          unfold SmoothProjSurface.ordVal at ih ⊢
          rw [SurfaceAtlas7000.dvrOrd_mul W.1 (pow_ne_zero k (inv_ne_zero Xk_ne_zero))
            (inv_ne_zero Xk_ne_zero), SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K), ih]
          push_cast; ring
      have hord_exp : S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) =
          -(d_star : ℤ) * S'.ordVal W (Xk C K) + S'.ordVal W qK := by
        have h1 : S'.ordVal W ((Xk C K)⁻¹ ^ d_star * qK) =
            S'.ordVal W ((Xk C K)⁻¹ ^ d_star) + S'.ordVal W qK :=
          SurfaceAtlas7000.dvrOrd_mul W.1 (pow_ne_zero d_star (inv_ne_zero Xk_ne_zero)) hqK_ne0
        rw [h1, hord_pow d_star]
      have hmax : -S'.ordVal W (Xk C K) ≤ max 0 (-S'.ordVal W (Xk C K)) := le_max_right 0 _
      have hds : (0 : ℤ) ≤ (d_star : ℤ) := Nat.cast_nonneg d_star
      dsimp only [Xk] at hord_exp hmax
      nlinarith
  have hAC_not_supp : C_i' ∉ (poleDivX S').support := by
    have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
      rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
        poleDiv_X0_eq S', hG.2]; omega
    push Not at hnv
    have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
    dsimp only [Xk] at hnv h0'
    rw [Finsupp.notMem_support_iff, poleDivX_apply]; omega
  have hDq_C_not_supp : C_i' ∉ D_q.support := by
    rw [Finsupp.notMem_support_iff]
    dsimp only [D_q]
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hAC_not_supp,
      smul_eq_mul, mul_zero, zero_add, S'.principalDiv_apply hqK_ne0, hqK_ordC]
  have hDq_inter : inter S' D_q (Finsupp.single C_i' 1) = (d_star : ℤ) := by
    dsimp only [D_q]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      inter_principalDiv_left S' qK, hG.2, mul_one, add_zero]
  -- Step 2: Expand `Dm' · C_i'` over closed points `Q ∈ pts`!
  have hW_ne_C : ∀ W ∈ Dm'.support, W ≠ C_i' := fun W hW hEq => hCi_not_supp (hEq ▸ hW)
  let pts : Finset S'.toProjModel.ClosedPt :=
    Dm'.support.attach.biUnion fun W => (finite_common_closedPt S' (hW_ne_C W.1 W.2)).toFinset
  have hpts_onC : ∀ Q ∈ pts, Q.onDiv C_i' := fun Q hQ => by
    obtain ⟨W, _, hQW⟩ := Finset.mem_biUnion.mp hQ
    exact ((finite_common_closedPt S' (hW_ne_C W.1 W.2)).mem_toFinset.mp hQW).2
  let localCost : S'.toProjModel.ClosedPt → ℤ := fun Q =>
    ∑ W ∈ Dm'.support, Dm' W * (localInter S' Q W C_i' : ℤ)
  have hinter_eq : inter S' Dm' (Finsupp.single C_i' 1) = ∑ Q ∈ pts, localCost Q := by
    rw [inter_single_one_right, Finsupp.sum]
    have h1 : ∀ W ∈ Dm'.support,
        Dm' W * primeInter S' W C_i' = ∑ Q ∈ pts, Dm' W * (localInter S' Q W C_i' : ℤ) := fun W hW => by
      have hne := hW_ne_C W hW
      rw [primeInter_of_ne S' hne, ← Finset.mul_sum]
      congr 1
      have hsub : (finite_common_closedPt S' hne).toFinset ⊆ pts := fun Q hQ =>
        Finset.mem_biUnion.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, hQ⟩
      rw [primeInterDistinct_eq_sum_of_subset S' hne pts (fun Q hQW hQC =>
        hsub ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  -- Step 3: For each `Q ∈ pts`, bound `localCost Q` at finite points by `D_q` and at `∞` by `lam - d_star`!
  have hcost_bound : ∀ Q ∈ pts,
      (Xk C K ∈ Q.1 → localCost Q ≤ ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ)) ∧
      (Xk C K ∉ Q.1 → localCost Q + (d_star : ℤ) ≤ (lam : ℤ)) := fun Q hQ => by
    have hQC : Q.onDiv C_i' := hpts_onC Q hQ
    obtain ⟨uQ, huQ_mem, huQ_mult0⟩ := hbpf Q
    obtain ⟨mQ, hmQ_mem, rfl⟩ := Finset.mem_image.mp huQ_mem
    have hmQ_ne0 : mQ ≠ 0 := h0 mQ hmQ_mem
    have huQ_ne0 : mQ / m_star ≠ 0 := div_ne_zero hmQ_ne0 hm_star_ne0
    have huQ_zero : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → (Dm' + S'.principalDiv (mQ / m_star)) W = 0 :=
      (divMultAt_eq_zero_iff S' Q (hmob.2.1 (mQ / m_star) huQ_mem).2).mp huQ_mult0
    have hord_inv : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W (mQ / m_star)⁻¹ = Dm' W := fun W hQW => by
      have h0' := huQ_zero W hQW
      rw [Finsupp.add_apply, S'.principalDiv_apply huQ_ne0] at h0'
      have hinv : S'.ordVal W (mQ / m_star)⁻¹ = -S'.ordVal W (mQ / m_star) :=
        SurfaceAtlas7000.dvrOrd_inv W.1 (mQ / m_star)
      omega
    have huQinv_in : (mQ / m_star)⁻¹ ∈ Q.1 := by
      obtain ⟨j, m, hm, hO⟩ := Q.2
      have : m.IsPrime := hm.isPrime
      have hAf : IsFractionRing (S'.toProjModel.affineChart j) K := S'.toProjModel.affineChart_isFractionRing j
      have hleA : S'.toProjModel.affineChart j ≤ Q.1 := hO.symm ▸ fun x hx => le_locSubalgebra _ m hx
      obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := S'.toProjModel.affineChart j) (mQ / m_star)⁻¹
      rw [← hrs]
      by_cases hr0 : r.1 = 0
      · change r.1 / s.1 ∈ Q.1; rw [hr0, zero_div]; exact Q.1.zero_mem
      · have hs0 : s.1 ≠ 0 := fun h0' => nonZeroDivisors.ne_zero hs (Subtype.ext h0')
        have hsn : (⟨s.1, hleA s.2⟩ : Q.1) ≠ 0 := fun h0' => hs0 (congr_arg Subtype.val h0')
        refine div_mem_closedPt_of_ordVal_le S' Q (x := ⟨r.1, hleA r.2⟩) (y := ⟨s.1, hleA s.2⟩) hsn ?_
        intro W hQW
        have hnn : 0 ≤ S'.ordVal W (mQ / m_star)⁻¹ := by rw [hord_inv W hQW]; exact div_nonneg_apply hD_nn W
        rw [← hrs] at hnn
        change 0 ≤ S'.ordVal W (r.1 / s.1) at hnn
        unfold SmoothProjSurface.ordVal at hnn ⊢
        rw [div_eq_mul_inv, SurfaceAtlas7000.dvrOrd_mul W.1 hr0 (inv_ne_zero hs0),
          SurfaceAtlas7000.dvrOrd_inv W.1 s.1] at hnn
        dsimp only; omega
    let uinv : Q.1 := ⟨(mQ / m_star)⁻¹, huQinv_in⟩
    have huinv0 : uinv ≠ 0 := fun h => inv_ne_zero huQ_ne0 (congr_arg Subtype.val h)
    have huinv_ordC : S'.ordVal C_i' uinv.1 = 0 := by rw [hord_inv C_i' hQC, hDC_zero]
    have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W uinv.1 ≠ 0 → W ∈ Dm'.support :=
      fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [← hord_inv W hQW]; exact hne0)
    have hlen_eq : (localInterLength Q.1 uinv (localEq S' Q C_i') : ℤ) = localCost Q := by
      rw [localInterLength_eq_sum_ordVal S' Q C_i' hQC huinv0 huinv_ordC Dm'.support hT]
      refine Finset.sum_congr rfl fun W hW => ?_
      by_cases hQW : Q.onDiv W
      · rw [hord_inv W hQW]
      · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
    obtain ⟨qQ, hmQ_C, hXC, hqQ_deg, hqQ_res⟩ := hpoly mQ hmQ_mem
    have hord_mQ : S'.ordVal C_i' mQ = 0 := by
      have h1 : S'.ordVal C_i' (mQ / m_star)⁻¹ = -(S'.ordVal C_i' mQ - S'.ordVal C_i' m_star) := by
        unfold SmoothProjSurface.ordVal
        rw [SurfaceAtlas7000.dvrOrd_inv C_i'.1 (mQ / m_star), div_eq_mul_inv,
          SurfaceAtlas7000.dvrOrd_mul C_i'.1 hmQ_ne0 (inv_ne_zero hm_star_ne0),
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 m_star]; ring
      have h2 := huinv_ordC
      change S'.ordVal C_i' (mQ / m_star)⁻¹ = 0 at h2
      omega
    have hres_mQ_ne0 : IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ ≠ 0 := fun h0' => by
      have hpos : 0 < S'.ordVal C_i' mQ :=
        (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hmQ_ne0).mpr ⟨hmQ_C, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
      omega
    have hqQ_res_ne0 : Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ ≠ 0 := by
      intro h0'
      apply hres_mQ_ne0
      rw [hqQ_res, map_mul, h0', mul_zero]
    have hres_uinv_mul_mQ : IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
        IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ := by
      have heq : (⟨uinv.1, hQC uinv.2⟩ : C_i'.1) * ⟨mQ, hmQ_C⟩ = ⟨m_star, hm_star_C⟩ := Subtype.ext (by
        change (mQ / m_star)⁻¹ * mQ = m_star
        field_simp [hmQ_ne0, hm_star_ne0])
      rw [← map_mul, heq]
    have hres_qQ_eq : IsLocalRing.residue C_i'.1 ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := hres_aeval hXC qQ
    have hres_qstar_eq : IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ =
        Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := hres_aeval hXC q_star
    have hcop_uinv := coprime_localEq_of_ordVal_zero S' C_i' hQC huinv0 huinv_ordC
    constructor
    · -- Case A: `Xk ∈ Q.1` -> `localCost Q ≤ localInterLength Q.1 qK (localEq S' Q C_i') = D_q-local-cost`!
      intro hXQ
      let qQQ : Q.1 := ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXQ qQ⟩
      let qSQ : Q.1 := ⟨qK, poly_aeval_mem_of_mem hXQ q_star⟩
      have hqQQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ ≠ 0 := by
        have heq : (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ := rfl
        rw [heq, hres_qQ_eq]; exact hqQ_res_ne0
      have hqQQ_ne0_K : qQQ.1 ≠ 0 := fun h0' => hqQQ_res_ne0 (by
        rw [show (⟨qQQ.1, hQC qQQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hqQQ0 : qQQ ≠ 0 := fun h => hqQQ_ne0_K (congr_arg Subtype.val h)
      have hqQQ_ordC : S'.ordVal C_i' qQQ.1 = 0 := by
        have hnn : 0 ≤ S'.ordVal C_i' qQQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hqQQ_ne0_K).mpr (hQC qQQ.2)
        by_contra hne0
        have hpos : 0 < S'.ordVal C_i' qQQ.1 := by omega
        exact hqQQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hqQQ_ne0_K).mp hpos).2)
      have hdiff_in : uinv * qQQ - qSQ ∈ Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : (Subalgebra.inclusion hQC).toRingHom (uinv * qQQ - qSQ) =
            ⟨uinv.1, hQC uinv.2⟩ * ⟨qQQ.1, hQC qQQ.2⟩ - ⟨qK, hqK_in_C⟩ := Subtype.ext rfl
        rw [h1, map_sub, map_mul]
        change IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ -
            IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ = 0
        rw [sub_eq_zero]
        apply mul_right_cancel₀ hres_mQ_ne0
        calc IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩
            = (IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
                IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩) *
              IsLocalRing.residue C_i'.1 ⟨qQQ.1, hQC qQQ.2⟩ := by ring
          _ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
                rw [hres_uinv_mul_mQ]; exact congr_arg _ hres_qQ_eq
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q_star) *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
                rw [hq_star_res]
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * qQ) := by
                rw [map_mul, map_mul]; ring
          _ = IsLocalRing.residue C_i'.1 ⟨qK, hqK_in_C⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
                rw [← hres_qstar_eq, ← hqQ_res]
      have hcop_qQQ := coprime_localEq_of_ordVal_zero S' C_i' hQC hqQQ0 hqQQ_ordC
      have hle_len : localInterLength Q.1 uinv (localEq S' Q C_i') ≤
          localInterLength Q.1 qSQ (localEq S' Q C_i') := by
        calc localInterLength Q.1 uinv (localEq S' Q C_i')
            ≤ localInterLength Q.1 uinv (localEq S' Q C_i') +
                localInterLength Q.1 qQQ (localEq S' Q C_i') := Nat.le_add_right _ _
          _ = localInterLength Q.1 (uinv * qQQ) (localEq S' Q C_i') :=
                (localInterLength_mul_left huinv0 hqQQ0 (localEq_ne_zero S' Q C_i') hcop_uinv hcop_qQQ).symm
          _ = localInterLength Q.1 qSQ (localEq S' Q C_i') := localInterLength_congr_mod hdiff_in
      -- Match `localInterLength Q.1 qSQ (localEq S' Q C_i')` to `∑ W ∈ D_q.support, D_q W * localInter`:
      have hqSQ0 : qSQ ≠ 0 := fun h => hqK_ne0 (congr_arg Subtype.val h)
      have hDq_eq_ord : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → D_q W = S'.ordVal W qK := fun W hQW => by
        dsimp only [D_q]
        have hXW : Xk C K ∈ W.1 := hQW hXQ
        have hordX_nn : 0 ≤ S'.ordVal W (Xk C K) :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 Xk_ne_zero).mpr hXW
        rw [Finsupp.add_apply, Finsupp.smul_apply, poleDivX_apply, S'.principalDiv_apply hqK_ne0]
        dsimp only [Xk] at hordX_nn
        rw [max_eq_left (by omega), smul_eq_mul, mul_zero, zero_add]
      have hT_q : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W qSQ.1 ≠ 0 → W ∈ D_q.support :=
        fun W hQW hne0 => Finsupp.mem_support_iff.mpr (by rw [hDq_eq_ord W hQW]; exact hne0)
      have hq_len_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hqSQ0 hqK_ordC D_q.support hT_q
      have hsum_eq : ∑ W ∈ D_q.support, S'.ordVal W qSQ.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.onDiv W
        · rw [hDq_eq_ord W hQW]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hlen_eq, ← hsum_eq, ← hq_len_sum]
      exact_mod_cast hle_len
    · -- Case B: `Xk ∉ Q.1` -> `localCost Q + d_star ≤ d ≤ lam`!
      intro hXnotQ
      obtain ⟨x, hx_form, hmax⟩ := ratLiftGraph_local_x_param hnoX hG Q hQC
      have hx_inv : x.1 = (Xk C K)⁻¹ := by
        rcases hx_form with ⟨x₀, hx₀⟩ | hinv
        · exfalso; apply hXnotQ
          have h1 : Xk C K = x.1 + algebraMap C K x₀ := by rw [hx₀]; ring
          rw [h1]; exact Q.1.add_mem x.2 (Q.1.algebraMap_mem x₀)
        · exact hinv
      have hx0 : x ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (hx_inv ▸ congr_arg Subtype.val h)
      have hx_ordC : S'.ordVal C_i' x.1 = 0 := by
        have h1 : S'.ordVal C_i' (Xk C K) = 0 := by
          have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
            rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
              poleDiv_X0_eq S', hG.2]; omega
          push Not at hnv
          have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'; omega
        unfold SmoothProjSurface.ordVal at h1 ⊢
        rw [hx_inv, SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), h1, neg_zero]
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := hx_inv ▸ x.2
      have hxinv_m : (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1) ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show (⟨(Xk C K)⁻¹, hXinvQ⟩ : Q.1).1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      let d := qQ.natDegree
      let revQ : Q.1 := ⟨(Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ qQ d le_rfl⟩
      let revS : Q.1 := ⟨(Xk C K)⁻¹ ^ d_star * qK,
        poly_rev_mem_of_inv_mem Xk_ne_zero hXinvQ q_star d_star le_rfl⟩
      have hrevS_u : IsUnit revS := isUnit_poly_rev_at_infty Xk_ne_zero hXinvQ hxinv_m hq_star_ne0
      have hx_res_ne0 : IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ≠ 0 := fun h0' => by
        have hpos : 0 < S'.ordVal C_i' x.1 :=
          (SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 (fun h => hx0 (Subtype.ext h))).mpr
            ⟨hQC x.2, Ideal.Quotient.eq_zero_iff_mem.mp h0'⟩
        omega
      have hrevQ_res : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ := by
        have heq : (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d * ⟨Polynomial.aeval (Xk C K) qQ, poly_aeval_mem_of_mem hXC qQ⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d * Polynomial.aeval (Xk C K) qQ =
            x.1 ^ d * Polynomial.aeval (Xk C K) qQ; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_qQ_eq]
      have hrevS_res : IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ =
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
          Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star := by
        have heq : (⟨revS.1, hQC revS.2⟩ : C_i'.1) =
            ⟨x.1, hQC x.2⟩ ^ d_star * ⟨qK, hqK_in_C⟩ :=
          Subtype.ext (by change (Xk C K)⁻¹ ^ d_star * qK = x.1 ^ d_star * qK; rw [hx_inv])
        rw [heq, map_mul, map_pow, hres_qstar_eq]
      have hrevQ_res_ne0 : IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ ≠ 0 := by
        rw [hrevQ_res]; exact mul_ne_zero (pow_ne_zero d hx_res_ne0) hqQ_res_ne0
      have hrevQ_ne0_K : revQ.1 ≠ 0 := fun h0' => hrevQ_res_ne0 (by
        rw [show (⟨revQ.1, hQC revQ.2⟩ : C_i'.1) = 0 from Subtype.ext h0', map_zero])
      have hrevQ0 : revQ ≠ 0 := fun h => hrevQ_ne0_K (congr_arg Subtype.val h)
      have hrevQ_ordC : S'.ordVal C_i' revQ.1 = 0 := by
        have hnn : 0 ≤ S'.ordVal C_i' revQ.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff C_i'.1 hrevQ_ne0_K).mpr (hQC revQ.2)
        by_contra hne0
        have hpos : 0 < S'.ordVal C_i' revQ.1 := by omega
        exact hrevQ_res_ne0 (Ideal.Quotient.eq_zero_iff_mem.mpr
          ((SurfaceAtlas7000.dvrOrd_pos_iff C_i'.1 hrevQ_ne0_K).mp hpos).2)
      -- `uinv * revQ * x ^ d_star - x ^ d * revS ∈ Ideal.span {localEq S' Q C_i'}`!
      have hdiff_in : uinv * revQ * x ^ d_star - x ^ d * revS ∈
          Ideal.span ({localEq S' Q C_i'} : Set Q.1) := by
        rw [← localEq_span_of_onDiv S' Q C_i' hQC, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
        have h1 : (Subalgebra.inclusion hQC).toRingHom (uinv * revQ * x ^ d_star - x ^ d * revS) =
            ⟨uinv.1, hQC uinv.2⟩ * ⟨revQ.1, hQC revQ.2⟩ * ⟨x.1, hQC x.2⟩ ^ d_star -
            ⟨x.1, hQC x.2⟩ ^ d * ⟨revS.1, hQC revS.2⟩ := Subtype.ext rfl
        rw [h1, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow]
        change IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
            IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star -
          IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
            IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ = 0
        rw [sub_eq_zero]
        apply mul_right_cancel₀ hres_mQ_ne0
        calc IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩
            = (IsLocalRing.residue C_i'.1 ⟨uinv.1, hQC uinv.2⟩ *
                IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩) *
              IsLocalRing.residue C_i'.1 ⟨revQ.1, hQC revQ.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by ring
          _ = IsLocalRing.residue C_i'.1 ⟨m_star, hm_star_C⟩ *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ) *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by
                rw [hres_uinv_mul_mQ, hrevQ_res]
          _ = Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * q_star) *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) qQ) *
              IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star := by
                rw [hq_star_res]
          _ = IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
              (IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d_star *
                Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) q_star) *
              Polynomial.aeval (IsLocalRing.residue C_i'.1 ⟨Xk C K, hXC⟩) (g * qQ) := by
                rw [map_mul, map_mul]; ring
          _ = IsLocalRing.residue C_i'.1 ⟨x.1, hQC x.2⟩ ^ d *
              IsLocalRing.residue C_i'.1 ⟨revS.1, hQC revS.2⟩ *
              IsLocalRing.residue C_i'.1 ⟨mQ, hmQ_C⟩ := by
                rw [← hrevS_res, ← hqQ_res]
      have hcop_revQ := coprime_localEq_of_ordVal_zero S' C_i' hQC hrevQ0 hrevQ_ordC
      have hcop_x := coprime_localEq_of_ordVal_zero S' C_i' hQC hx0 hx_ordC
      have hcop_pow : ∀ n : ℕ, ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (x ^ n ∈ q ∧ localEq S' Q C_i' ∈ q) := fun n q hqp hqh ⟨hpow, hloc⟩ =>
        hcop_x q hqh ⟨hqp.mem_of_pow_mem n hpow, hloc⟩
      have hcop_uinv_revQ : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (uinv * revQ ∈ q ∧ localEq S' Q C_i' ∈ q) := fun q hqp hqh ⟨hmul, hloc⟩ => by
        rcases hqp.mem_or_mem hmul with hu | hr
        · exact hcop_uinv q hqh ⟨hu, hloc⟩
        · exact hcop_revQ q hqh ⟨hr, hloc⟩
      have hcop_revS : ∀ (q : Ideal Q.1) [q.IsPrime], q.height = 1 →
          ¬ (revS ∈ q ∧ localEq S' Q C_i' ∈ q) := fun q hqp _ ⟨hmem, _⟩ =>
        hqp.ne_top (Ideal.eq_top_of_isUnit_mem q hmem hrevS_u)
      have hlen_x : localInterLength Q.1 x (localEq S' Q C_i') = 1 := by
        rw [localInterLength_comm]; exact localInterLength_params hmax
      have hlen_revS : localInterLength Q.1 revS (localEq S' Q C_i') = 0 := by
        unfold localInterLength
        have htop : Ideal.span ({revS, localEq S' Q C_i'} : Set Q.1) = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) hrevS_u
        rw [htop]
        have : Subsingleton (Q.1 ⧸ (⊤ : Ideal Q.1)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        rw [Module.length_eq_zero_iff.mpr inferInstance]; rfl
      have hle_d : localInterLength Q.1 uinv (localEq S' Q C_i') + d_star ≤ d := by
        calc localInterLength Q.1 uinv (localEq S' Q C_i') + d_star
            ≤ (localInterLength Q.1 uinv (localEq S' Q C_i') +
                localInterLength Q.1 revQ (localEq S' Q C_i')) +
                d_star * localInterLength Q.1 x (localEq S' Q C_i') := by
                rw [hlen_x, mul_one]; omega
          _ = localInterLength Q.1 (uinv * revQ) (localEq S' Q C_i') +
                localInterLength Q.1 (x ^ d_star) (localEq S' Q C_i') := by
                rw [localInterLength_mul_left huinv0 hrevQ0 (localEq_ne_zero S' Q C_i') hcop_uinv hcop_revQ,
                  localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d_star]
          _ = localInterLength Q.1 (uinv * revQ * x ^ d_star) (localEq S' Q C_i') :=
                (localInterLength_mul_left (mul_ne_zero huinv0 hrevQ0) (pow_ne_zero d_star hx0)
                  (localEq_ne_zero S' Q C_i') hcop_uinv_revQ (hcop_pow d_star)).symm
          _ = localInterLength Q.1 (x ^ d * revS) (localEq S' Q C_i') :=
                localInterLength_congr_mod hdiff_in
          _ = localInterLength Q.1 (x ^ d) (localEq S' Q C_i') +
                localInterLength Q.1 revS (localEq S' Q C_i') :=
                localInterLength_mul_left (pow_ne_zero d hx0) hrevS_u.ne_zero
                  (localEq_ne_zero S' Q C_i') (hcop_pow d) hcop_revS
          _ = d := by
                rw [localInterLength_pow_left hx0 (localEq_ne_zero S' Q C_i') hcop_x d,
                  hlen_x, mul_one, hlen_revS, add_zero]
      rw [← hlen_eq]
      exact_mod_cast le_trans hle_d hqQ_deg
  -- Step 4: Split `pts = finPts ∪ infPts`, bound `finPts` by `d_star`, and `infPts.card ≤ 1`!
  let finPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∈ Q.1
  let infPts : Finset S'.toProjModel.ClosedPt := pts.filter fun Q => Xk C K ∉ Q.1
  have hfin_sum_le : ∑ Q ∈ finPts, localCost Q ≤ (d_star : ℤ) := by
    calc ∑ Q ∈ finPts, localCost Q
        ≤ ∑ Q ∈ finPts, ∑ W ∈ D_q.support, D_q W * (localInter S' Q W C_i' : ℤ) :=
          Finset.sum_le_sum fun Q hQ => (hcost_bound Q (Finset.mem_filter.mp hQ).1).1
            (Finset.mem_filter.mp hQ).2
      _ = ∑ W ∈ D_q.support, D_q W * ∑ Q ∈ finPts, (localInter S' Q W C_i' : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ W ∈ D_q.support, D_q W * primeInter S' W C_i' := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hW_nn : 0 ≤ D_q W := div_nonneg_apply hDq_nn W
          have hne : W ≠ C_i' := fun hEq => hDq_C_not_supp (hEq ▸ hW)
          rw [primeInter_of_ne S' hne]
          refine mul_le_mul_of_nonneg_left ?_ hW_nn
          let comm := (finite_common_closedPt S' hne).toFinset
          rw [primeInterDistinct_eq_sum_of_subset S' hne (finPts ∪ comm)
            (fun Q hQW hQC => Finset.mem_union_right _
              ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ => Nat.cast_nonneg _)
      _ = inter S' D_q (Finsupp.single C_i' 1) := by rw [inter_single_one_right, Finsupp.sum]
      _ = (d_star : ℤ) := hDq_inter
  have hinf_card_le : infPts.card ≤ 1 := by
    have hA_ge : ∀ Q ∈ infPts, (1 : ℤ) ≤ ∑ W ∈ (poleDivX S').support,
        poleDivX S' W * (localInter S' Q W C_i' : ℤ) := fun Q hQ => by
      have hQ_pts : Q ∈ pts := (Finset.mem_filter.mp hQ).1
      have hQC : Q.onDiv C_i' := hpts_onC Q hQ_pts
      have hXnotQ : Xk C K ∉ Q.1 := (Finset.mem_filter.mp hQ).2
      have hXinvQ : (Xk C K)⁻¹ ∈ Q.1 := (hnoX Q).resolve_left hXnotQ
      let xinv : Q.1 := ⟨(Xk C K)⁻¹, hXinvQ⟩
      have hxinv0 : xinv ≠ 0 := fun h => inv_ne_zero Xk_ne_zero (congr_arg Subtype.val h)
      have hxinv_m : xinv ∈ maximalIdeal Q.1 := by
        by_contra hnot
        have h := inv_mem_of_notMem_maximalIdeal_pt hnot
        rw [show xinv.1⁻¹ = Xk C K from inv_inv _] at h
        exact hXnotQ h
      have hxinv_ordC : S'.ordVal C_i' xinv.1 = 0 := by
        have hnv : ¬ (S'.ordVal C_i' (Xk C K) < 0 ∨ ∃ c₀ : C, 0 < S'.ordVal C_i' (Xk C K - algebraMap C K c₀)) := by
          rw [vertical_iff_inter_poleDiv_eq_zero S' BranchContactCore7000.Xk_notMem_range hnoX C_i',
            poleDiv_X0_eq S', hG.2]; omega
        push Not at hnv
        have h0' := hnv.2 0; rw [map_zero, sub_zero] at h0'
        have hordX : S'.ordVal C_i' (Xk C K) = 0 := by omega
        rw [show S'.ordVal C_i' xinv.1 = -S'.ordVal C_i' (Xk C K) from
          SurfaceAtlas7000.dvrOrd_inv C_i'.1 (Xk C K), hordX, neg_zero]
      have hT : ∀ W : S'.toProjModel.PrimeDiv, Q.onDiv W → S'.ordVal W xinv.1 ≠ 0 →
          W ∈ (poleDivX S').support := fun W hQW hne0 => by
        have hnn : 0 ≤ S'.ordVal W xinv.1 :=
          (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
        have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
          SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
        dsimp only [Xk] at hord
        exact Finsupp.mem_support_iff.mpr (by rw [poleDivX_apply]; omega)
      have hlen_sum := localInterLength_eq_sum_ordVal S' Q C_i' hQC hxinv0 hxinv_ordC (poleDivX S').support hT
      have hsum_eq : ∑ W ∈ (poleDivX S').support, S'.ordVal W xinv.1 * (localInter S' Q W C_i' : ℤ) =
          ∑ W ∈ (poleDivX S').support, poleDivX S' W * (localInter S' Q W C_i' : ℤ) := by
        refine Finset.sum_congr rfl fun W _ => ?_
        by_cases hQW : Q.onDiv W
        · have hnn : 0 ≤ S'.ordVal W xinv.1 :=
            (SurfaceAtlas7000.dvrOrd_nonneg_iff W.1 (inv_ne_zero Xk_ne_zero)).mpr (hQW hXinvQ)
          have hord : S'.ordVal W xinv.1 = -S'.ordVal W (Xk C K) :=
            SurfaceAtlas7000.dvrOrd_inv W.1 (Xk C K)
          dsimp only [Xk] at hord
          rw [poleDivX_apply, ← hord, max_eq_right hnn]
        · rw [localInter_eq_zero_of_not_onDiv_left S' Q hQW C_i', Nat.cast_zero, mul_zero, mul_zero]
      rw [← hsum_eq, ← hlen_sum]
      have hcop := coprime_localEq_of_ordVal_zero S' C_i' hQC hxinv0 hxinv_ordC
      have hI_le : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≤ maximalIdeal Q.1 := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hxinv_m, IsLocalRing.le_maximalIdeal
          (localEq_span_of_onDiv S' Q C_i' hQC ▸ (primeDiv_comap_height_one S' Q C_i' hQC).1).ne_top
          (Ideal.subset_span rfl)⟩
      have hne_top : Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1) ≠ ⊤ := fun htop =>
        (IsLocalRing.maximalIdeal.isMaximal Q.1).ne_top (eq_top_iff.mpr (htop.symm ▸ hI_le))
      have hlen_ne := LocalSurface2D7000.length_quotient_span_pair_ne_top hxinv0 hcop
      have hne0 : Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1)) ≠ 0 :=
        ne_of_gt (Module.length_pos_iff.mpr (Ideal.Quotient.nontrivial_iff.mpr hne_top))
      have htoNat : (Module.length Q.1 (Q.1 ⧸ Ideal.span ({xinv, localEq S' Q C_i'} : Set Q.1))).toNat ≠ 0 :=
        fun h0' => hne0 ((ENat.toNat_eq_zero.mp h0').resolve_right hlen_ne)
      unfold localInterLength; omega
    have hsum_le_1 : (infPts.card : ℤ) ≤ inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
      calc (infPts.card : ℤ) = ∑ _ ∈ infPts, (1 : ℤ) := by simp
        _ ≤ ∑ Q ∈ infPts, ∑ W ∈ (poleDivX S').support,
              poleDivX S' W * (localInter S' Q W C_i' : ℤ) := Finset.sum_le_sum hA_ge
        _ = ∑ W ∈ (poleDivX S').support, poleDivX S' W *
              ∑ Q ∈ infPts, (localInter S' Q W C_i' : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun W _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ W ∈ (poleDivX S').support, poleDivX S' W * primeInter S' W C_i' := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hW_nn : 0 ≤ poleDivX S' W := by rw [poleDivX_apply]; exact le_max_left 0 _
            have hne : W ≠ C_i' := fun hEq => hAC_not_supp (hEq ▸ hW)
            rw [primeInter_of_ne S' hne]
            refine mul_le_mul_of_nonneg_left ?_ hW_nn
            let comm := (finite_common_closedPt S' hne).toFinset
            rw [primeInterDistinct_eq_sum_of_subset S' hne (infPts ∪ comm)
              (fun Q hQW hQC => Finset.mem_union_right _
                ((finite_common_closedPt S' hne).mem_toFinset.mpr ⟨hQW, hQC⟩)), Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = inter S' (poleDivX S') (Finsupp.single C_i' 1) := by
            rw [inter_single_one_right, Finsupp.sum]
    rw [hG.2] at hsum_le_1; omega
  -- Step 5: Combine `finPts` (`≤ d_star`) and `infPts` (`card = 0` or `card = 1` with `≤ lam - d_star`)!
  rw [hinter_eq, ← Finset.sum_filter_add_sum_filter_not pts (fun Q => Xk C K ∈ Q.1) localCost]
  change ∑ Q ∈ finPts, localCost Q + ∑ Q ∈ infPts, localCost Q ≤ (lam : ℤ)
  have hd_star_le : (d_star : ℤ) ≤ (lam : ℤ) := by exact_mod_cast hq_star_deg
  by_cases hinf0 : infPts = ∅
  · rw [hinf0, Finset.sum_empty, add_zero]; linarith
  · obtain ⟨Q_inf, hQ_inf⟩ := Finset.nonempty_iff_ne_empty.mpr hinf0
    have hinf_eq : infPts = {Q_inf} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ_inf, fun Q hQ =>
        Finset.card_le_one.mp hinf_card_le Q hQ Q_inf hQ_inf⟩
    rw [hinf_eq, Finset.sum_singleton]
    have hinf_le := (hcost_bound Q_inf (Finset.mem_filter.mp hQ_inf).1).2
      (Finset.mem_filter.mp hQ_inf).2
    linarith

omit [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- **Constructive Scaled Mobile Basepoint Resolution & Shift-Graph Degree Bound**:
For ANY finite nonempty set `S_fin ⊆ K \ {0}` (not requiring `1 ∈ S_fin`) and any finite family of
distinct rational lift graphs `(z i, C_i i)` (`i ∈ I`) on which there exists a common polynomial
`g_i : C[X]` such that every `m ∈ S_fin` restricts on `C_i i` to `g_i(X) * q_m(X)` with
`q_m.natDegree ≤ lam` and some `m_* ∈ S_fin` has nonzero residue on `C_i i`, there exists `B_0 : ℕ`
such that (for `D_S = mobileDiv S S_fin hne`):
1. `(B_0 : ℤ) ≤ inter S D_S D_S`, and
2. `∑ i ∈ I, inter S D_S (Finsupp.single (C_i i) 1) ≤ (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ)`. -/
theorem resolve_basepoints_mobile_system_scaled {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (lam : ℕ)
    (hpoly : ∀ i ∈ I, ∃ g : C[X],
      (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_i i).1, IsLocalRing.residue (C_i i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
      (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_i i).1) (hXC : Xk C K ∈ (C_i i).1),
        q.natDegree ≤ lam ∧
        IsLocalRing.residue (C_i i).1 ⟨m, hmC⟩ =
          Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K, hXC⟩) (g * q))) :
    let D_S := mobileDiv S S_fin hne
    ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S D_S D_S ∧
      ∑ i ∈ I, inter S D_S (Finsupp.single (C_i i) 1) ≤ (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
  dsimp only
  have ⟨m_base, hm_base⟩ := hne
  have hm_base_ne : m_base ≠ 0 := h0 m_base hm_base
  let S_0 : Finset K := S_fin.image (· / m_base)
  have h1_0 : (1 : K) ∈ S_0 := Finset.mem_image.mpr ⟨m_base, hm_base, div_self hm_base_ne⟩
  have h0_0 : ∀ u ∈ S_0, u ≠ 0 := fun u hu => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    exact div_ne_zero (h0 m hm) hm_base_ne
  -- Strong induction on `n = (inter S_cur Dm Dm).toNat` for any mobile system `(S_cur, S_0, Dm)`!
  have hind : ∀ (n : ℕ) (S_cur : SmoothProjSurface C K) (Dm : S_cur.Div)
      (C_cur : ι → S_cur.toProjModel.PrimeDiv),
      NoBasePt S_cur (Xk C K) →
      NoBasePt S_cur (zk C K) →
      IsMobileSystem S_cur S_0 Dm →
      (inter S_cur Dm Dm).toNat ≤ n →
      (∀ i ∈ I, IsRatLiftGraph S_cur (z i) (C_cur i)) →
      (∀ i ∈ I, ∃ g : C[X],
        (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_cur i).1, IsLocalRing.residue (C_cur i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
        (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_cur i).1) (hXC : Xk C K ∈ (C_cur i).1),
          q.natDegree ≤ lam ∧
          IsLocalRing.residue (C_cur i).1 ⟨m, hmC⟩ =
            Polynomial.aeval (IsLocalRing.residue (C_cur i).1 ⟨Xk C K, hXC⟩) (g * q))) →
      ∃ B_0 : ℕ, (B_0 : ℤ) ≤ inter S_cur Dm Dm ∧
        ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) ≤
          (I.card : ℤ) * (lam : ℤ) + (B_0 : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S_cur Dm C_cur hnoX_c hnoZ_c hmob_c hle_n hG_c hpoly_c
      have hself_nn : 0 ≤ inter S_cur Dm Dm := isMobileSystem_self_inter_nonneg S_cur hmob_c
      by_cases hbpf : IsBasePtFree S_cur S_0 Dm
      · refine ⟨0, by simpa using hself_nn, ?_⟩
        rw [Nat.cast_zero, add_zero]
        calc ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1)
            ≤ ∑ _ ∈ I, (lam : ℤ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              obtain ⟨g, ⟨m_star, hm_star, hm_star_C, hres_star⟩, hpoly_i⟩ := hpoly_c i hi
              have hm_star_ne : m_star ≠ 0 := h0 m_star hm_star
              let u_star : K := m_star / m_base
              have hu_star_ne : u_star ≠ 0 := div_ne_zero hm_star_ne hm_base_ne
              let D_plus : S_cur.Div := Dm + S_cur.principalDiv u_star
              have hdiv_shift : ∀ m ∈ S_fin,
                  D_plus + S_cur.principalDiv (m / m_star) = Dm + S_cur.principalDiv (m / m_base) := fun m hm => by
                dsimp only [D_plus, u_star]
                have hm_ne : m ≠ 0 := h0 m hm
                have hmul : (m_star / m_base) * (m / m_star) = m / m_base := by
                  field_simp [hm_star_ne, hm_base_ne]
                have hp : S_cur.principalDiv (m_star / m_base) + S_cur.principalDiv (m / m_star) =
                    S_cur.principalDiv (m / m_base) := by
                  ext W
                  rw [Finsupp.add_apply, S_cur.principalDiv_apply hu_star_ne,
                    S_cur.principalDiv_apply (div_ne_zero hm_ne hm_star_ne),
                    S_cur.principalDiv_apply (div_ne_zero hm_ne hm_base_ne), ← hmul]
                  exact (SurfaceAtlas7000.dvrOrd_mul W.1 hu_star_ne (div_ne_zero hm_ne hm_star_ne)).symm
                rw [add_assoc, hp]
              have hmob_plus : IsMobileSystem S_cur (S_fin.image (· / m_star)) D_plus := by
                refine ⟨Finset.mem_image.mpr ⟨m_star, hm_star, div_self hm_star_ne⟩, ?_, ?_⟩
                · intro u hu
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
                  rw [hdiv_shift m hm]
                  exact ⟨div_ne_zero (h0 m hm) hm_star_ne,
                    (hmob_c.2.1 (m / m_base) (Finset.mem_image_of_mem _ hm)).2⟩
                · intro W
                  obtain ⟨v, hv_mem, hv0⟩ := hmob_c.2.2 W
                  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                  refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                  rw [hdiv_shift m hm]; exact hv0
              have hbpf_plus : IsBasePtFree S_cur (S_fin.image (· / m_star)) D_plus := fun Q => by
                obtain ⟨v, hv_mem, hv0⟩ := hbpf Q
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv_mem
                refine ⟨m / m_star, Finset.mem_image_of_mem _ hm, ?_⟩
                rw [hdiv_shift m hm]; exact hv0
              have hinter_eq : inter S_cur Dm (Finsupp.single (C_cur i) 1) =
                  inter S_cur D_plus (Finsupp.single (C_cur i) 1) := by
                dsimp only [D_plus]
                rw [map_add, LinearMap.add_apply, inter_principalDiv_left S_cur u_star, add_zero]
              rw [hinter_eq]
              exact inter_mobile_ratLiftGraph_le_of_basePtFree_scaled hnoX_c h0 hm_star
                hmob_plus hbpf_plus (hG_c i hi) lam g ⟨hm_star_C, hres_star⟩ hpoly_i
          _ = (I.card : ℤ) * (lam : ℤ) := by simp
      · unfold IsBasePtFree at hbpf; push Not at hbpf
        obtain ⟨Q, hQ⟩ := hbpf
        have hbase : ∀ u ∈ S_0, 1 ≤ divMultAt S_cur Q (Dm + S_cur.principalDiv u) := fun u hu => by
          have := hQ u hu; omega
        obtain ⟨hbQ_ge1, hmob', hself', hcurve⟩ := mobile_blowup_step S_cur S_0 Dm hmob_c Q hbase
        let S' := blowupPoint S_cur Q
        let hdom := blowupPoint_dominates S_cur Q
        let bQ : ℕ := S_0.inf' ⟨1, hmob_c.1⟩ fun u => divMultAt S_cur Q (Dm + S_cur.principalDiv u)
        let Dm' : S'.Div := pullbackDiv S' S_cur Dm - (bQ : ℤ) • Finsupp.single (excDiv S_cur Q) 1
        let C_next : ι → S'.toProjModel.PrimeDiv := fun i => strictTransform S' S_cur hdom (C_cur i)
        have hself'_nn : 0 ≤ inter S' Dm' Dm' := isMobileSystem_self_inter_nonneg S' hmob'
        have hbQ_sq_ge : (1 : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
        have hlt_n : (inter S' Dm' Dm').toNat < n := by
          have hlt_z : inter S' Dm' Dm' < inter S_cur Dm Dm := by linarith
          omega
        have hnoX' : NoBasePt S' (Xk C K) := noBasePt_blowupPoint hnoX_c Q
        have hnoZ' : NoBasePt S' (zk C K) := noBasePt_blowupPoint hnoZ_c Q
        have hG' : ∀ i ∈ I, IsRatLiftGraph S' (z i) (C_next i) := fun i hi =>
          isRatLiftGraph_strictTransform_blowupPoint hnoX_c Q (hG_c i hi)
        have hpoly' : ∀ i ∈ I, ∃ g : C[X],
            (∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ (C_next i).1, IsLocalRing.residue (C_next i).1 ⟨m₀, hm₀⟩ ≠ 0) ∧
            (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ (C_next i).1) (hXC : Xk C K ∈ (C_next i).1),
              q.natDegree ≤ lam ∧
              IsLocalRing.residue (C_next i).1 ⟨m, hmC⟩ =
                Polynomial.aeval (IsLocalRing.residue (C_next i).1 ⟨Xk C K, hXC⟩) (g * q)) := fun i hi => by
          obtain ⟨g, hstar_i, hpoly_i⟩ := hpoly_c i hi
          have hval : (C_next i).1 = (C_cur i).1 := strictTransform_val S' S_cur hdom (C_cur i)
          have htrans_all : ∀ (R₁ R₂ : Subalgebra C K) (_ : R₁ = R₂)
              [IsLocalRing R₁] [IsLocalRing R₂],
              ((∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ R₂, IsLocalRing.residue R₂ ⟨m₀, hm₀⟩ ≠ 0) ∧
               (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ R₂) (hXC : Xk C K ∈ R₂),
                 q.natDegree ≤ lam ∧
                 IsLocalRing.residue R₂ ⟨m, hmC⟩ =
                   Polynomial.aeval (IsLocalRing.residue R₂ ⟨Xk C K, hXC⟩) (g * q))) →
              ((∃ m₀ ∈ S_fin, ∃ hm₀ : m₀ ∈ R₁, IsLocalRing.residue R₁ ⟨m₀, hm₀⟩ ≠ 0) ∧
               (∀ m ∈ S_fin, ∃ (q : C[X]) (hmC : m ∈ R₁) (hXC : Xk C K ∈ R₁),
                 q.natDegree ≤ lam ∧
                 IsLocalRing.residue R₁ ⟨m, hmC⟩ =
                   Polynomial.aeval (IsLocalRing.residue R₁ ⟨Xk C K, hXC⟩) (g * q))) := by
            rintro R₁ R₂ rfl _ _ h; exact h
          exact ⟨g, htrans_all (C_next i).1 (C_cur i).1 hval ⟨hstar_i, hpoly_i⟩⟩
        obtain ⟨B', hB'_le, hsum'⟩ := ih (inter S' Dm' Dm').toNat hlt_n S' Dm' C_next
          hnoX' hnoZ' hmob' le_rfl hG' hpoly'
        have hmult_le_one : ∀ i ∈ I, multAt Q.1 (localEq S_cur Q (C_cur i)) ≤ 1 := fun i hi => by
          by_cases hQC : Q.onDiv (C_cur i)
          · have hsm := ratLiftGraph_isSmoothCurve hnoX_c (hG_c i hi) Q hQC
            omega
          · rw [localEq_of_not_onDiv S_cur Q (C_cur i) hQC,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one]; omega
        have hsum_mult_le : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ 1 := by
          let onQ := I.filter fun i => Q.onDiv (C_cur i)
          have hcard : onQ.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
            by_contra hne'
            have hzi_ne : z i ≠ z j := fun h => hne' (hz_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)
            exact (ratLiftGraph_disjoint hnoZ_c hzi_ne (hG_c i (Finset.mem_filter.mp hi).1)
              (hG_c j (Finset.mem_filter.mp hj).1)).2.1 Q
              ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
          have hfilt : ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) =
              ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
            have hnotQ : ¬ Q.onDiv (C_cur i) := fun hQ' => hnot (Finset.mem_filter.mpr ⟨hi, hQ'⟩)
            rw [localEq_of_not_onDiv S_cur Q (C_cur i) hnotQ,
              (multAt_eq_zero_iff_isUnit one_ne_zero).mpr isUnit_one, Nat.cast_zero]
          rw [hfilt]
          calc ∑ i ∈ onQ, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ)
              ≤ ∑ _ ∈ onQ, (1 : ℤ) := Finset.sum_le_sum fun i hi => by
                exact_mod_cast hmult_le_one i (Finset.mem_filter.mp hi).1
            _ = (onQ.card : ℤ) := by simp
            _ ≤ 1 := by omega
        refine ⟨B' + bQ ^ 2, ?_, ?_⟩
        · push_cast; linarith
        · have hsum_step : ∑ i ∈ I, inter S_cur Dm (Finsupp.single (C_cur i) 1) =
              ∑ i ∈ I, inter S' Dm' (Finsupp.single (C_next i) 1) +
              (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => hcurve (C_cur i)
          have hbQ_le_sq : (bQ : ℤ) ≤ (bQ : ℤ) ^ 2 := by nlinarith
          have hmul_le : (bQ : ℤ) * ∑ i ∈ I, (multAt Q.1 (localEq S_cur Q (C_cur i)) : ℤ) ≤ (bQ : ℤ) := by
            nlinarith
          push_cast; linarith
  let D_0 := poleDivMobile S S_0 ⟨1, h1_0⟩
  have hD0_eq : mobileDiv S S_fin hne + S.principalDiv m_base = D_0 :=
    mobileDiv_add_principalDiv S S_fin h0 hm_base
  obtain ⟨B_0, hB0_le, hsum_le⟩ := hind (inter S D_0 D_0).toNat S D_0 C_i hnoX hnoZ
    (poleDivMobile_isMobile S S_0 h1_0 h0_0) le_rfl hG hpoly
  have hself_eq : inter S D_0 D_0 = inter S (mobileDiv S S_fin hne) (mobileDiv S S_fin hne) := by
    rw [← hD0_eq]
    simp only [map_add, LinearMap.add_apply, inter_principalDiv_right, inter_principalDiv_left]
    ring
  have hcurve_eq : ∀ i ∈ I, inter S D_0 (Finsupp.single (C_i i) 1) =
      inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1) := fun i _ => by
    rw [← hD0_eq, map_add, LinearMap.add_apply, inter_principalDiv_left S, add_zero]
  refine ⟨B_0, ?_, ?_⟩
  · rwa [← hself_eq]
  · rw [← Finset.sum_congr rfl hcurve_eq]; exact hsum_le

end ScaledMobileSystem

/-! ## Section 3: Mode 1 Case 2 (`129 * p * d < 500 * G`) — Pure Rational `ℚ` Bound -/

section Case2LargeDifferent

/-- Pure-`ℚ` elimination step on `u = U / (N * x)` retaining `H_q = H / (2 a) ∈ [0, 1]`. -/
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

/-- Sharp pure-`ℚ` elimination lemma for Mode 1 Case 2 (ZERO `Real.sqrt`!):
retains `H_q = H / (2 * a) ∈ [0, 1]` and `c_m ≤ a * (1 - H_q)` to eliminate the additive `+ 2`
term and prove `N + c_m ≤ (4 * (1 + ε) / ε ^ 2) * a`! -/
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
      -- Suffices to show `(N + c_m) * ε ^ 2 ≤ 4 * (1 + ε) * a`:
      rw [show (4 * (1 + ε) / ε ^ 2) * a = 4 * (1 + ε) * a / ε ^ 2 by ring,
        le_div_iff₀ hε2_pos]
      exact case2_u_elimination_mode1 N a H_q c_m ε u ha_nn hHq_nn hHq_le1 hcm_le_a
        hcm_le_Hq hε_pos hε_le_one hIneq1 hIneq2

/-- **Core Mode 1, Case 2 (`0 < ringChar C ∧ 129 * ringChar C * d < 500 * G`)**:
Combines `resolve_basepoints_mobile_system_scaled` with two `{A, B}^⊥` Hodge projections
(for `R` and for `D_S = mobileDiv S S_fin hne`) and sharp pure-`ℚ` elimination (ZERO `Real.sqrt`!)
to prove `((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ)` where
`ε = 1 - (1000 * lam) / (129 * ringChar C)`! -/
theorem core_mode1_case2_large_different {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hlarge : 0 < ringChar C ∧
      129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) <
        500 * inter S (differentDiv S) (poleDivZ S))
    (S_fin : Finset K) (hne : S_fin.Nonempty) (h0 : ∀ m ∈ S_fin, m ≠ 0)
    (a b_0 : ℕ)
    (hDA : inter S (mobileDiv S S_fin hne) (poleDivX S) ≤ (a : ℤ))
    (hDB : inter S (mobileDiv S S_fin hne) (poleDivZ S) = (b_0 : ℤ))
    (hG_le : inter S (differentDiv S) (poleDivZ S) ≤ 2 * (b_0 : ℤ))
    (lam : ℕ) (heps_pos : 1000 * lam < 129 * ringChar C)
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
    let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (129 * (ringChar C : ℚ))
    ((I.card + c_missing : ℕ) : ℚ) ≤ (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  let p_q : ℚ := (ringChar C : ℚ)
  have hp_pos : (0 : ℚ) < p_q := Nat.cast_pos.mpr hlarge.1
  let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (129 * p_q)
  have hε_pos : (0 : ℚ) < ε := by
    dsimp only [ε]
    rw [sub_pos, div_lt_one (by positivity : (0 : ℚ) < 129 * p_q)]
    have hlt : ((1000 * lam : ℕ) : ℚ) < ((129 * ringChar C : ℕ) : ℚ) := Nat.cast_lt.mpr heps_pos
    push_cast at hlt; exact hlt
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]
    have hnn : (0 : ℚ) ≤ (1000 * (lam : ℚ)) / (129 * p_q) := by positivity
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
  -- Trivial case `I.card = 0`:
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
  have hx_gt : 129 * p_q / 500 < x := by
    dsimp only [x]
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    have hlt : 129 * p_q * d < 500 * (inter S R B : ℚ) := by
      dsimp only [p_q, d, A, B, R]
      have hcast : ((129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S) : ℤ) : ℚ) <
          ((500 * inter S (differentDiv S) (poleDivZ S) : ℤ) : ℚ) := Int.cast_lt.mpr hlarge.2
      push_cast at hcast; exact hcast
    linarith
  have hx_pos : (0 : ℚ) < x := lt_trans (by positivity) hx_gt
  have h2y_ge_x : x ≤ 2 * y := by
    dsimp only [x, y]
    rw [show 2 * ((b_0 : ℚ) / d) = (2 * (b_0 : ℚ)) / d by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
  have hy_gt : 129 * p_q / 1000 < y := by linarith
  have hy_pos : (0 : ℚ) < y := lt_trans (by positivity) hy_gt
  have hlam_lt : (lam : ℚ) ≤ (1 - ε) * y := by
    have hlam_eq : (lam : ℚ) = (1 - ε) * (129 * p_q / 1000) := by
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
  -- Resolve basepoints of `D_S = mobileDiv S S_fin hne`:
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
  -- **Hodge Projection #1 (`M = R`, retaining exact `H = R · A`)**:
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
  -- **Hodge Projection #2 (`M = D_S`)**:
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

/-! ## Section 4: Unified Core Mode 1 Surface Bound -/

section UnifiedCoreMode1

/-- **Unified Core Mode 1 Surface Counting Bound (`G > 0` regime)**:
On a minimal tame Jung resolution `S` with `G = R · B > 0`, for ANY nonempty nonzero mobile linear
system `S_fin ⊆ K \ {0}` (`mobileDiv · A ≤ a`, `mobileDiv · B = b_0`, `G ≤ 2 b_0`), ANY finite
family of distinct rational lift graphs `(z i, C_i i)` (`i ∈ I`) with scaled polynomial lift
`res(m) = aeval (res X) (g_i * q_m)` (`deg q_m ≤ lam`, some `res(m_*) ≠ 0`), and ANY `c_missing`
with `2 * c_missing + H ≤ 2 * a`, whenever `ringChar C > 0` and `1000 * lam < 129 * ringChar C`:
`((I.card + c_missing : ℕ) : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ)`
where `ε = 1 - (1000 * lam) / (129 * ringChar C)`! -/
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
    (lam : ℕ) (heps_pos : 1000 * lam < 129 * ringChar C)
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
    let ε : ℚ := 1 - (1000 * (lam : ℚ)) / (129 * (ringChar C : ℚ))
    ((I.card + c_missing : ℕ) : ℚ) ≤ max (89 / 10 : ℚ) (4 * (1 + ε) / ε ^ 2) * (a : ℚ) := by
  dsimp only
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  by_cases hsmall : 500 * inter S (differentDiv S) (poleDivZ S) ≤
      129 * (ringChar C : ℤ) * inter S (poleDivX S) (poleDivZ S)
  · have h1 := core_mode1_case1_small_different hnoX hnoZ htame hnef hAA hBB hAB hG_pos
      (Or.inr hsmall) I z C_i hz_inj hG a c_missing hmiss
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
  · push Not at hsmall
    have h2 := core_mode1_case2_large_different hnoX hnoZ hnef hAA hBB hAB hG_pos
      ⟨hp_pos, hsmall⟩ S_fin hne h0 a b_0 hDA hDB hG_le lam heps_pos I z C_i hz_inj hG
      hpoly c_missing hmiss
    exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)

end UnifiedCoreMode1

/-! ## Section 5: Hybrid Case 1+2 Bridge (`core_mode1_surface_bound_hybrid`) -/

section HybridBridge7050
set_option maxHeartbeats 800000

/-- Exact pure-`ℚ` theta-weighted exceptional-shift control for any `ξ ∈ (0, 1/2)`:
with `θ = (89 / 20) * (1 / 2 - ξ) ^ 2 / ξ`, every `t ≥ 1 / 2` and `0 < X ≤ (89 / 20) * ξ` satisfy
`2 * θ * t * X ≤ ((69 / 20) * t + max 0 (1 - t) - X) ^ 2`. -/
lemma mode1_exc_control_theta (ξ t X : ℚ) (hξ0 : 0 < ξ) (hξ_lt : ξ < 1 / 2)
    (ht : 1 / 2 ≤ t) (hX0 : 0 < X) (hX : X ≤ (89 / 20 : ℚ) * ξ) :
    2 * ((89 / 20 : ℚ) * (1 / 2 - ξ) ^ 2 / ξ) * t * X ≤
      ((69 / 20 : ℚ) * t + max 0 (1 - t) - X) ^ 2 := by
  have hX_lt_half : X < 89 / 40 := by linarith
  -- Core base inequality at `t = 1/2`: `θ * X ≤ (89/40 - X)^2`, proved via exact factorization!
  have hbase : ((89 / 20 : ℚ) * (1 / 2 - ξ) ^ 2 / ξ) * X ≤ (89 / 40 - X) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hξ0]
    have hfac : (89 / 40 - X) ^ 2 * ξ - (89 / 20 : ℚ) * (1 / 2 - ξ) ^ 2 * X =
        (89 / 80 - ξ * X) * ((89 / 20 : ℚ) * ξ - X) := by ring
    have hf1 : 0 ≤ 89 / 80 - ξ * X := by nlinarith
    have hf2 : 0 ≤ (89 / 20 : ℚ) * ξ - X := by linarith
    have hnn : 0 ≤ (89 / 40 - X) ^ 2 * ξ - (89 / 20 : ℚ) * (1 / 2 - ξ) ^ 2 * X := by
      rw [hfac]; exact mul_nonneg hf1 hf2
    linarith
  have h2t_le : 2 * ((89 / 20 : ℚ) * (1 / 2 - ξ) ^ 2 / ξ) * t * X ≤
      2 * t * (89 / 40 - X) ^ 2 := by
    have ht0 : 0 ≤ t := by linarith
    have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : (0 : ℚ) ≤ 2 * t)
    linarith
  -- Show `2 * t * (89/40 - X)^2 ≤ ((69/20)*t + max 0 (1-t) - X)^2` for all `t ≥ 1/2`!
  have h1mX_sq : (1 - X) ^ 2 ≤ (49 / 40 : ℚ) ^ 2 := by
    have hlo : -(49 / 40 : ℚ) ≤ 1 - X := by linarith
    have hhi : 1 - X ≤ 49 / 40 := by linarith
    nlinarith
  have hmon_le1 : ∀ u : ℚ, 1 / 2 ≤ u → u ≤ 1 →
      2 * u * (89 / 40 - X) ^ 2 ≤ ((69 / 20 : ℚ) * u + (1 - u) - X) ^ 2 := by
    intro u hu1 _
    have hid : ((69 / 20 : ℚ) * u + (1 - u) - X) ^ 2 - 2 * u * (89 / 40 - X) ^ 2 =
        (u - 1 / 2) * ((49 / 20 : ℚ) ^ 2 * u - 2 * (1 - X) ^ 2) := by ring
    have hfac1 : 0 ≤ u - 1 / 2 := by linarith
    have hfac2 : 0 ≤ (49 / 20 : ℚ) ^ 2 * u - 2 * (1 - X) ^ 2 := by nlinarith
    have hnn : 0 ≤ ((69 / 20 : ℚ) * u + (1 - u) - X) ^ 2 - 2 * u * (89 / 40 - X) ^ 2 := by
      rw [hid]; exact mul_nonneg hfac1 hfac2
    linarith
  by_cases ht1 : t ≤ 1
  · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t)]
    exact le_trans h2t_le (hmon_le1 t ht ht1)
  · push Not at ht1
    rw [max_eq_left (by linarith : 1 - t ≤ 0)]
    have hat1 : 2 * (89 / 40 - X) ^ 2 ≤ (69 / 20 - X) ^ 2 := by
      have h := hmon_le1 1 (by norm_num) le_rfl
      linarith
    have hgrow : t * (69 / 20 - X) ^ 2 ≤ ((69 / 20 : ℚ) * t + 0 - X) ^ 2 := by
      have hid : ((69 / 20 : ℚ) * t + 0 - X) ^ 2 - t * (69 / 20 - X) ^ 2 =
          (t - 1) * ((69 / 20 : ℚ) ^ 2 * t - X ^ 2) := by ring
      have hf1 : 0 ≤ t - 1 := by linarith
      have hX2 : X ^ 2 ≤ (69 / 20 : ℚ) ^ 2 := by nlinarith
      have hf2 : 0 ≤ (69 / 20 : ℚ) ^ 2 * t - X ^ 2 := by nlinarith
      have hnn : 0 ≤ ((69 / 20 : ℚ) * t + 0 - X) ^ 2 - t * (69 / 20 - X) ^ 2 := by
        rw [hid]; exact mul_nonneg hf1 hf2
      linarith
    have ht0 : 0 ≤ t := by linarith
    have hstep := mul_le_mul_of_nonneg_left hat1 ht0
    linarith

set_option maxHeartbeats 1600000 in
/-- **Hybrid Middle Bridge (`4 * G ≤ (p + 4 * lam) * d` with `4 * lam < p`)**:
Combines `L_div = 69 • R + 20 • D` theta-weighted Hodge projection on `I_0 ∪ I_exc` with a pure `R`
Hodge projection on `I_exc` alone (using `ℓ_j ≥ p/2` so `u_1 ≥ 1/(2ξ)`) via the exact identity
`89/10 + (1 - θ) * (8ξ / (1 - 2ξ)^2) = 8ξ / (1 - 2ξ)^2`! -/
theorem core_mode1_mid_bridge {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
    (htame : ringChar C = 0 ∨ Module.finrank (K0Field C) K < ringChar C)
    (hnef : ∀ W : S.toProjModel.PrimeDiv, 0 ≤ inter S (differentDiv S) (Finsupp.single W 1))
    (hAA : inter S (poleDivX S) (poleDivX S) = 0)
    (hBB : inter S (poleDivZ S) (poleDivZ S) = 0)
    (hAB : 0 < inter S (poleDivX S) (poleDivZ S))
    (hG_pos : 0 < inter S (differentDiv S) (poleDivZ S))
    (hp_pos : 0 < ringChar C)
    (lam : ℕ) (h4lam : 4 * lam < ringChar C)
    (hupper : 4 * inter S (differentDiv S) (poleDivZ S) ≤
      ((ringChar C : ℤ) + 4 * (lam : ℤ)) * inter S (poleDivX S) (poleDivZ S))
    {ι : Type*} (I : Finset ι) (z : ι → C) (C_i : ι → S.toProjModel.PrimeDiv)
    (hz_inj : Set.InjOn z I)
    (hG : ∀ i ∈ I, IsRatLiftGraph S (z i) (C_i i))
    (a c_missing : ℕ)
    (hmiss : 2 * (c_missing : ℤ) + inter S (differentDiv S) (poleDivX S) ≤ 2 * (a : ℤ)) :
    let p_q : ℚ := (ringChar C : ℚ)
    ((I.card + c_missing : ℕ) : ℚ) ≤
      max (89 / 10 : ℚ) (8 * p_q * (p_q + 4 * (lam : ℚ)) / (p_q - 4 * (lam : ℚ)) ^ 2) * (a : ℚ) := by
  dsimp only
  let A := poleDivX S
  let B := poleDivZ S
  let R := differentDiv S
  let R_h := horizDifferent S
  let D := redHorizDifferent S
  let E := vertDifferent S
  let L_div : S.Div := (69 : ℤ) • R + (20 : ℤ) • D
  let d : ℚ := (inter S A B : ℚ)
  let p_q : ℚ := (ringChar C : ℚ)
  let lam_q : ℚ := (lam : ℚ)
  have hd_pos : (0 : ℚ) < d := Int.cast_pos.mpr hAB
  have hp_pos_q : (0 : ℚ) < p_q := Nat.cast_pos.mpr hp_pos
  have hp_ne0 : ringChar C ≠ 0 := ne_of_gt hp_pos
  have h4lam_q : 4 * lam_q < p_q := by
    dsimp only [lam_q, p_q]; exact_mod_cast h4lam
  have hden_pos : (0 : ℚ) < p_q - 4 * lam_q := by linarith
  have hlam_nn : (0 : ℚ) ≤ lam_q := Nat.cast_nonneg lam
  let M_hyb : ℚ := 8 * p_q * (p_q + 4 * lam_q) / (p_q - 4 * lam_q) ^ 2
  have hM_ge8 : (8 : ℚ) ≤ M_hyb := by
    dsimp only [M_hyb]
    rw [le_div_iff₀ (sq_pos_of_pos hden_pos)]
    nlinarith
  let x_R : ℚ := (inter S R B : ℚ) / d
  have hxR_pos : (0 : ℚ) < x_R := div_pos (Int.cast_pos.mpr hG_pos) hd_pos
  let ξ : ℚ := x_R / p_q
  have hξ_pos : (0 : ℚ) < ξ := div_pos hxR_pos hp_pos_q
  have hξ_le_top : ξ ≤ (p_q + 4 * lam_q) / (4 * p_q) := by
    dsimp only [ξ, x_R]
    rw [div_div, div_le_div_iff₀ (mul_pos hd_pos hp_pos_q) (by positivity)]
    have hu_q : 4 * (inter S R B : ℚ) ≤ (p_q + 4 * lam_q) * d := by
      dsimp only [p_q, lam_q, d, A, B, R]
      exact_mod_cast hupper
    nlinarith only [hu_q, hp_pos_q]
  have hξ_lt_half : ξ < 1 / 2 := by
    have h1 : (p_q + 4 * lam_q) / (4 * p_q) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact lt_of_le_of_lt hξ_le_top h1
  have h1m2ξ_pos : (0 : ℚ) < 1 - 2 * ξ := by linarith
  have hbound_ξ : 8 * ξ / (1 - 2 * ξ) ^ 2 ≤ M_hyb := by
    let ξ_top : ℚ := (p_q + 4 * lam_q) / (4 * p_q)
    have h1m2top_eq : 1 - 2 * ξ_top = (p_q - 4 * lam_q) / (2 * p_q) := by
      dsimp only [ξ_top]; field_simp [ne_of_gt hp_pos_q]; ring
    have h1m2top_pos : (0 : ℚ) < 1 - 2 * ξ_top := by rw [h1m2top_eq]; positivity
    have htop_eq : 8 * ξ_top / (1 - 2 * ξ_top) ^ 2 = M_hyb := by
      rw [h1m2top_eq]
      dsimp only [ξ_top, M_hyb]
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      have hdn : p_q - 4 * lam_q ≠ 0 := ne_of_gt hden_pos
      field_simp [hp_ne, hdn]; ring
    rw [← htop_eq]
    rw [div_le_div_iff₀ (sq_pos_of_pos h1m2ξ_pos) (sq_pos_of_pos h1m2top_pos)]
    have hdiff : 8 * ξ_top * (1 - 2 * ξ) ^ 2 - 8 * ξ * (1 - 2 * ξ_top) ^ 2 =
        8 * (ξ_top - ξ) * (1 - 4 * ξ * ξ_top) := by ring
    have h1 : 0 ≤ ξ_top - ξ := by linarith
    have h2 : 0 ≤ 1 - 4 * ξ * ξ_top := by nlinarith
    nlinarith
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
  have hLA_le : inter S L_div A ≤ 89 * inter S R A - 20 * inter S E A := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_pos : 0 < inter S L_div B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hLB_le : inter S L_div B ≤ 89 * inter S R B := by
    dsimp only [L_div]
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_zsmul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  let x : ℚ := (inter S L_div B : ℚ) / d
  have hx_pos : (0 : ℚ) < x := div_pos (Int.cast_pos.mpr hLB_pos) hd_pos
  have hx_le : x ≤ 89 * ξ * p_q := by
    dsimp only [x, ξ, x_R]
    have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
    rw [show 89 * ((inter S R B : ℚ) / d / p_q) * p_q = (89 * (inter S R B : ℚ)) / d by
      field_simp [hp_ne]]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hLB_le) (le_of_lt hd_pos)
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
  -- Step 1: Horizontal + vertical contact on `I_0` (exact same bound as Case 1)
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
    have hL2 : inter S L_div L_div = 4761 * inter S R R + 2760 * inter S R D + 400 * inter S D D := by
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        inter_comm S D R]; ring
    have hUL : ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) =
        69 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) +
        20 * ∑ i ∈ I_0, inter S D (Finsupp.single (C_i i) 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [L_div]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hint : 0 ≤ inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) := by linarith
    have hcast : (0 : ℚ) ≤ ((inter S L_div L_div -
        40 * ∑ i ∈ I_0, inter S L_div (Finsupp.single (C_i i) 1) -
        400 * ∑ i ∈ I_0, inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by exact_mod_cast hint
    push_cast at hcast; exact hcast
  -- Step 2: On `I_exc`, every `i ∈ I_exc` has `ℓ_i ≥ p_q / 2` and `(L_div · C_i - x)^2 / ℓ_i ≥ 40 * θ * x`!
  let θ : ℚ := (89 / 20 : ℚ) * (1 / 2 - ξ) ^ 2 / ξ
  have hθ_pos : (0 : ℚ) < θ := by dsimp only [θ]; positivity
  have hexc_term : ∀ i ∈ I_exc,
      p_q / 2 ≤ (inter S R (Finsupp.single (C_i i) 1) : ℚ) ∧
      40 * θ * x ≤ ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := fun i hi => by
    have hi_unr : i ∈ I_unr := hIexc_sub hi
    have hi_I : i ∈ I := hIunr_sub hi_unr
    have hunr_i : IsUnramifiedShift S (z i) := (Finset.mem_filter.mp hi_unr).2
    have hnot_ne : ¬ isNonExc i := (Finset.mem_filter.mp hi).2
    dsimp only [isNonExc] at hnot_ne; push Not at hnot_ne
    obtain ⟨_, hge_p⟩ := hnot_ne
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
        69 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) +
        20 * (inter S D (Finsupp.single (C_i i) 1) : ℚ) := by
      dsimp only [L_div]
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      push_cast; ring
    set ℓ : ℚ := (inter S R (Finsupp.single (C_i i) 1) : ℚ)
    set δ : ℚ := (inter S D (Finsupp.single (C_i i) 1) : ℚ)
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; exact_mod_cast hDC_nn
    have hδ_le_ℓ : δ ≤ ℓ := by dsimp only [δ, ℓ]; exact_mod_cast hDC_le_RC
    have hp_le : p_q ≤ δ + ℓ := by
      have hcast : ((ringChar C : ℤ) : ℚ) ≤
          ((inter S D (Finsupp.single (C_i i) 1) + inter S R (Finsupp.single (C_i i) 1) : ℤ) : ℚ) := by
        exact_mod_cast hge_p
      push_cast at hcast; exact hcast
    have hℓ_half : p_q / 2 ≤ ℓ := by linarith
    have hℓ_pos : 0 < ℓ := by linarith
    refine ⟨hℓ_half, ?_⟩
    rw [le_div_iff₀ hℓ_pos, hLC_eq]
    let t_q : ℚ := ℓ / p_q
    let X_q : ℚ := x / (20 * p_q)
    have ht_ge : 1 / 2 ≤ t_q := by dsimp only [t_q]; rw [le_div_iff₀ hp_pos_q]; linarith
    have hX_pos : 0 < X_q := by dsimp only [X_q]; positivity
    have hX_le : X_q ≤ (89 / 20 : ℚ) * ξ := by
      dsimp only [X_q]; rw [div_le_iff₀ (by positivity : (0 : ℚ) < 20 * p_q)]; linarith
    have hctrl := mode1_exc_control_theta ξ t_q X_q hξ_pos hξ_lt_half ht_ge hX_pos hX_le
    have hbase_nn : 0 ≤ (69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q := by
      by_cases ht1 : t_q ≤ 1
      · rw [max_eq_right (by linarith : (0 : ℚ) ≤ 1 - t_q)]; linarith
      · rw [max_eq_left (by linarith : 1 - t_q ≤ 0)]; linarith
    have hbase_le : 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ≤
        69 * ℓ + 20 * δ - x := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      have hmax_le : p_q * max 0 (1 - t_q) ≤ δ := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hp_pos_q), mul_zero]
        refine max_le hδ_nn ?_
        have h1 : p_q * (1 - t_q) = p_q - ℓ := by dsimp only [t_q]; field_simp [hp_ne]
        linarith
      have heq : 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) =
          69 * ℓ + 20 * (p_q * max 0 (1 - t_q)) - x := by
        dsimp only [t_q, X_q]; field_simp [hp_ne]
      linarith
    have hsq_le : (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 ≤
        (69 * ℓ + 20 * δ - x) ^ 2 := by
      have h0 : 0 ≤ 20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) :=
        mul_nonneg (by positivity) hbase_nn
      nlinarith
    have hmul_eq : (20 * p_q) ^ 2 * (2 * θ * t_q * X_q) = 40 * θ * x * ℓ := by
      have hp_ne : p_q ≠ 0 := ne_of_gt hp_pos_q
      dsimp only [t_q, X_q]; field_simp [hp_ne]; ring
    have hmul_le : (20 * p_q) ^ 2 * (2 * θ * t_q * X_q) ≤
        (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 := by
      calc (20 * p_q) ^ 2 * (2 * θ * t_q * X_q)
          ≤ (20 * p_q) ^ 2 * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q) ^ 2 :=
            mul_le_mul_of_nonneg_left hctrl (sq_nonneg _)
        _ = (20 * p_q * ((69 / 20 : ℚ) * t_q + max 0 (1 - t_q) - X_q)) ^ 2 :=
            (mul_pow _ _ 2).symm
    linarith
  -- Step 3: Weighted Hodge projection on `I_unr` giving `|I_ram| + |I_0| + θ * |I_exc| ≤ (89/20) * H`!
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
      have hℓ0 : (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≠ 0 := by
        have := (hexc_term i hi).1; linarith
      dsimp only [w]; rw [ite_eq_right hnot]; field_simp [hℓ0]; ring
    linarith
  have hexc_sum_ge : 40 * θ * (I_exc.card : ℚ) * x ≤
      ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
        (inter S R (Finsupp.single (C_i i) 1) : ℚ) := by
    calc 40 * θ * (I_exc.card : ℚ) * x = ∑ _ ∈ I_exc, (40 * θ * x) := by simp; ring
      _ ≤ ∑ i ∈ I_exc, ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) ^ 2 /
            (inter S R (Finsupp.single (C_i i) 1) : ℚ) :=
          Finset.sum_le_sum fun i hi => (hexc_term i hi).2
  have hI0_θ_le : 20 * ((I_0.card : ℚ) + θ * (I_exc.card : ℚ)) ≤ (inter S L_div A : ℚ) := by
    have h2x_le : 2 * x * (20 * ((I_0.card : ℚ) + θ * (I_exc.card : ℚ)) - (inter S L_div A : ℚ)) ≤ 0 := by
      have hHodge' : (inter S L_div L_div : ℚ) - 2 * (inter S L_div A : ℚ) * x +
          (2 * ∑ i ∈ I_unr, w i * ((inter S L_div (Finsupp.single (C_i i) 1) : ℚ) - x) -
           ∑ i ∈ I_unr, (w i) ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ)) ≤ 0 := by
        dsimp only [A, B, R, d, x] at hHodge ⊢; linarith
      rw [hlin_sum] at hHodge'
      have hcard_mul : 40 * (I_0.card : ℚ) * x + 40 * θ * (I_exc.card : ℚ) * x =
          2 * x * (20 * ((I_0.card : ℚ) + θ * (I_exc.card : ℚ))) := by ring
      linarith only [hHodge', hL_quad, hexc_sum_ge, hcard_mul]
    nlinarith only [h2x_le, hx_pos]
  have hLA_le_q : (inter S L_div A : ℚ) ≤ 89 * (inter S R A : ℚ) - 20 * (inter S E A : ℚ) := by
    exact_mod_cast hLA_le
  have hram_le_q : (I_ram.card : ℚ) ≤ (inter S E A : ℚ) := by exact_mod_cast hram_le
  have hmiss_q : 2 * (c_missing : ℚ) + (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by exact_mod_cast hmiss
  have hIunr_card : (I_unr.card : ℚ) = (I_0.card : ℚ) + (I_exc.card : ℚ) := by
    have h := Finset.card_filter_add_card_filter_not (s := I_unr) (p := isNonExc)
    exact_mod_cast h.symm
  have hI_card_q : (I.card : ℚ) = (I_ram.card : ℚ) + (I_0.card : ℚ) + (I_exc.card : ℚ) := by
    have h1 : (I.card : ℚ) = (I_ram.card : ℚ) + (I_unr.card : ℚ) := by exact_mod_cast hI_card
    linarith
  have hstep1 : (I_ram.card : ℚ) + (I_0.card : ℚ) + θ * (I_exc.card : ℚ) ≤
      (89 / 20 : ℚ) * (inter S R A : ℚ) := by linarith
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hcm_nn : (0 : ℚ) ≤ (c_missing : ℚ) := Nat.cast_nonneg c_missing
  have hRA_nn : 0 ≤ (inter S R A : ℚ) := by
    have hnn : 0 ≤ inter S R A := by
      rw [inter_comm]
      conv_rhs => rw [← Finsupp.sum_single R]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_nonneg fun W _ => ?_
      rw [show Finsupp.single W (R W) = (R W) • Finsupp.single W 1 by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, smul_eq_mul]
      refine mul_nonneg (div_nonneg_apply (differentDiv_nonneg S) W) ?_
      dsimp only [A]
      rw [← poleDiv_X0_eq S]; exact inter_poleDiv_single_nonneg S BranchContactCore7000.Xk_notMem_range W
    exact_mod_cast hnn
  -- Step 4: Pure `R` Hodge projection on `I_exc` alone giving `|I_exc| ≤ (4*ξ / (1-2ξ)^2) * H`!
  have hIexc_le : (I_exc.card : ℚ) ≤ (4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ) := by
    by_cases hIexc0 : I_exc.card = 0
    · rw [hIexc0, Nat.cast_zero]; positivity
    have hN1_pos : (0 : ℚ) < (I_exc.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hIexc0)
    let N1 : ℚ := (I_exc.card : ℚ)
    let U1 : ℚ := ∑ i ∈ I_exc, (inter S R (Finsupp.single (C_i i) 1) : ℚ)
    have hU1_ge : N1 * (p_q / 2) ≤ U1 := by
      calc N1 * (p_q / 2) = ∑ _ ∈ I_exc, (p_q / 2) := by simp [N1]
        _ ≤ U1 := Finset.sum_le_sum fun i hi => (hexc_term i hi).1
    have hU1_pos : (0 : ℚ) < U1 := lt_of_lt_of_le (by positivity) hU1_ge
    have hU1_ne0 : U1 ≠ 0 := ne_of_gt hU1_pos
    have hIexc_inj : Set.InjOn z I_exc := hz_inj.mono (Finset.coe_subset.mpr (hIexc_sub.trans hIunr_sub))
    have hIexc_G : ∀ i ∈ I_exc, IsRatLiftGraph S (z i) (C_i i) := fun i hi => hG i (hIunr_sub (hIexc_sub hi))
    let w1 : ℚ := (U1 - N1 * x_R) / U1
    have hH1 := hodge_perp_comb_nonpos hnoX hnoZ hAA hBB hAB R I_exc z C_i hIexc_inj hIexc_G (fun _ => w1)
    have hsum1 : ∑ i ∈ I_exc, w1 * ((inter S R (Finsupp.single (C_i i) 1) : ℚ) - x_R) = w1 * (U1 - N1 * x_R) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ i ∈ I_exc, w1 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) = w1 ^ 2 * U1 := by
      rw [← Finset.mul_sum]
    change (inter S R R : ℚ) - 2 * (inter S R A : ℚ) * x_R +
        2 * ∑ i ∈ I_exc, w1 * ((inter S R (Finsupp.single (C_i i) 1) : ℚ) - x_R) -
        ∑ i ∈ I_exc, w1 ^ 2 * (inter S R (Finsupp.single (C_i i) 1) : ℚ) ≤ 0 at hH1
    rw [hsum1, hsum2] at hH1
    have hcomb : 2 * (w1 * (U1 - N1 * x_R)) - w1 ^ 2 * U1 = (U1 - N1 * x_R) ^ 2 / U1 := by
      dsimp only [w1]; field_simp [hU1_ne0]; ring
    have hRR_q : (0 : ℚ) ≤ (inter S R R : ℚ) := by exact_mod_cast hRR_nn
    have hquad : (U1 - N1 * x_R) ^ 2 ≤ 2 * (inter S R A : ℚ) * x_R * U1 := by
      have hdiv : (U1 - N1 * x_R) ^ 2 / U1 ≤ 2 * (inter S R A : ℚ) * x_R := by linarith
      rwa [div_le_iff₀ hU1_pos] at hdiv
    -- Set `u1 = U1 / (N1 * x_R) ≥ 1 / (2 * ξ) > 1`:
    let u1 : ℚ := U1 / (N1 * x_R)
    have hNx_pos : (0 : ℚ) < N1 * x_R := mul_pos hN1_pos hxR_pos
    have hu1_ge : 1 / (2 * ξ) ≤ u1 := by
      dsimp only [u1, ξ]
      rw [div_le_div_iff₀ (by positivity) hNx_pos]
      have hxR_eq : x_R = ξ * p_q := by dsimp only [ξ]; field_simp [ne_of_gt hp_pos_q]
      nlinarith
    have hu1_gt1 : 1 < u1 := by
      have h1 : (1 : ℚ) < 1 / (2 * ξ) := by rw [lt_div_iff₀ (by positivity)]; linarith
      exact lt_of_lt_of_le h1 hu1_ge
    have hu1_pos : (0 : ℚ) < u1 := by linarith
    have hU1_eq : U1 = N1 * x_R * u1 := by
      dsimp only [u1]; exact (mul_div_cancel₀ U1 (ne_of_gt hNx_pos)).symm
    have hN1_u : N1 * (u1 - 1) ^ 2 ≤ 2 * (inter S R A : ℚ) * u1 := by
      have hNx2 : (0 : ℚ) < N1 * x_R ^ 2 := mul_pos hN1_pos (sq_pos_of_pos hxR_pos)
      rw [← mul_le_mul_iff_left₀ hNx2]
      calc (N1 * (u1 - 1) ^ 2) * (N1 * x_R ^ 2) = (U1 - N1 * x_R) ^ 2 := by rw [hU1_eq]; ring
        _ ≤ 2 * (inter S R A : ℚ) * x_R * U1 := hquad
        _ = (2 * (inter S R A : ℚ) * u1) * (N1 * x_R ^ 2) := by rw [hU1_eq]; ring
    have hmon_u : (1 - 2 * ξ) ^ 2 / (2 * ξ) ≤ (u1 - 1) ^ 2 / u1 := by
      rw [div_le_div_iff₀ (by positivity) hu1_pos]
      have hid : (u1 - 1) ^ 2 * (2 * ξ) - (1 - 2 * ξ) ^ 2 * u1 =
          (2 * ξ * u1 - 1) * (u1 - 2 * ξ) := by ring
      have hf1 : 0 ≤ 2 * ξ * u1 - 1 := by
        have h := (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * ξ)).mp hu1_ge
        linarith only [h]
      have hf2 : 0 ≤ u1 - 2 * ξ := by linarith only [hu1_gt1, hξ_lt_half]
      have hprod : 0 ≤ (u1 - 1) ^ 2 * (2 * ξ) - (1 - 2 * ξ) ^ 2 * u1 := by
        rw [hid]; exact mul_nonneg hf1 hf2
      linarith only [hprod]
    have hN1_div : N1 * ((1 - 2 * ξ) ^ 2 / (2 * ξ)) ≤ 2 * (inter S R A : ℚ) := by
      have h1 : N1 * ((u1 - 1) ^ 2 / u1) ≤ 2 * (inter S R A : ℚ) := by
        rw [← mul_div_assoc, div_le_iff₀ hu1_pos]; exact hN1_u
      exact le_trans (mul_le_mul_of_nonneg_left hmon_u (le_of_lt hN1_pos)) h1
    change N1 ≤ (4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ)
    rw [show (4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ) =
      (2 * (inter S R A : ℚ)) / ((1 - 2 * ξ) ^ 2 / (2 * ξ)) by
        have h1 : 1 - 2 * ξ ≠ 0 := ne_of_gt h1m2ξ_pos
        have h2 : ξ ≠ 0 := ne_of_gt hξ_pos
        field_simp [h1, h2]; ring,
      le_div_iff₀ (by positivity)]
    exact hN1_div
  -- Step 5: Combine Step 3 and Step 4 via exact cancellation `89/20 + (1 - θ) * (4ξ / (1-2ξ)^2) = 4ξ / (1-2ξ)^2`!
  by_cases hθ1 : 1 ≤ θ
  · have hI_le : (I.card : ℚ) ≤ (89 / 20 : ℚ) * (inter S R A : ℚ) := by
      have h1 : (I_exc.card : ℚ) ≤ θ * (I_exc.card : ℚ) := by
        simpa using mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg (α := ℚ) I_exc.card)
      linarith only [hstep1, hI_card_q, h1]
    have htot : ((I.card + c_missing : ℕ) : ℚ) ≤ (89 / 10 : ℚ) * (a : ℚ) := by
      rw [Nat.cast_add]
      linarith only [hI_le, hmiss_q, hRA_nn]
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_left _ _) ha_nn)
  · push Not at hθ1
    have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ1]
    have hmul_exc : (1 - θ) * (I_exc.card : ℚ) ≤
        (1 - θ) * ((4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ)) :=
      mul_le_mul_of_nonneg_left hIexc_le h1mθ_nn
    have hcancel : (89 / 20 : ℚ) + (1 - θ) * (4 * ξ / (1 - 2 * ξ) ^ 2) =
        4 * ξ / (1 - 2 * ξ) ^ 2 := by
      dsimp only [θ]
      have h1 : 1 - 2 * ξ ≠ 0 := ne_of_gt h1m2ξ_pos
      have h2 : ξ ≠ 0 := ne_of_gt hξ_pos
      field_simp [h1, h2]; ring
    have hI_le_ξ : (I.card : ℚ) ≤ (4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ) := by
      calc (I.card : ℚ) = ((I_ram.card : ℚ) + (I_0.card : ℚ) + θ * (I_exc.card : ℚ)) +
            (1 - θ) * (I_exc.card : ℚ) := by linarith only [hI_card_q]
        _ ≤ (89 / 20 : ℚ) * (inter S R A : ℚ) +
            (1 - θ) * ((4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ)) := add_le_add hstep1 hmul_exc
        _ = ((89 / 20 : ℚ) + (1 - θ) * (4 * ξ / (1 - 2 * ξ) ^ 2)) * (inter S R A : ℚ) := by ring
        _ = (4 * ξ / (1 - 2 * ξ) ^ 2) * (inter S R A : ℚ) := by rw [hcancel]
    have hI_le_M : (I.card : ℚ) ≤ (M_hyb / 2) * (inter S R A : ℚ) := by
      have h2 : 8 * ξ / (1 - 2 * ξ) ^ 2 = 2 * (4 * ξ / (1 - 2 * ξ) ^ 2) := by ring
      have hhalf : 4 * ξ / (1 - 2 * ξ) ^ 2 ≤ M_hyb / 2 := by linarith only [hbound_ξ, h2]
      exact le_trans hI_le_ξ (mul_le_mul_of_nonneg_right hhalf hRA_nn)
    have htot : ((I.card + c_missing : ℕ) : ℚ) ≤ M_hyb * (a : ℚ) := by
      rw [Nat.cast_add]
      have hH_le_2a : (inter S R A : ℚ) ≤ 2 * (a : ℚ) := by linarith only [hmiss_q, hcm_nn]
      have h1 : (M_hyb / 2 - 1 / 2) * (inter S R A : ℚ) ≤ (M_hyb / 2 - 1 / 2) * (2 * (a : ℚ)) :=
        mul_le_mul_of_nonneg_left hH_le_2a (by linarith only [hM_ge8])
      linarith only [hI_le_M, h1, hmiss_q]
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)

/-- **Hybrid Case 3 (`(p + 4 * lam) * d < 4 * G` with `4 * lam < p`)**:
Invokes `case2_rational_elimination_mode1` at the sharp boundary `ε_* = (p - 4 * lam) / (p + 4 * lam)`
to prove `((I.card + c_missing : ℕ) : ℚ) ≤ (8 * p * (p + 4 * lam) / (p - 4 * lam)^2) * a`! -/
theorem core_mode1_case3_hybrid {S : SmoothProjSurface C K}
    (hnoX : NoBasePt S (Xk C K)) (hnoZ : NoBasePt S (zk C K))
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
    (lam : ℕ) (h4lam : 4 * lam < ringChar C)
    (hlarge : ((ringChar C : ℤ) + 4 * (lam : ℤ)) * inter S (poleDivX S) (poleDivZ S) <
      4 * inter S (differentDiv S) (poleDivZ S))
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
    let p_q : ℚ := (ringChar C : ℚ)
    ((I.card + c_missing : ℕ) : ℚ) ≤
      (8 * p_q * (p_q + 4 * (lam : ℚ)) / (p_q - 4 * (lam : ℚ)) ^ 2) * (a : ℚ) := by
  dsimp only
  let p_q : ℚ := (ringChar C : ℚ)
  let lam_q : ℚ := (lam : ℚ)
  have hp_pos_q : (0 : ℚ) < p_q := Nat.cast_pos.mpr hp_pos
  have hlam_nn : (0 : ℚ) ≤ lam_q := Nat.cast_nonneg lam
  have h4lam_q : 4 * lam_q < p_q := by dsimp only [lam_q, p_q]; exact_mod_cast h4lam
  have hden_pos : (0 : ℚ) < p_q - 4 * lam_q := by linarith
  have hsum_pos : (0 : ℚ) < p_q + 4 * lam_q := by linarith
  let ε : ℚ := (p_q - 4 * lam_q) / (p_q + 4 * lam_q)
  have hε_pos : (0 : ℚ) < ε := div_pos hden_pos hsum_pos
  have hε_le_one : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one hsum_pos]; linarith
  have hconst_eq : 4 * (1 + ε) / ε ^ 2 = 8 * p_q * (p_q + 4 * lam_q) / (p_q - 4 * lam_q) ^ 2 := by
    dsimp only [ε]
    have h1 : p_q - 4 * lam_q ≠ 0 := ne_of_gt hden_pos
    have h2 : p_q + 4 * lam_q ≠ 0 := ne_of_gt hsum_pos
    field_simp [h1, h2]; ring
  rw [← hconst_eq]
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
  have hx_gt : (p_q + 4 * lam_q) / 4 < x := by
    dsimp only [x]
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    have hlt : (p_q + 4 * lam_q) * d < 4 * (inter S R B : ℚ) := by
      dsimp only [p_q, lam_q, d, A, B, R]
      exact_mod_cast hlarge
    linarith
  have hx_pos : (0 : ℚ) < x := lt_trans (by positivity) hx_gt
  have h2y_ge_x : x ≤ 2 * y := by
    dsimp only [x, y]
    rw [show 2 * ((b_0 : ℚ) / d) = (2 * (b_0 : ℚ)) / d by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
  have hy_gt : (p_q + 4 * lam_q) / 8 < y := by linarith
  have hy_pos : (0 : ℚ) < y := lt_trans (by positivity) hy_gt
  have hlam_lt : lam_q ≤ (1 - ε) * y := by
    have h1mε : 1 - ε = 8 * lam_q / (p_q + 4 * lam_q) := by
      dsimp only [ε]; field_simp [ne_of_gt hsum_pos]; ring
    rw [h1mε]
    have hprod : (8 * lam_q / (p_q + 4 * lam_q)) * ((p_q + 4 * lam_q) / 8) = lam_q := by
      field_simp [ne_of_gt hsum_pos]
    have hnn : 0 ≤ 8 * lam_q / (p_q + 4 * lam_q) := by positivity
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
    exact_mod_cast (horiz_different_self_inter_bounds hnef).1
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
  have hS_DC_le : S_DC ≤ N * lam_q + B0 := by
    dsimp only [S_DC, N, B0, D_S, lam_q]
    have hcast : ((∑ i ∈ I, inter S (mobileDiv S S_fin hne) (Finsupp.single (C_i i) 1) : ℤ) : ℚ) ≤
        (((I.card : ℤ) * (lam : ℤ) + (B_0_nat : ℤ) : ℤ) : ℚ) := Int.cast_le.mpr hsum_DS_le
    push_cast at hcast; exact hcast
  push_cast
  exact case2_rational_elimination_mode1 N (a : ℚ) (inter S R A : ℚ) (c_missing : ℚ) x y ε U B0 S_DC lam_q
    hN_pos ha_nn hRA_nn_q hcm_nn hmiss_q hx_pos hy_pos h2y_ge_x hε_pos hε_le_one hU_pos
    hB0_nn hB0_le_2ay hlam_lt hS_DC_le hHodge1 hHodge2

/-- **Unified Hybrid Mode 1 Surface Counting Bound (`core_mode1_surface_bound_hybrid`)**:
Strictly dominates `core_mode1_surface_bound` for every `lam > 0` and extends the validity domain
from `1000 * lam < 129 * p` to `4 * lam < p` using pure-`ℚ` Hodge algebra (zero `Real.sqrt`)! -/
theorem core_mode1_surface_bound_hybrid {S : SmoothProjSurface C K}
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
    (lam : ℕ) (h4lam : 4 * lam < ringChar C)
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
    let p_q : ℚ := (ringChar C : ℚ)
    ((I.card + c_missing : ℕ) : ℚ) ≤
      max (89 / 10 : ℚ) (8 * p_q * (p_q + 4 * (lam : ℚ)) / (p_q - 4 * (lam : ℚ)) ^ 2) * (a : ℚ) := by
  dsimp only
  have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  by_cases hmid : 4 * inter S (differentDiv S) (poleDivZ S) ≤
      ((ringChar C : ℤ) + 4 * (lam : ℤ)) * inter S (poleDivX S) (poleDivZ S)
  · exact core_mode1_mid_bridge hnoX hnoZ htame hnef hAA hBB hAB hG_pos hp_pos lam h4lam hmid
      I z C_i hz_inj hG a c_missing hmiss
  · push Not at hmid
    have h3 := core_mode1_case3_hybrid hnoX hnoZ hnef hAA hBB hAB hG_pos hp_pos S_fin hne h0
      a b_0 hDA hDB hG_le lam h4lam hmid I z C_i hz_inj hG hpoly c_missing hmiss
    exact le_trans h3 (mul_le_mul_of_nonneg_right (le_max_right _ _) ha_nn)

end HybridBridge7050

end

end CoreMode1Hodge7014
