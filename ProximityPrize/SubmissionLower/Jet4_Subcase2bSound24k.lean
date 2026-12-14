import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bSound24k

noncomputable section

open Finset MvPolynomial
open K1_13 (Shape InBox)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Row4Bank24000 (cap24000 jetExponents24000 jetExponents24000_finite
  jetColumns24000 jetColumns24000_card symCount24000 layerNeed24000 maxOrder24000)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_b_eq shape4_j_eq shape4_t_eq shape4_mul_eq
  Box4Support Box4Submodule mem_box4Submodule_iff LinearBoxSubmodule mem_linearBoxSubmodule_iff
  grassmann_inf_finrank quotientSubmodule finrank_quotientSubmodule exists_gcd_quotient_submodule
  quotientSubmodule_le_box4_sub quotientSubmodule_le_linearBox_sub subbox_grassmann_gcd_split_infinite
  HasNoCommonDivisor exists_coprime_in_submodule_infinite
  linWeight MemSymbolicPower r7_symbolic_power_weight_bound_K1p
  nat_weighted_cauchy_schwarz greedyAlloc greedy_weighted_sum_le
  B_A B_A_symm B_A_mono B_A_mono_left B_A_mono_right B_A_add_left B_A_add_right)
open Koala6978.Jet4.Subcase2bCertBase
open Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound (Subcase2bCtx symPowSubmodule mem_symPowSubmodule_iff
  shape4_three_t_le_j shape4_j_le_two_b_add_t shape4_pow_eq shape4_pderiv3_le
  pderiv3_ne_zero_and_t isRelPrime_pderiv3)
open scoped BigOperators

section Sound24k

variable {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k] (ctx : Subcase2bCtx k ι)

theorem checkHStream24k_sound
    {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {r dim2 card2 B2b B2j B2t : ℕ}
    (_hr3 : 3 ≤ r) (hdim2 : 2 ≤ dim2)
    (hcard2 : card2 = ambCount24000 B2b B2j B2t)
    (hB2b : B2b ≤ B_MAX24000) (hB2j : B2j ≤ J_MAX24000) (hB2t : B2t ≤ T_MAX24000)
    {h : MvPolynomial (Fin 4) k} (hh0 : h ≠ 0)
    {U : Submodule k (MvPolynomial (Fin 4) k)}
    (hU_dim : dim2 ≤ Module.finrank k U)
    (hU_mem : ∀ q ∈ U, h * q ∈ jetBoxSubmodule24k k B2b B2j B2t ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    (hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q') :
    ∀ fuel s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest,
      checkHStream24k b_lo j_lo t_lo W_lo (capW8000 W_lo) ex_num
        (mkBAGram (g0Box b_hi j_hi t_hi))
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N r dim2 card2 B2b B2j B2t ((r * W_lo + 1) / 2)
        s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi fuel ws = some rest →
      s_lo * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) →
      4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ s_hi * ctx.M →
      hb_lo ≤ (shape4 h).b → (shape4 h).b ≤ hb_hi →
      hj_lo ≤ (shape4 h).j → (shape4 h).j ≤ hj_hi →
      ht_lo ≤ (shape4 h).t → (shape4 h).t ≤ ht_hi → ht_hi ≤ B2t →
      False := by
  set MA_u := capW8000 W_lo
  set g0B := g0Box b_hi j_hi t_hi
  set G := mkBAGram g0B
  set wG0 := baLinWeights G g0B.b g0B.j g0B.t
  set W_r_need := (r * W_lo + 1) / 2
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  -- Shape bound on `h` from `U ≠ ⊥`: `h` lies inside `(B2b, B2j, B2t)`!
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hU_dim; omega
  have hU_has_nz : ∃ q ∈ U, q ≠ 0 := by
    by_contra hno; push Not at hno
    exact hU_ne_bot (eq_bot_iff.mpr hno)
  have hh_in_B2 : (shape4 h).b ≤ B2b ∧ (shape4 h).j ≤ B2j ∧ (shape4 h).t ≤ B2t := by
    obtain ⟨q0, hq0U, hq0_ne⟩ := hU_has_nz
    have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q0 hq0U).1)
    have hsm := shape4_mul_eq hh0 hq0_ne
    have h1 : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm.1
    have h2 : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm.2.1
    have h3 : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm.2.2
    omega
  -- `U` is finite-dimensional (injects into `jetBoxSubmodule24k k B2b B2j B2t` via `q ↦ h * q`)
  have hW2_le : U.map (LinearMap.mulLeft k h) ≤ jetBoxSubmodule24k k B2b B2j B2t := by
    rintro _ ⟨q, hqU, rfl⟩; exact (hU_mem q hqU).1
  have hmul_inj : Function.Injective (LinearMap.mulLeft k h) := fun a b hab =>
    mul_left_cancel₀ hh0 hab
  have hfin_W2_eq : Module.finrank k (U.map (LinearMap.mulLeft k h)) = Module.finrank k U :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (LinearMap.mulLeft k h) hmul_inj U).symm
  have hU_dim_le_card2 : Module.finrank k U ≤ card2 := by
    have : Module.Finite k (jetBoxSubmodule24k k B2b B2j B2t) := jetBoxSubmodule24k_finite _ _ _
    rw [← hfin_W2_eq, hcard2, ← jetBoxSubmodule24k_finrank (k := k)]
    exact Submodule.finrank_mono hW2_le
  -- Induct on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
    dsimp only [checkHStream24k] at hchk; cases hchk
  | succ f ih =>
    intro s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi ws rest hchk
      hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
    cases ws with
    | nil => dsimp only [checkHStream24k] at hchk; cases hchk
    | cons w tail =>
      unfold checkHStream24k at hchk
      dsimp only at hchk
      set tag := w &&& 63
      -- Helper: for any `q ∈ U, q ≠ 0`, `shape4 q ≤ (B2b - hb_lo, B2j - hj_lo, B2t - ht_lo)`
      have hq_shape : ∀ q ∈ U, q ≠ 0 →
          (shape4 q).b ≤ B2b - hb_lo ∧ (shape4 q).j ≤ B2j - hj_lo ∧ (shape4 q).t ≤ B2t - ht_lo := by
        intro q hqU hq0
        have hhq := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 B2b B2j B2t (hU_mem q hqU).1)
        have hsm := shape4_mul_eq hh0 hq0
        have h1 : (shape4 (h * q)).b = (shape4 h).b + (shape4 q).b := hsm.1
        have h2 : (shape4 (h * q)).j = (shape4 h).j + (shape4 q).j := hsm.2.1
        have h3 : (shape4 (h * q)).t = (shape4 h).t + (shape4 q).t := hsm.2.2
        omega
      -- Helper: `U ≤ jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo`
      have hU_le_shift : U ≤ jetSubmoduleShift24k k (B2b - hb_lo) (B2j - hj_lo) (B2t - ht_lo) hb_lo :=
        submodule_le_jetSubmoduleShift24k_of_mul_mem hh0 hhb_lo hhj_lo hht_lo (fun q hqU => (hU_mem q hqU).1)
      -- Helper: `rem_s * M ≤ 4 * ∑ (r - min (vP i h) r) * w i`
      have hrem_lb : (if 4 * r ≤ s_hi then 0 else 4 * r - s_hi) * ctx.M ≤
          4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) := by
        split_ifs with h4r
        · simp
        · have hadd : (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) +
              (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) = r * ctx.M := by
            rw [← Finset.sum_add_distrib]
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← add_mul, Nat.sub_add_cancel (min_le_right _ _)]
          rw [Nat.sub_mul]
          have : 4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) +
              4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) = 4 * r * ctx.M := by
            rw [← mul_add, hadd]; ring
          omega
      -- Helper: for `q ∈ U, q ≠ 0` and `i ∈ T`, `r - min (vP i h) r ≤ vP i q`
      have hq_vP : ∀ q ∈ U, q ≠ 0 → ∀ i ∈ ctx.T, r - min (ctx.vP i h) r ≤ ctx.vP i q := by
        intro q hqU hq0 i hi
        have hmem := (hU_mem q hqU).2 i hi
        have hge := ctx.vP_ge_of_mem_symPow i hi r (h * q) (mul_ne_zero hh0 hq0) hmem
        rw [ctx.vP_mul i hi h q hh0 hq0] at hge
        omega
      -- Branch on `tag`!
      by_cases htag0 : (tag == 0 || tag == 40) = true
      · -- tag == 0 or 40: split on `s`!
        rw [ite_eq_left htag0] at hchk
        set sm := if tag == 40 then (s_lo + s_hi) / 2 else w >>> 6
        by_cases hsm0 : (sm == 0) = true
        · rw [ite_eq_left hsm0] at hchk
          by_cases hsp1 : (s_lo == 0 && 1 < s_hi && hj_lo == 0) = true
          · rw [ite_eq_left hsp1] at hchk
            cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
              r dim2 card2 B2b B2j B2t W_r_need 0 1 0 B2b 0 B2j 0 B2t f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hle1 : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
              · exact ih 0 1 0 B2b 0 B2j 0 B2t tail rest1 hleft
                  (by simp) hle1 (Nat.zero_le _) hh_in_B2.1
                  (Nat.zero_le _) hh_in_B2.2.1 (Nat.zero_le _) hh_in_B2.2.2 le_rfl
              · have hsum_pos : 0 < ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by omega
                have hne0 : ∃ i0 ∈ ctx.T, ctx.vP i0 h ≠ 0 := by
                  by_contra hall0; push Not at hall0
                  have : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i = 0 :=
                    Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
                  omega
                obtain ⟨i0, hi0, hvne⟩ := hne0
                have hhP : h ∈ ctx.P i0 := by
                  by_contra hnm; exact hvne (ctx.vP_zero_of_not_mem i0 hi0 h hnm)
                have ⟨hj2, hb1⟩ := ctx.hnoncyl i0 hi0 h hhP hh0
                exact ih 1 s_hi (max 1 hb_lo) hb_hi (max 2 hj_lo) hj_hi ht_lo ht_hi rest1 rest hchk
                  (by omega) hs_hi (max_le hb1 hhb_lo) hhb_hi (max_le hj2 hhj_lo) hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [ite_eq_right hsp1] at hchk
            by_cases hsp2 : (s_lo == 0 && 1 < s_hi) = true
            · rw [ite_eq_left hsp2] at hchk
              cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
                r dim2 card2 B2b B2j B2t W_r_need 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
              | none => rw [hleft] at hchk; cases hchk
              | some rest1 =>
                rw [hleft] at hchk
                by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 1 * ctx.M
                · exact ih 0 1 hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                    (by simp) hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
                · exact ih 1 s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                    (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · rw [ite_eq_right hsp2] at hchk; cases hchk
        · rw [ite_eq_right hsm0] at hchk
          by_cases hsp3 : (s_lo < sm && sm < s_hi) = true
          · rw [ite_eq_left hsp3] at hchk
            cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
              r dim2 card2 B2b B2j B2t W_r_need s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi f tail with
            | none => rw [hleft] at hchk; cases hchk
            | some rest1 =>
              rw [hleft] at hchk
              by_cases hle : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ sm * ctx.M
              · exact ih s_lo sm hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                  hs_lo hle hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
              · exact ih sm s_hi hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                  (by omega) hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
          · rw [ite_eq_right hsp3] at hchk; cases hchk
      rw [ite_eq_right htag0] at hchk
      by_cases htag1 : (tag == 1 || tag == 41) = true
      · -- tag == 1 or 41: split b at bm
        rw [ite_eq_left htag1] at hchk
        set bm := if tag == 41 then (hb_lo + hb_hi) / 2 else w >>> 6
        by_cases hbm : (hb_lo ≤ bm && bm < hb_hi) = true
        · rw [ite_eq_left hbm] at hchk
          cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).b ≤ bm
            · exact ih s_lo s_hi hb_lo bm hj_lo hj_hi ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hle hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi (bm + 1) hb_hi hj_lo hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi (by omega) hhb_hi hhj_lo hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hbm] at hchk; cases hchk
      rw [ite_eq_right htag1] at hchk
      by_cases htag2 : (tag == 2 || tag == 42) = true
      · -- tag == 2 or 42: split j at jm
        rw [ite_eq_left htag2] at hchk
        set jm := if tag == 42 then (hj_lo + hj_hi) / 2 else w >>> 6
        by_cases hjm : (hj_lo ≤ jm && jm < hj_hi) = true
        · rw [ite_eq_left hjm] at hchk
          cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).j ≤ jm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo jm ht_lo ht_hi tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hle hht_lo hht_hi hht_hi_B2
            · exact ih s_lo s_hi hb_lo hb_hi (jm + 1) hj_hi ht_lo ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi (by omega) hhj_hi hht_lo hht_hi hht_hi_B2
        · rw [ite_eq_right hjm] at hchk; cases hchk
      rw [ite_eq_right htag2] at hchk
      by_cases htag3 : (tag == 3 || tag == 43) = true
      · -- tag == 3 or 43: split t at tm
        rw [ite_eq_left htag3] at hchk
        set tm := if tag == 43 then (ht_lo + ht_hi) / 2 else w >>> 6
        by_cases htm : (ht_lo ≤ tm && tm < ht_hi) = true
        · rw [ite_eq_left htm] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
          cases hleft : checkHStream24k b_lo j_lo t_lo W_lo MA_u ex_num G wG0 alpha_N
            r dim2 card2 B2b B2j B2t W_r_need s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm f tail with
          | none => rw [hleft] at hchk; cases hchk
          | some rest1 =>
            rw [hleft] at hchk
            by_cases hle : (shape4 h).t ≤ tm
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi ht_lo tm tail rest1 hleft
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi hht_lo hle (by omega)
            · exact ih s_lo s_hi hb_lo hb_hi hj_lo hj_hi (tm + 1) ht_hi rest1 rest hchk
                hs_lo hs_hi hhb_lo hhb_hi hhj_lo hhj_hi (by omega) hht_hi hht_hi_B2
        · rw [ite_eq_right htm] at hchk; cases hchk
      rw [ite_eq_right htag3] at hchk
      by_cases htag10 : (tag == 10) = true
      · -- tag == 10: geometry / empty kill
        rw [ite_eq_left htag10] at hchk
        by_cases hgeo : (hj_hi < 3 * ht_lo || 2 * hb_hi + ht_hi < hj_lo || hb_hi < hb_lo || hj_hi < hj_lo || ht_hi < ht_lo) = true
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hgeo
          have h3t := shape4_three_t_le_j h
          have h2b := shape4_j_le_two_b_add_t h
          omega
        · rw [ite_eq_right hgeo] at hchk; cases hchk
      rw [ite_eq_right htag10] at hchk
      by_cases htag11 : (tag == 11) = true
      · -- tag == 11: !canFitN on h
        rw [ite_eq_left htag11] at hchk
        by_cases hcf : (0 < s_lo && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N hb_hi hj_hi ht_hi s_lo r)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcf
          have hlt := canFitN_sound24k ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo hM (hht_hi_B2.trans hB2t) hex halpha hcf.2
            hh0 hhb_hi hhj_hi hht_hi
          omega
        · rw [ite_eq_right hcf] at hchk; cases hchk
      rw [ite_eq_right htag11] at hchk
      · -- Tags 12, 13, 14..27, 30, 31, 32
        set rb := B2b - hb_lo
        set rj := B2j - hj_lo
        set rt := B2t - ht_lo
        set rc := if s_lo == 0 && hj_lo == 0 then card2 else ambCount24000_ub4_shift rb rj rt hb_lo
        have hU_dim_le_rc : Module.finrank k U ≤ rc := by
          dsimp only [rc]
          split_ifs
          · exact hU_dim_le_card2
          · have : Module.Finite k (jetSubmoduleShift24k k rb rj rt hb_lo) := jetSubmoduleShift24k_finite _ _ _ _
            exact (Submodule.finrank_mono hU_le_shift).trans (jetSubmoduleShift24k_finrank_le _ _ _ _)
        by_cases htag12 : (tag == 12) = true
        · -- tag == 12: rc < dim2
          rw [ite_eq_left htag12] at hchk
          by_cases hrc : rc < dim2
          · omega
          · rw [ite_eq_right hrc] at hchk; cases hchk
        · rw [ite_eq_right htag12] at hchk
          by_cases htag37 : (tag == 37) = true
          · -- tag == 37: 3-disjoint-strip linear `dim(U) < dim2` + pure-`ℕ` `wG0` Farkas kill!
            rw [ite_eq_left htag37] at hchk
            by_cases h37 : (0 < s_lo && hb_lo ≤ hb_hi && hj_lo ≤ hj_hi && ht_lo ≤ ht_hi &&
                hb_hi ≤ B2b && hj_hi ≤ B2j && ht_hi ≤ B2t &&
                checkTag37_24k b_lo j_lo t_lo MA_u ex_num wG0 dim2 B2b B2j B2t s_lo
                  hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi rc ((w >>> 11) &&& 3)) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h37
              obtain ⟨⟨⟨⟨⟨⟨⟨hs_pos, _⟩, _⟩, _⟩, hhb_B2⟩, hhj_B2⟩, hht_B2⟩, hchk37⟩ := h37
              have hrc_eq : rc = ambCount24000_ub4_shift rb rj rt hb_lo := by
                dsimp only [rc]
                have hne0 : (s_lo == 0) = false := beq_false_of_ne (by omega)
                rw [hne0]; simp
              unfold checkTag37_24k at hchk37
              by_cases hrc_lt : rc < dim2
              · omega
              · rw [ite_eq_right hrc_lt] at hchk37
                set sl := cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi
                set Db := hb_hi - hb_lo; set Dj := hj_hi - hj_lo; set Dt := ht_hi - ht_lo
                set db := (shape4 h).b - hb_lo; set dj := (shape4 h).j - hj_lo; set dt := (shape4 h).t - ht_lo
                set E4 := 4 * (EX_DEN + ex_num)
                set MA1920 := 1920 * MA_u * CAP_UNIT
                set wg0_g := wG0.1 * min b_lo j_lo + wG0.2.1 * j_lo + wG0.2.2 * t_lo
                set Cs := min ((EX_DEN + ex_num) * MA1920) (EX_DEN * wg0_g)
                set baseA := wG0.1 * hb_lo + wG0.2.1 * hj_lo + wG0.2.2 * ht_lo
                set fk := (w >>> 11) &&& 3
                -- Step 1: Prove `s_lo * Cs ≤ E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t`
                have hlin_h : s_lo * Cs ≤ E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t := by
                  obtain ⟨e0, h_rest, hr0, hndiv, hheq⟩ := exists_pow_mul_not_dvd_bridge80 (ht_lo_pos.trans htlo) h hh0
                  have hsm := shape4_mul_eq (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0
                  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e0
                  have hhb_eq : (shape4 h).b = e0 * (shape4 ctx.g0).b + (shape4 h_rest).b := by rw [hheq, hsm.1, hsp.1]
                  have hhj_eq : (shape4 h).j = e0 * (shape4 ctx.g0).j + (shape4 h_rest).j := by rw [hheq, hsm.2.1, hsp.2.1]
                  have hht_eq : (shape4 h).t = e0 * (shape4 ctx.g0).t + (shape4 h_rest).t := by rw [hheq, hsm.2.2, hsp.2.2]
                  have heval_split : e0 * wg0_g + evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t ≤
                      evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t := by
                    unfold evalBALin
                    have hmax_le : e0 * min b_lo j_lo + max (shape4 h_rest).b (shape4 h_rest).j ≤
                        max (shape4 h).b (shape4 h).j := by
                      rw [hhb_eq, hhj_eq]
                      have h1 : e0 * min b_lo j_lo ≤ e0 * (shape4 ctx.g0).b :=
                        Nat.mul_le_mul_left e0 ((min_le_left _ _).trans hblo)
                      have h2 : e0 * min b_lo j_lo ≤ e0 * (shape4 ctx.g0).j :=
                        Nat.mul_le_mul_left e0 ((min_le_right _ _).trans hjlo)
                      omega
                    have h1 := Nat.mul_le_mul_left wG0.1 hmax_le
                    have h2 : wG0.2.1 * (e0 * j_lo + (shape4 h_rest).j) ≤ wG0.2.1 * (shape4 h).j := by
                      rw [hhj_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left e0 hjlo) _)
                    have h3 : wG0.2.2 * (e0 * t_lo + (shape4 h_rest).t) ≤ wG0.2.2 * (shape4 h).t := by
                      rw [hht_eq]; exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left e0 htlo) _)
                    dsimp only [wg0_g]; linarith
                  have hsum_split : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤
                      e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                      ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hvh : ctx.vP i h = e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by
                      rw [hheq, ctx.vP_mul i hi _ _ (pow_ne_zero e0 ctx.hg0_irred.ne_zero) hr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e0]
                    have hle : min (ctx.vP i h) r ≤ e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest := by
                      rw [← hvh]; exact min_le_left _ _
                    calc min (ctx.vP i h) r * ctx.w i ≤ (e0 * ctx.vP i ctx.g0 + ctx.vP i h_rest) * ctx.w i :=
                          Nat.mul_le_mul_right _ hle
                      _ = e0 * (ctx.vP i ctx.g0 * ctx.w i) + ctx.vP i h_rest * ctx.w i := by ring
                  have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
                    have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
                        ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
                      dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun i hi => ?_
                      have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
                      zify [hg1]; ring
                    rw [hdecomp, mul_add]
                    calc EX_DEN * ctx.M + EX_DEN * ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
                        ≤ EX_DEN * ctx.M + ex_num * ctx.M := Nat.add_le_add_left hex _
                      _ = (EX_DEN + ex_num) * ctx.M := by ring
                  have hrest_ba : 1920 * (∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) ≤
                      evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t := by
                    have hrel := isRelPrime_of_irreducible_not_dvd_bridge80 ctx.hg0_irred hndiv
                    have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
                      hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 h_rest ctx.hg0_irred.ne_zero hr0 hrel
                    have hsum_le : ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i ≤
                        ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i :=
                      Finset.sum_le_sum fun i hi => by
                        have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
                        calc ctx.vP i h_rest * ctx.w i = 1 * ctx.vP i h_rest * ctx.w i := by ring
                          _ ≤ ctx.vP i ctx.g0 * ctx.vP i h_rest * ctx.w i :=
                              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
                    have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
                      ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
                       hjhi.trans (le_max_left _ _), hthi⟩
                    have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 h_rest)) ≤ B_A g0B (chShape (shape4 h_rest)) g0B := by
                      rw [B_A_symm]
                      exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
                    have h2 := evalBALin_wG0_eq_bridge80 hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j h_rest)
                    exact (Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans (h1.trans h2.le))
                  have hCs1 : Cs ≤ (EX_DEN + ex_num) * (1920 * ctx.M) :=
                    (min_le_left _ _).trans (Nat.mul_le_mul_left _ (by
                      calc MA1920 = 1920 * (MA_u * CAP_UNIT) := by dsimp [MA1920]; ring
                        _ ≤ 1920 * ctx.M := Nat.mul_le_mul_left 1920 hM))
                  have hCs2 : Cs ≤ EX_DEN * wg0_g := min_le_right _ _
                  have hmul : (1920 * EX_DEN * ctx.M) * (s_lo * Cs) ≤
                      (1920 * EX_DEN * ctx.M) * (E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t) := by
                    calc (1920 * EX_DEN * ctx.M) * (s_lo * Cs)
                        = 1920 * EX_DEN * Cs * (s_lo * ctx.M) := by ring
                      _ ≤ 1920 * EX_DEN * Cs * (4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i)) :=
                          Nat.mul_le_mul_left _ hs_lo
                      _ ≤ 1920 * EX_DEN * Cs * (4 * (e0 * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                            ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i)) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hsum_split)
                      _ = 4 * e0 * (1920 * Cs) * (EX_DEN * ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
                          4 * EX_DEN * Cs * (1920 * ∑ i ∈ ctx.T, ctx.vP i h_rest * ctx.w i) := by ring
                      _ ≤ 4 * e0 * (1920 * (EX_DEN * wg0_g)) * ((EX_DEN + ex_num) * ctx.M) +
                          4 * EX_DEN * ((EX_DEN + ex_num) * (1920 * ctx.M)) *
                            evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t :=
                          Nat.add_le_add
                            (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 1920 hCs2)) hg0_sum)
                            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCs1) hrest_ba)
                      _ = (1920 * EX_DEN * ctx.M) * (E4 * (e0 * wg0_g + evalBALin wG0 (shape4 h_rest).b (shape4 h_rest).j (shape4 h_rest).t)) := by
                          dsimp [E4]; ring
                      _ ≤ (1920 * EX_DEN * ctx.M) * (E4 * evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left E4 heval_split)
                  have hpos : 0 < 1920 * EX_DEN * ctx.M :=
                    Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) hM_pos
                  exact Nat.le_of_mul_le_mul_left hmul hpos
                -- Step 2: Apply `farkas3VerifyOne_sound` (Case A: `hj ≤ hb`, Case B: `hb < hj`)
                rcases hsl_eq : sl with ⟨mb, mj, mt⟩
                rw [hsl_eq] at hchk37
                dsimp only at hchk37
                change (if (!((decide (E4 * baseA < s_lo * Cs) &&
                    farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
                      (s_lo * Cs - E4 * baseA) (rc - dim2) Db Dj Dt fk))) = true then false
                  else if hb_lo < hj_hi then
                    let baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
                    decide (E4 * baseB < s_lo * Cs) &&
                      farkas3VerifyOne mb mj mt 0 (E4 * (wG0.1 + wG0.2.1)) (E4 * wG0.2.2)
                        (s_lo * Cs - E4 * baseB) (rc - dim2) Db Dj Dt fk
                  else true) = true at hchk37
                have hokA_t : (decide (E4 * baseA < s_lo * Cs) &&
                    farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
                      (s_lo * Cs - E4 * baseA) (rc - dim2) Db Dj Dt fk) = true := by
                  cases hb : (decide (E4 * baseA < s_lo * Cs) &&
                      farkas3VerifyOne mb mj mt (E4 * wG0.1) (E4 * wG0.2.1) (E4 * wG0.2.2)
                        (s_lo * Cs - E4 * baseA) (rc - dim2) Db Dj Dt fk)
                  · rw [hb] at hchk37; simp at hchk37
                  · rfl
                rw [hokA_t] at hchk37
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk37
                have hstrip_gt : rc - dim2 < mb * db + mj * dj + mt * dt := by
                  by_cases hjb : (shape4 h).j ≤ (shape4 h).b
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hokA_t
                    have hevA : evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t =
                        baseA + wG0.1 * db + wG0.2.1 * dj + wG0.2.2 * dt := by
                      unfold evalBALin; rw [max_eq_left hjb]
                      have h1 : (shape4 h).b = hb_lo + db := by omega
                      have h2 : (shape4 h).j = hj_lo + dj := by omega
                      have h3 : (shape4 h).t = ht_lo + dt := by omega
                      rw [h1, h2, h3]; dsimp [baseA]; ring
                    have hlinA : s_lo * Cs - E4 * baseA ≤ (E4 * wG0.1) * db + (E4 * wG0.2.1) * dj + (E4 * wG0.2.2) * dt := by
                      rw [hevA] at hlin_h
                      have : E4 * (baseA + wG0.1 * db + wG0.2.1 * dj + wG0.2.2 * dt) =
                          E4 * baseA + ((E4 * wG0.1) * db + (E4 * wG0.2.1) * dj + (E4 * wG0.2.2) * dt) := by ring
                      omega
                    exact farkas3VerifyOne_sound (by omega) (by omega) (by omega) hlinA hokA_t.2
                  · have hlt_hj : hb_lo < hj_hi := by omega
                    rw [ite_eq_left hlt_hj] at hchk37
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk37
                    set baseB := (wG0.1 + wG0.2.1) * hj_lo + wG0.2.2 * ht_lo
                    have hevB : evalBALin wG0 (shape4 h).b (shape4 h).j (shape4 h).t =
                        baseB + (wG0.1 + wG0.2.1) * dj + wG0.2.2 * dt := by
                      unfold evalBALin; rw [max_eq_right (by omega : (shape4 h).b ≤ (shape4 h).j)]
                      have h2 : (shape4 h).j = hj_lo + dj := by omega
                      have h3 : (shape4 h).t = ht_lo + dt := by omega
                      rw [h2, h3]; dsimp [baseB]; ring
                    have hlinB : s_lo * Cs - E4 * baseB ≤ 0 * db + (E4 * (wG0.1 + wG0.2.1)) * dj + (E4 * wG0.2.2) * dt := by
                      rw [hevB] at hlin_h
                      have : E4 * (baseB + (wG0.1 + wG0.2.1) * dj + wG0.2.2 * dt) =
                          E4 * baseB + (0 * db + (E4 * (wG0.1 + wG0.2.1)) * dj + (E4 * wG0.2.2) * dt) := by ring
                      omega
                    exact farkas3VerifyOne_sound (by omega) (by omega) (by omega) hlinB hchk37.2
                -- Step 3: `dim U ≤ #(S_h) ≤ rc - (sl.1*db + sl.2.1*dj + sl.2.2*dt) < dim2`, contradiction!
                have hU_le_h : U ≤ jetSubmoduleShift24k k (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b :=
                  submodule_le_jetSubmoduleShift24k_of_mul_mem hh0 le_rfl le_rfl le_rfl (fun q hqU => (hU_mem q hqU).1)
                have hU_card : Module.finrank k U ≤
                    (jetExponentsShift24000_finite (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b).toFinset.card := by
                  have : Module.Finite k (jetSubmoduleShift24k k (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b) :=
                    jetSubmoduleShift24k_finite _ _ _ _
                  have h1 := Submodule.finrank_mono hU_le_h
                  have heq : jetExponentsShift24000 (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b =
                      ((jetExponentsShift24000_finite (B2b - (shape4 h).b) (B2j - (shape4 h).j) (B2t - (shape4 h).t) (shape4 h).b).toFinset : Set JetExp) := by
                    ext m; simp
                  unfold jetSubmoduleShift24k at h1
                  rwa [heq, MvPolynomial.finrank_restrictSupport_finset] at h1
                have hstrips := card_jetExponentsShift24000_sub_strips_le hB2b hB2j hB2t
                  hhb_lo hhb_hi hhb_B2 hhj_lo hhj_hi hhj_B2 hht_lo hht_hi hht_B2
                have hsl_val : cutSlopes24k B2b B2j B2t hb_lo hb_hi hj_lo hj_hi ht_lo ht_hi = (mb, mj, mt) := hsl_eq
                rw [hsl_val, ← hrc_eq] at hstrips
                dsimp only at hstrips
                dsimp only [db, dj, dt] at hstrip_gt
                omega
            · rw [ite_eq_right h37] at hchk; cases hchk
          rw [ite_eq_right htag37] at hchk
          set rem_s := if 4 * r ≤ s_hi then 0 else 4 * r - s_hi
          -- Pick a nonzero `q_nc ∈ U` with `¬ (ctx.g0 ∣ q_nc)` for tags 13 and 14..27
          have hq_not_g0 : ∃ q ∈ U, q ≠ 0 ∧ ¬ (ctx.g0 ∣ q) := by
            obtain ⟨q1, hq1U, hq10⟩ := hU_has_nz
            obtain ⟨q2, hq2U, hq20, hrel⟩ := hU_coprime q1 hq1U hq10
            by_cases h1 : ctx.g0 ∣ q1
            · refine ⟨q2, hq2U, hq20, fun h2 => ?_⟩
              exact ctx.hg0_irred.not_isUnit (hrel h1 h2)
            · exact ⟨q1, hq1U, hq10, h1⟩
          by_cases htag13 : (tag == 13) = true
          · -- tag == 13: rem_s > 0 && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * MA1920)
            rw [ite_eq_left htag13] at hchk
            by_cases h13 : (0 < rem_s && (rj == 0 || evalBALin wG0 rb rj rt * 4 < rem_s * (1920 * MA_u * CAP_UNIT))) = true
            · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h13
              obtain ⟨q, hqU, hq0, hndiv⟩ := hq_not_g0
              obtain ⟨hqb, hqj, hqt⟩ := hq_shape q hqU hq0
              have hq_sum_lb : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) :=
                hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi =>
                  Nat.mul_le_mul_right _ (hq_vP q hqU hq0 i hi)))
              rcases h13.2 with hrj0 | hba
              · have h0 : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i = 0 :=
                  Finset.sum_eq_zero fun i hi => by
                    simp [ctx.vP_eq_zero_of_j_eq_zero hi hq0 (by omega)]
                have hpos : 0 < rem_s * ctx.M := Nat.mul_pos h13.1 hM_pos
                omega
              · have hrel := isRelPrime_of_irreducible_not_dvd_bridge80 ctx.hg0_irred hndiv
                have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
                  hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 q ctx.hg0_irred.ne_zero hq0 hrel
                have hsum_le : ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i ≤
                    ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                  Finset.sum_le_sum fun i hi => by
                    have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
                    calc ctx.vP i q * ctx.w i = 1 * ctx.vP i q * ctx.w i := by ring
                      _ ≤ ctx.vP i ctx.g0 * ctx.vP i q * ctx.w i :=
                          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
                have heval : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 q)) ≤ evalBALin wG0 rb rj rt := by
                  have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
                    ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
                     hjhi.trans (le_max_left _ _), hthi⟩
                  have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 q)) ≤ B_A g0B (chShape (shape4 q)) g0B := by
                    rw [B_A_symm]
                    exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
                  have h2 : B_A g0B (chShape (shape4 q)) g0B = evalBALin wG0 (shape4 q).b (shape4 q).j (shape4 q).t :=
                    evalBALin_wG0_eq_bridge80 hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j q)
                  have h3 : evalBALin wG0 (shape4 q).b (shape4 q).j (shape4 q).t ≤ evalBALin wG0 rb rj rt := by
                    unfold evalBALin
                    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max hqb hqj))
                      (Nat.mul_le_mul_left _ hqj)) (Nat.mul_le_mul_left _ hqt)
                  exact h1.trans (h2.le.trans h3)
                have h1920 : 1920 * (rem_s * ctx.M) < 1920 * (rem_s * ctx.M) := by
                  calc 1920 * (rem_s * ctx.M)
                      ≤ (1920 * ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) * 4 := by
                        have := Nat.mul_le_mul_left 1920 hq_sum_lb; linarith
                    _ ≤ evalBALin wG0 rb rj rt * 4 :=
                        Nat.mul_le_mul_right 4 ((Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans heval))
                    _ < rem_s * (1920 * MA_u * CAP_UNIT) := hba
                    _ = 1920 * (rem_s * (MA_u * CAP_UNIT)) := by ring
                    _ ≤ 1920 * (rem_s * ctx.M) := Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left rem_s hM)
                omega
            · rw [ite_eq_right h13] at hchk; cases hchk
          rw [ite_eq_right htag13] at hchk
          by_cases htag14 : (14 ≤ tag && tag < 28) = true
          · -- tags 14..27: rem_s > 0 && 4 * alpha_N[k]! * slopeVal k rb rj rt < rem_s * SCALE_A
            rw [ite_eq_left htag14] at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htag14
            by_cases h14 : (0 < rem_s && 4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt < rem_s * SCALE_A) = true
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h14
              obtain ⟨q, hqU, hq0, hndiv⟩ := hq_not_g0
              obtain ⟨hqb, hqj, hqt⟩ := hq_shape q hqU hq0
              have hq_sum_lb : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) :=
                hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi =>
                  Nat.mul_le_mul_right _ (hq_vP q hqU hq0 i hi)))
              have hal := halpha q hq0 hndiv (show (shape4 q).t ≤ 4320 by have : T_MAX24000 = 4320 := rfl; omega) (tag - 14) (by omega)
              have hsl := slopeVal_mono (tag - 14) hqb hqj hqt
              have hsc : SCALE_A * (rem_s * ctx.M) < SCALE_A * (rem_s * ctx.M) := by
                calc SCALE_A * (rem_s * ctx.M)
                    ≤ 4 * (SCALE_A * ∑ i ∈ ctx.T, ctx.vP i q * ctx.w i) := by
                      have := Nat.mul_le_mul_left SCALE_A hq_sum_lb; linarith
                  _ ≤ 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M) :=
                      Nat.mul_le_mul_left 4 hal
                  _ ≤ (4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt) * ctx.M := by
                      have h1 : alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t ≤
                          alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt := Nat.mul_le_mul_left _ hsl
                      calc 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t * ctx.M)
                          = 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) (shape4 q).b (shape4 q).j (shape4 q).t) * ctx.M := by ring
                        _ ≤ 4 * (alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt) * ctx.M :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
                        _ = (4 * alpha_N[tag - 14]! * slopeVal (tag - 14) rb rj rt) * ctx.M := by ring
                  _ < (rem_s * SCALE_A) * ctx.M := Nat.mul_lt_mul_of_pos_right h14.2 hM_pos
                  _ = SCALE_A * (rem_s * ctx.M) := by ring
              omega
            · rw [ite_eq_right h14] at hchk; cases hchk
          rw [ite_eq_right htag14] at hchk
          · -- Tags 30, 31, 32, 33 (radial), 34 (grid): Grassmann witness (bs, js, ts, m)!
            set sq4M := if s_lo == 0 && hj_lo == 0 then ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                        else greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi
            set limBez := sq4M * 480 * CAP_UNIT
            set wB2 := baLinWeights G rb rj rt
            set wit :=
              if tag == 33 then
                let shi := w >>> 6
                ((rb * shi) / 256, (rj * shi) / 256, (rt * shi) / 256)
              else if tag == 34 then
                let idx := w >>> 6
                let ti := idx / 13
                let ji := idx % 13
                let t := (rt * ti) / 10
                let jmin := 3 * t
                let j := jmin + ((rj - jmin) * ji) / 12
                let jtCost := wB2.2.1 * j + wB2.2.2 * t
                let b :=
                  if jtCost < limBez then
                    if 0 < wB2.1 then min rb ((limBez - jtCost - 1) / wB2.1) else rb
                  else 0
                (b, j, t)
              else
                ((w >>> 33) &&& 32767, (w >>> 19) &&& 16383, (w >>> 6) &&& 8191)
            set bs := wit.1
            set js := wit.2.1
            set ts := wit.2.2
            set m  := (w >>> 48) &&& 255
            by_cases hoob : (rb < bs || rj < js || rt < ts) = true
            · rw [ite_eq_left hoob] at hchk; cases hchk
            rw [ite_eq_right hoob] at hchk
            by_cases hrc_lt : rc < dim2
            · omega
            rw [ite_eq_right hrc_lt] at hchk
            by_cases hneed : ambLbFast24k bs js ts < rc - dim2 + 1
            · rw [ite_eq_left hneed] at hchk; cases hchk
            rw [ite_eq_right hneed] at hchk
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hoob
              obtain ⟨⟨hbs_le, hjs_le⟩, hts_le⟩ := hoob
              have hrc_ge : dim2 ≤ rc := by omega
              have hlb_ge : rc - dim2 + 1 ≤ ambLbFast24k bs js ts := by omega
              -- Grassmann intersection produces a nonzero `q1 ∈ U` with `shape4 q1 ≤ (bs, js, ts)`!
              have hq1_ex : ∃ q1 ∈ U, q1 ≠ 0 ∧ (shape4 q1).b ≤ bs ∧ (shape4 q1).j ≤ js ∧ (shape4 q1).t ≤ ts := by
                by_cases h00 : (s_lo == 0 && hj_lo == 0) = true
                · have hrc_eq : rc = card2 := by dsimp [rc]; rw [ite_eq_left h00]
                  have hV_le : jetBoxSubmodule24k k bs js ts ≤ jetBoxSubmodule24k k B2b B2j B2t := by
                    intro f hf; rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
                    intro e he; obtain ⟨h1, hb', hj', ht'⟩ := hf he
                    exact ⟨h1, hb'.trans (hbs_le.trans (Nat.sub_le _ _)),
                           hj'.trans (hjs_le.trans (Nat.sub_le _ _)),
                           ht'.trans (hts_le.trans (Nat.sub_le _ _))⟩
                  have : Module.Finite k (jetBoxSubmodule24k k B2b B2j B2t) := jetBoxSubmodule24k_finite _ _ _
                  have hgr := grassmann_inf_finrank hW2_le hV_le
                  rw [hfin_W2_eq, jetBoxSubmodule24k_finrank, jetBoxSubmodule24k_finrank, ← hcard2] at hgr
                  have hlb_bs := ambLbFast24k_le bs js ts
                  have hinf_pos : 0 < Module.finrank k ↥(U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule24k k bs js ts) := by omega
                  have hne_bot : U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule24k k bs js ts ≠ ⊥ := by
                    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
                  obtain ⟨f1, ⟨⟨q1, hq1U, rfl⟩, hf1V⟩, hf10⟩ :
                      ∃ f1 ∈ U.map (LinearMap.mulLeft k h) ⊓ jetBoxSubmodule24k k bs js ts, f1 ≠ 0 := by
                    by_contra hno; push Not at hno
                    exact hne_bot (eq_bot_iff.mpr hno)
                  have hq10 : q1 ≠ 0 := right_ne_zero_of_mul hf10
                  have hf1b := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 bs js ts hf1V)
                  have hb1 : (shape4 (h * q1)).b ≤ bs := hf1b.1
                  have hj1 : (shape4 (h * q1)).j ≤ js := hf1b.2.1
                  have ht1 : (shape4 (h * q1)).t ≤ ts := hf1b.2.2
                  have hsm := shape4_mul_eq hh0 hq10
                  have h1 : (shape4 (h * q1)).b = (shape4 h).b + (shape4 q1).b := hsm.1
                  have h2 : (shape4 (h * q1)).j = (shape4 h).j + (shape4 q1).j := hsm.2.1
                  have h3 : (shape4 (h * q1)).t = (shape4 h).t + (shape4 q1).t := hsm.2.2
                  exact ⟨q1, hq1U, hq10, by omega, by omega, by omega⟩
                · have hrc_eq : rc = ambCount24000_ub4_shift rb rj rt hb_lo := by
                    dsimp [rc]; rw [ite_eq_right h00]
                  have hV_le := jetBoxSubmodule24k_le_jetSubmoduleShift24k (k := k) (shift := hb_lo) hbs_le hjs_le hts_le
                  have : Module.Finite k (jetSubmoduleShift24k k rb rj rt hb_lo) := jetSubmoduleShift24k_finite _ _ _ _
                  have hgr := grassmann_inf_finrank hU_le_shift hV_le
                  rw [jetBoxSubmodule24k_finrank] at hgr
                  have hA_le : Module.finrank k (jetSubmoduleShift24k k rb rj rt hb_lo) ≤ rc := by
                    rw [hrc_eq]; exact jetSubmoduleShift24k_finrank_le _ _ _ _
                  have hlb_bs := ambLbFast24k_le bs js ts
                  have hinf_pos : 0 < Module.finrank k ↥(U ⊓ jetBoxSubmodule24k k bs js ts) := by omega
                  have hne_bot : U ⊓ jetBoxSubmodule24k k bs js ts ≠ ⊥ := by
                    intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
                  obtain ⟨q1, ⟨hq1U, hq1V⟩, hq10⟩ : ∃ q1 ∈ U ⊓ jetBoxSubmodule24k k bs js ts, q1 ≠ 0 := by
                    by_contra hno; push Not at hno
                    exact hne_bot (eq_bot_iff.mpr hno)
                  have hq1b := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 bs js ts hq1V)
                  exact ⟨q1, hq1U, hq10, hq1b.1, hq1b.2.1, hq1b.2.2⟩
              obtain ⟨q1, hq1U, hq10, hq1b, hq1j, hq1t⟩ := hq1_ex
              by_cases htag30 : (tag == 30 || tag == 33 || tag == 34) = true
              · -- tag == 30, 33, or 34: Bézout on coprime `(q1, q2)`!
                rw [ite_eq_left htag30] at hchk
                by_cases hbez : evalBALin wB2 bs js ts < limBez
                · obtain ⟨q2, hq2U, hq20, hrel⟩ := hU_coprime q1 hq1U hq10
                  obtain ⟨hq2b, hq2j, hq2t⟩ := hq_shape q2 hq2U hq20
                  have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
                    hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 q1 q2 hq10 hq20 hrel
                  have hsum_sq : ∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i ≤
                      ∑ i ∈ ctx.T, ctx.vP i q1 * ctx.vP i q2 * ctx.w i :=
                    Finset.sum_le_sum fun i hi => by
                      have h1 := hq_vP q1 hq1U hq10 i hi
                      have h2 := hq_vP q2 hq2U hq20 i hi
                      rw [sq]
                      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
                  have hBA_le : B_A g0B (chShape (shape4 q1)) (chShape (shape4 q2)) ≤
                      evalBALin (baLinWeights G rb rj rt) bs js ts := by
                    have hq2_in : InBox (chShape (shape4 q2)) ⟨max rb rj, rj, min rt (rj / 3)⟩ := by
                      have h3t := shape4_three_t_le_j q2
                      exact ⟨max_le_max hq2b hq2j, hq2j, le_min hq2t (show (shape4 q2).t ≤ rj / 3 by omega)⟩
                    have h1 : B_A g0B (chShape (shape4 q1)) (chShape (shape4 q2)) ≤
                        B_A g0B (chShape (shape4 q1)) ⟨max rb rj, rj, min rt (rj / 3)⟩ :=
                      B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2
                        (chShape_chamber (shape4_three_t_le_j _)) hq2_in
                    have h2 := (evalBALin_eq_B_A (g0 := g0B) (p := shape4 q1) (qb := rb) (qj := rj) (qt := rt)
                      hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j q1)).symm
                    have h3 : evalBALin (baLinWeights G rb rj rt) (shape4 q1).b (shape4 q1).j (shape4 q1).t ≤
                        evalBALin (baLinWeights G rb rj rt) bs js ts := by
                      unfold evalBALin
                      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max hq1b hq1j))
                        (Nat.mul_le_mul_left _ hq1j)) (Nat.mul_le_mul_left _ hq1t)
                    exact h1.trans (h2.le.trans h3)
                  have hsq_lb : (if s_lo == 0 && hj_lo == 0 then ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4
                      else greedySq4M_blk MA_u W_lo hb_hi hj_hi ht_hi r s_hi) * (480 * CAP_UNIT) ≤
                      1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
                    split_ifs with h00
                    · by_cases h4r : 4 * r ≤ s_hi
                      · have h0 : 4 * r - s_hi = 0 := by omega
                        rw [h0]; simp
                      · have hrem_lb' : (4 * r - s_hi) * ctx.M ≤
                            4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) := by
                          simpa only [rem_s, ite_eq_right h4r] using hrem_lb
                        have hcs := nat_weighted_cauchy_schwarz ctx.T (fun i => r - min (ctx.vP i h) r) ctx.w
                        have hsqM : (4 * r - s_hi) * (4 * r - s_hi) * ctx.M ≤
                            16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by
                          have hmul : (4 * r - s_hi) * (4 * r - s_hi) * ctx.M * ctx.M ≤
                              (16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) * ctx.M := by
                            calc (4 * r - s_hi) * (4 * r - s_hi) * ctx.M * ctx.M
                                = ((4 * r - s_hi) * ctx.M) ^ 2 := by ring
                              _ ≤ (4 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i)) ^ 2 :=
                                  Nat.pow_le_pow_left hrem_lb' 2
                              _ = 16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) * ctx.w i) ^ 2 := by ring
                              _ ≤ 16 * (ctx.M * ∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) :=
                                  Nat.mul_le_mul_left 16 (by simpa only [Subcase2bCtx.M, Subcase2bCtx.mass, sq] using hcs)
                              _ = (16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) * ctx.M := by ring
                          exact Nat.le_of_mul_le_mul_right hmul hM_pos
                        have hdiv4 : (((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4) * 4 ≤
                            (4 * r - s_hi) * (4 * r - s_hi) * MA_u := Nat.div_mul_le_self _ 4
                        calc (((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4) * (480 * CAP_UNIT)
                            = ((((4 * r - s_hi) * (4 * r - s_hi) * MA_u) / 4) * 4) * (120 * CAP_UNIT) := by ring
                          _ ≤ ((4 * r - s_hi) * (4 * r - s_hi) * MA_u) * (120 * CAP_UNIT) :=
                              Nat.mul_le_mul_right _ hdiv4
                          _ = 120 * ((4 * r - s_hi) * (4 * r - s_hi) * (MA_u * CAP_UNIT)) := by ring
                          _ ≤ 120 * ((4 * r - s_hi) * (4 * r - s_hi) * ctx.M) :=
                              Nat.mul_le_mul_left 120 (Nat.mul_le_mul_left _ hM)
                          _ ≤ 120 * (16 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i)) :=
                              Nat.mul_le_mul_left 120 hsqM
                          _ = 1920 * (∑ i ∈ ctx.T, (r - min (ctx.vP i h) r) ^ 2 * ctx.w i) := by ring
                    · exact greedySq4M_blk_sound ctx hWlo_pos hWlo hM hh0 hhb_hi hhj_hi hht_hi hs_hi
                  have hcomb : limBez ≤ evalBALin wB2 bs js ts := by
                    have h1 : sq4M * (480 * CAP_UNIT) ≤ evalBALin wB2 bs js ts :=
                      hsq_lb.trans ((Nat.mul_le_mul_left 1920 hsum_sq).trans (hbent.trans hBA_le))
                    have hmul_eq : limBez = sq4M * (480 * CAP_UNIT) := by dsimp [limBez]; ring
                    exact hmul_eq.le.trans h1
                  exact Nat.not_lt.mpr hcomb hbez
                · rw [ite_eq_right hbez] at hchk; cases hchk
              rw [ite_eq_right htag30] at hchk
              by_cases htag31 : (tag == 31) = true
              · -- tag == 31: !canFitN on q1 with rem_s!
                rw [ite_eq_left htag31] at hchk
                by_cases h31 : (0 < rem_s && !(canFitN b_lo j_lo t_lo MA_u ex_num wG0 alpha_N bs js ts rem_s r)) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h31
                  have hlt := canFitN_sound24k ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
                    hblo hjlo htlo hbhi hjhi hthi hWlo hM (show ts ≤ 4320 by have : T_MAX24000 = 4320 := rfl; omega) hex halpha h31.2
                    hq10 hq1b hq1j hq1t
                  have hge : rem_s * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i q1) r * ctx.w i) :=
                    hrem_lb.trans (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun i hi => by
                      have h1 := hq_vP q1 hq1U hq10 i hi
                      have h2 : r - min (ctx.vP i h) r ≤ r := Nat.sub_le _ _
                      exact Nat.mul_le_mul_right _ (le_min h1 h2)))
                  omega
                · rw [ite_eq_right h31] at hchk; cases hchk
              rw [ite_eq_right htag31] at hchk
              by_cases htag32 : (tag == 32) = true
              · -- tag == 32: R7 kill on `h * q1` (m == 255) or `q1` on `T_{≤ m}` (m < r)!
                rw [ite_eq_left htag32] at hchk
                set Wh_hi := hb_hi + 5 * hj_hi + 9 * ht_hi
                by_cases hm255 : (m == 255) = true
                · rw [ite_eq_left hm255] at hchk
                  by_cases hlt255 : bs + 5 * js + 9 * ts < W_r_need - Wh_hi
                  · -- m == 255: W_r_need ≤ W(h * q1) ≤ Wh_hi + (bs + 5*js + 9*ts)
                    have hhq0 : h * q1 ≠ 0 := mul_ne_zero hh0 hq10
                    have hWr_le : W_r_need ≤ linWeight 1 5 9 (shape4 (h * q1)) := by
                      dsimp only [W_r_need]
                      have hr7 := ctx.vP_r7_W_subset Subset.rfl hhq0 (j := r) (C_W' := W_lo)
                        (fun i hi => ctx.vP_ge_of_mem_symPow i hi r (h * q1) hhq0 ((hU_mem q1 hq1U).2 i hi))
                        (fun g hg0 hall => hWlo.trans (ctx.hg0_min g hg0 hall))
                      omega
                    have hsm := shape4_mul_eq hh0 hq10
                    have hWsum : linWeight 1 5 9 (shape4 (h * q1)) =
                        linWeight 1 5 9 (shape4 h) + linWeight 1 5 9 (shape4 q1) := by
                      unfold linWeight; rw [hsm.1, hsm.2.1, hsm.2.2]; omega
                    have hWh_le : linWeight 1 5 9 (shape4 h) ≤ Wh_hi := by unfold linWeight; omega
                    have hWq_le : linWeight 1 5 9 (shape4 q1) ≤ bs + 5 * js + 9 * ts := by unfold linWeight; omega
                    omega
                  · rw [ite_eq_right hlt255] at hchk; cases hchk
                · rw [ite_eq_right hm255] at hchk
                  by_cases hmr : m < r
                  swap
                  · rw [ite_eq_right hmr] at hchk; cases hchk
                  rw [ite_eq_left hmr] at hchk
                  by_cases hwt : min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))) < MA_u
                  swap
                  · rw [ite_eq_right hwt] at hchk; cases hchk
                  rw [ite_eq_left hwt] at hchk
                  by_cases hltm : bs + 5 * js + 9 * ts <
                      (if r - m == 1 then capInv8000 (MA_u - min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))))
                       else ((r - m) * capInv8000 (MA_u - min ((s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))) (if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1)))) + 1) / 2)
                  swap
                  · rw [ite_eq_right hltm] at hchk; cases hchk
                  -- m < r: split T = T_hi ∪ T_lo (`vP i h ≥ m + 1` vs `vP i h ≤ m`)!
                  set T_hi := ctx.T.filter fun i => m + 1 ≤ ctx.vP i h
                  set T_lo := ctx.T.filter fun i => ctx.vP i h ≤ m
                  set wt1 := (s_hi * MA_u + 4 * m + 3) / (4 * (m + 1))
                  set wt2 := if 2 * hj_hi < m + 1 then 0 else capW8000 ((2 * Wh_hi) / (m + 1))
                  set wt := min wt1 wt2
                  have hwt_lt : wt < MA_u := hwt
                  have hM_split : ctx.mass T_hi + ctx.mass T_lo = ctx.M := by
                    dsimp only [Subcase2bCtx.mass, Subcase2bCtx.M, T_hi, T_lo]
                    have hpart : ctx.T.filter (fun i => ¬ (m + 1 ≤ ctx.vP i h)) =
                        ctx.T.filter (fun i => ctx.vP i h ≤ m) := by
                      ext i; simp only [Finset.mem_filter]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
                    rw [← hpart, Finset.sum_filter_add_sum_filter_not]
                  have hThi_1 : ctx.mass T_hi * MA_u ≤ wt1 * ctx.M := by
                    have hmarkov : 4 * (m + 1) * ctx.mass T_hi ≤ s_hi * ctx.M := by
                      have h1 : (m + 1) * ctx.mass T_hi ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i := by
                        calc (m + 1) * ctx.mass T_hi
                            = ∑ i ∈ T_hi, (m + 1) * ctx.w i := by dsimp [Subcase2bCtx.mass]; rw [Finset.mul_sum]
                          _ ≤ ∑ i ∈ T_hi, min (ctx.vP i h) r * ctx.w i :=
                              Finset.sum_le_sum fun i hi => by
                                have hm1 := (Finset.mem_filter.mp hi).2
                                exact Nat.mul_le_mul_right _ (le_min hm1 (by omega))
                          _ ≤ ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i :=
                              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                      calc 4 * (m + 1) * ctx.mass T_hi = 4 * ((m + 1) * ctx.mass T_hi) := by ring
                        _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
                        _ ≤ s_hi * ctx.M := hs_hi
                    have hceil : s_hi * MA_u ≤ 4 * (m + 1) * wt1 := by
                      dsimp only [wt1]
                      have hdiv := Nat.div_add_mod (s_hi * MA_u + 4 * m + 3) (4 * (m + 1))
                      have hmod := Nat.mod_lt (s_hi * MA_u + 4 * m + 3) (show 0 < 4 * (m + 1) by omega)
                      omega
                    have hmul : (4 * (m + 1)) * (ctx.mass T_hi * MA_u) ≤ (4 * (m + 1)) * (wt1 * ctx.M) := by
                      calc (4 * (m + 1)) * (ctx.mass T_hi * MA_u)
                          = (4 * (m + 1) * ctx.mass T_hi) * MA_u := by ring
                        _ ≤ (s_hi * ctx.M) * MA_u := Nat.mul_le_mul_right MA_u hmarkov
                        _ = (s_hi * MA_u) * ctx.M := by ring
                        _ ≤ (4 * (m + 1) * wt1) * ctx.M := Nat.mul_le_mul_right ctx.M hceil
                        _ = (4 * (m + 1)) * (wt1 * ctx.M) := by ring
                    exact Nat.le_of_mul_le_mul_left hmul (by omega)
                  have hThi_2 : ctx.mass T_hi * MA_u ≤ wt2 * ctx.M := by
                    have htm := ctx.tailMass_mul_le_tailCapU (j := m + 1) (by omega) hWlo hM hh0 hhb_hi hhj_hi hht_hi
                    have hle : tailCapU MA_u hb_hi hj_hi ht_hi (m + 1) ≤ wt2 := by
                      unfold tailCapU; dsimp only [wt2, Wh_hi]
                      split_ifs
                      · exact le_rfl
                      · exact min_le_left _ _
                    exact htm.trans (Nat.mul_le_mul_right ctx.M hle)
                  have hThi_wt : ctx.mass T_hi * MA_u ≤ wt * ctx.M := by
                    dsimp only [wt]; by_cases hle : wt1 ≤ wt2
                    · rw [min_eq_left hle]; exact hThi_1
                    · rw [min_eq_right (le_of_not_ge hle)]; exact hThi_2
                  have hTlo_lb : (MA_u - wt) * CAP_UNIT ≤ ctx.mass T_lo := by
                    have h1 : (MA_u - wt) * ctx.M ≤ ctx.mass T_lo * MA_u := by
                      have hsum : ctx.mass T_hi * MA_u + ctx.mass T_lo * MA_u = MA_u * ctx.M := by
                        rw [← add_mul, hM_split, mul_comm]
                      rw [Nat.sub_mul]; omega
                    have h2 : ((MA_u - wt) * CAP_UNIT) * MA_u ≤ ctx.mass T_lo * MA_u := by
                      calc ((MA_u - wt) * CAP_UNIT) * MA_u
                          = (MA_u - wt) * (MA_u * CAP_UNIT) := by ring
                        _ ≤ (MA_u - wt) * ctx.M := Nat.mul_le_mul_left _ hM
                        _ ≤ ctx.mass T_lo * MA_u := h1
                    exact Nat.le_of_mul_le_mul_right h2 hMA_pos
                  set cw_tm := capInv8000 (MA_u - wt)
                  have hcw_min : ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 → (∀ i ∈ T_lo, g ∈ ctx.P i) →
                      cw_tm ≤ linWeight 1 5 9 (shape4 g) := by
                    intro g hg0 hall
                    by_contra hlt_g
                    have hcap_lt : capW8000 (linWeight 1 5 9 (shape4 g)) < MA_u - wt := by
                      by_contra hge
                      have hinv := capInv8000_le (MA_u - wt) (linWeight 1 5 9 (shape4 g)) (by omega)
                      omega
                    have hg_lt_CW : linWeight 1 5 9 (shape4 g) < ctx.CW := by
                      by_contra hge
                      have h1 : MA_u ≤ capW8000 (linWeight 1 5 9 (shape4 g)) :=
                        capW8000_mono (hWlo.trans (by omega))
                      have h2 : MA_u - wt ≤ MA_u := Nat.sub_le _ _
                      omega
                    have hih := ctx.ih_cap T_lo (Finset.filter_subset _ _) (linWeight 1 5 9 (shape4 g)) hg_lt_CW
                      ⟨g, hg0, hall, le_rfl⟩
                    have hstrict : capW8000 (linWeight 1 5 9 (shape4 g)) * CAP_UNIT < (MA_u - wt) * CAP_UNIT :=
                      Nat.mul_lt_mul_of_pos_right hcap_lt (by decide)
                    have hTlo_le : ctx.mass T_lo ≤ capW8000 (linWeight 1 5 9 (shape4 g)) * CAP_UNIT := hih
                    omega
                  have hq1_Tlo : ∀ i ∈ T_lo, r - m ≤ ctx.vP i q1 := fun i hi => by
                    have hle_m := (Finset.mem_filter.mp hi).2
                    have h1 := hq_vP q1 hq1U hq10 i (Finset.filter_subset _ _ hi)
                    omega
                  set r_tm := r - m
                  have hWf1_le : (if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2) ≤
                      linWeight 1 5 9 (shape4 q1) := by
                    by_cases hrtm1 : r_tm = 1
                    · rw [show (r_tm == 1) = true from beq_iff_eq.mpr hrtm1]; simp only [ite_true]
                      refine hcw_min q1 hq10 fun i hi => ?_
                      have hge := hq1_Tlo i hi
                      by_contra hnm
                      have := ctx.vP_zero_of_not_mem i (Finset.filter_subset _ _ hi) q1 hnm
                      omega
                    · rw [show (r_tm == 1) = false from beq_false_of_ne hrtm1]; simp only [Bool.false_eq_true, ite_false]
                      have hr7 := ctx.vP_r7_W_subset (Finset.filter_subset _ _) hq10 (j := r_tm) (C_W' := cw_tm)
                        hq1_Tlo hcw_min
                      omega
                  have hWq1_le : linWeight 1 5 9 (shape4 q1) ≤ bs + 5 * js + 9 * ts := by unfold linWeight; omega
                  have hltm' : bs + 5 * js + 9 * ts < (if r_tm == 1 then cw_tm else (r_tm * cw_tm + 1) / 2) := hltm
                  omega
              · rw [ite_eq_right htag32] at hchk; cases hchk

private theorem typeAE0Find24k_sound_aux {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num r : ℕ}
    (_hb_lo_pos : 1 ≤ b_lo) (_hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M)
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hfB : f ∈ jetSubmodule24000 k) (hfr : f ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    {e : ℕ} {f_rest : MvPolynomial (Fin 4) k}
    (hfr0 : f_rest ≠ 0) (hndiv : ¬ (ctx.g0 ∣ f_rest)) (hfeq : f = ctx.g0 ^ e * f_rest) :
    ∀ fuel eStart, eStart ≤ e →
      match typeAE0Find24k b_lo j_lo t_lo (1920 * capW8000 W_lo * CAP_UNIT) ex_num
        (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
          (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
        alpha_N r fuel eStart with
      | none => e < eStart + fuel → False
      | some e0 => e0 ≤ e := by
  set MA_u := capW8000 W_lo
  set MA1920 := 1920 * MA_u * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  have hMA_pos : 0 < MA_u := capW8000_pos (by omega)
  have hM_pos : 0 < ctx.M := by
    have : 0 < MA_u * CAP_UNIT := Nat.mul_pos hMA_pos (by decide)
    omega
  have hg0_ch := g0Box_chamber (b_hi := b_hi) (j_hi := j_hi) (t_hi := t_hi) (by omega)
  have hg0_in : InBox (shape4 ctx.g0) g0B := inBox_g0Box hbhi hjhi hthi
  -- Shape bounds of `f = g0 ^ e * f_rest` inside `jetSubmodule24000`
  have hfb : (shape4 f).b ≤ B_MAX24000 := by
    simp only [shape4, MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
    have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
    rw [hg]; exact this
  have hfj : (shape4 f).j ≤ J_MAX24000 := by
    simp only [shape4, MvPolynomial.weightedTotalDegree]
    refine Finset.sup_le fun m hm => ?_
    have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
    have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
      rw [finsupp_weight_old_eq_bridge80, finsupp_weight_oldWeight_eq_bridge80]
    rw [ho]; exact this
  have hft : (shape4 f).t ≤ T_MAX24000 := by
    simp only [shape4, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
  have hsm := shape4_mul_eq (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0
  have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e
  have hrb_e : e * b_lo + (shape4 f_rest).b ≤ B_MAX24000 := by
    have : (shape4 f).b = e * (shape4 ctx.g0).b + (shape4 f_rest).b := by rw [hfeq, hsm.1, hsp.1]
    have := Nat.mul_le_mul_left e hblo; omega
  have hrj_e : e * j_lo + (shape4 f_rest).j ≤ J_MAX24000 := by
    have : (shape4 f).j = e * (shape4 ctx.g0).j + (shape4 f_rest).j := by rw [hfeq, hsm.2.1, hsp.2.1]
    have := Nat.mul_le_mul_left e hjlo; omega
  have hrt_e : e * t_lo + (shape4 f_rest).t ≤ T_MAX24000 := by
    have : (shape4 f).t = e * (shape4 ctx.g0).t + (shape4 f_rest).t := by rw [hfeq, hsm.2.2, hsp.2.2]
    have := Nat.mul_le_mul_left e htlo; omega
  -- Helper: if `e0 = e`, `ok` MUST be `true`!
  have hok_at_e :
      ¬ (r * EX_DEN ≤ e * (EX_DEN + ex_num)) →
      0 < J_MAX24000 - e * j_lo ∧
      (r * EX_DEN - e * (EX_DEN + ex_num)) * MA1920 ≤
        evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) * EX_DEN ∧
      ((List.range 14).all fun k =>
        (r * EX_DEN - e * (EX_DEN + ex_num)) * SCALE_A ≤
          EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo)) = true := by
    intro hnot_sub
    set remE := r * EX_DEN - e * (EX_DEN + ex_num)
    have hremE_pos : 0 < remE := by omega
    have hrem_lb : remE * ctx.M ≤ EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
      have hrM : r * ctx.M ≤ e * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
          ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i := by
        dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hge := ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi)
        rw [hfeq, ctx.vP_mul i hi _ _ (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0, ctx.vP_pow hi ctx.hg0_irred.ne_zero e] at hge
        calc r * ctx.w i ≤ (e * ctx.vP i ctx.g0 + ctx.vP i f_rest) * ctx.w i := Nat.mul_le_mul_right _ hge
          _ = e * (ctx.vP i ctx.g0 * ctx.w i) + ctx.vP i f_rest * ctx.w i := by ring
      have hg0_sum : EX_DEN * (∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) ≤ (EX_DEN + ex_num) * ctx.M := by
        have hdecomp : ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i =
            ctx.M + ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i := by
          dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          zify [hg1]; ring
        rw [hdecomp, mul_add]
        calc EX_DEN * ctx.M + EX_DEN * ∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i
            ≤ EX_DEN * ctx.M + ex_num * ctx.M := Nat.add_le_add_left hex _
          _ = (EX_DEN + ex_num) * ctx.M := by ring
      have hmul := Nat.mul_le_mul_left EX_DEN hrM
      have hsub_le : r * EX_DEN * ctx.M ≤ e * (EX_DEN + ex_num) * ctx.M +
          EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
        calc r * EX_DEN * ctx.M = EX_DEN * (r * ctx.M) := by ring
          _ ≤ e * (EX_DEN * ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.w i) +
              EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by linarith
          _ ≤ e * ((EX_DEN + ex_num) * ctx.M) +
              EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left e hg0_sum) _
          _ = e * (EX_DEN + ex_num) * ctx.M + EX_DEN * (∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by ring
      rw [show remE * ctx.M = r * EX_DEN * ctx.M - e * (EX_DEN + ex_num) * ctx.M by
        dsimp [remE]; rw [Nat.sub_mul]]
      omega
    refine ⟨?_, ?_, ?_⟩
    · by_contra h0; have hrj0 : J_MAX24000 - e * j_lo = 0 := by omega
      have h0 : ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [ctx.vP_eq_zero_of_j_eq_zero hi hfr0 (by omega)]
      have hpos : 0 < remE * ctx.M := Nat.mul_pos hremE_pos hM_pos
      rw [h0, mul_zero] at hrem_lb
      omega
    · by_contra hnot; have hba : evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) * EX_DEN < remE * MA1920 := by omega
      have hrel := isRelPrime_of_irreducible_not_dvd_bridge80 ctx.hg0_irred hndiv
      have hbent := ctx.bent_bound g0B ctx.g0 ctx.hg0_irred ctx.hg0_t_pos ctx.hg0_t_lt ctx.hg0_mem hg0_in
        hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 ctx.g0 f_rest ctx.hg0_irred.ne_zero hfr0 hrel
      have hsum_le : ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i ≤
          ∑ i ∈ ctx.T, ctx.vP i ctx.g0 * ctx.vP i f_rest * ctx.w i :=
        Finset.sum_le_sum fun i hi => by
          have hg1 := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) ctx.hg0_irred.ne_zero
          calc ctx.vP i f_rest * ctx.w i = 1 * ctx.vP i f_rest * ctx.w i := by ring
            _ ≤ ctx.vP i ctx.g0 * ctx.vP i f_rest * ctx.w i :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg1)
      have heval : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 f_rest)) ≤
          evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) := by
        have hch_g0 : InBox (chShape (shape4 ctx.g0)) g0B :=
          ⟨max_le (hbhi.trans (le_max_left _ _)) (hjhi.trans ((le_max_left _ _).trans (le_max_right _ _))),
           hjhi.trans (le_max_left _ _), hthi⟩
        have h1 : B_A g0B (chShape (shape4 ctx.g0)) (chShape (shape4 f_rest)) ≤ B_A g0B (chShape (shape4 f_rest)) g0B := by
          rw [B_A_symm]
          exact B_A_mono_right hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (chShape_chamber (shape4_three_t_le_j _)) hch_g0
        have h2 : B_A g0B (chShape (shape4 f_rest)) g0B = evalBALin wG0 (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t :=
          evalBALin_wG0_eq_bridge80 hg0_ch.1 hg0_ch.2.1 hg0_ch.2.2 (shape4_three_t_le_j f_rest)
        have h3 : evalBALin wG0 (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t ≤
            evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) := by
          unfold evalBALin
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (max_le_max (by omega) (by omega)))
            (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
        exact h1.trans (h2.le.trans h3)
      have h1920 : 1920 * (remE * ctx.M) < 1920 * (remE * ctx.M) := by
        calc 1920 * (remE * ctx.M)
            ≤ (1920 * ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) * EX_DEN := by
              have := Nat.mul_le_mul_left 1920 hrem_lb; linarith
          _ ≤ evalBALin wG0 (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) * EX_DEN :=
              Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 1920 hsum_le).trans (hbent.trans heval))
          _ < remE * MA1920 := hba
          _ = 1920 * (remE * (MA_u * CAP_UNIT)) := by dsimp [MA1920]; ring
          _ ≤ 1920 * (remE * ctx.M) := Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left remE hM)
      omega
    · rw [List.all_eq_true]
      intro k hk_mem
      have hk14 : k < 14 := List.mem_range.mp hk_mem
      rw [decide_eq_true_eq]
      by_contra hnot
      have hsl : EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo) < remE * SCALE_A := by omega
      have hal := halpha f_rest hfr0 hndiv (show (shape4 f_rest).t ≤ 4320 by have : T_MAX24000 = 4320 := rfl; omega) k hk14
      have hsl_m := slopeVal_mono k (b₁ := (shape4 f_rest).b) (b₂ := B_MAX24000 - e * b_lo)
        (j₁ := (shape4 f_rest).j) (j₂ := J_MAX24000 - e * j_lo)
        (t₁ := (shape4 f_rest).t) (t₂ := T_MAX24000 - e * t_lo) (by omega) (by omega) (by omega)
      have hlt : SCALE_A * (remE * ctx.M) < SCALE_A * (remE * ctx.M) := by
        calc SCALE_A * (remE * ctx.M)
            ≤ EX_DEN * (SCALE_A * ∑ i ∈ ctx.T, ctx.vP i f_rest * ctx.w i) := by
              have := Nat.mul_le_mul_left SCALE_A hrem_lb; linarith
          _ ≤ EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t * ctx.M) :=
              Nat.mul_le_mul_left _ hal
          _ ≤ (EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo)) * ctx.M := by
              have h1 := Nat.mul_le_mul_left alpha_N[k]! hsl_m
              calc EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t * ctx.M)
                  = EX_DEN * (alpha_N[k]! * slopeVal k (shape4 f_rest).b (shape4 f_rest).j (shape4 f_rest).t) * ctx.M := by ring
                _ ≤ EX_DEN * (alpha_N[k]! * slopeVal k (B_MAX24000 - e * b_lo) (J_MAX24000 - e * j_lo) (T_MAX24000 - e * t_lo)) * ctx.M :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
                _ = _ := by ring
          _ < (remE * SCALE_A) * ctx.M := Nat.mul_lt_mul_of_pos_right hsl hM_pos
          _ = SCALE_A * (remE * ctx.M) := by ring
      omega
  -- Now induct on `fuel`!
  intro fuel
  induction fuel with
  | zero =>
    intro eStart he_ge
    simp only [typeAE0Find24k]
    intro h1; omega
  | succ m ih =>
    intro eStart he_ge
    unfold typeAE0Find24k
    dsimp only
    have hoob_false : (B_MAX24000 < eStart * b_lo || J_MAX24000 < eStart * j_lo || T_MAX24000 < eStart * t_lo) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
      have h1 := Nat.mul_le_mul_right b_lo he_ge
      have h2 := Nat.mul_le_mul_right j_lo he_ge
      have h3 := Nat.mul_le_mul_right t_lo he_ge
      omega
    rw [hoob_false]; simp only [Bool.false_eq_true, ite_false]
    by_cases heq : eStart = e
    · subst heq
      by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        obtain ⟨h2, h3, h4⟩ := hok_at_e h1
        have hok : ((0 < J_MAX24000 - eStart * j_lo) &&
            ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 ≤
              evalBALin wG0 (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo) * EX_DEN) &&
            ((List.range 14).all fun k =>
              (r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A ≤
                EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨h2, h3⟩, h4⟩
        rw [ite_eq_left hok]
    · by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
      · rw [ite_eq_left h1]; exact he_ge
      · rw [ite_eq_right h1]
        cases hok : ((0 < J_MAX24000 - eStart * j_lo) &&
            ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 ≤
              evalBALin wG0 (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo) * EX_DEN) &&
            ((List.range 14).all fun k =>
              (r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A ≤
                EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := ih (eStart + 1) (by omega)
          cases hrec : typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r m (eStart + 1) with
          | none => rw [hrec] at this; intro h1; exact this (by omega)
          | some e0 => rw [hrec] at this; exact this
        · simp only [↓reduceIte]; exact he_ge

/-- Full soundness of `typeAE0Find`: if `none`, then `dim(B₀ ∩ I^{(r)}) = 0`; if `some e0`,
then `dim(B₀ ∩ I^{(r)}) ≤ min S4_24000 (ambCount24000_ub4_shift (B - e0*b_lo) (J - e0*j_lo) (T - e0*t_lo) (e0*b_lo))`. -/
theorem typeAE0Find24k_dim_bound {b_lo j_lo t_lo b_hi j_hi t_hi W_lo ex_num r : ℕ}
    (hb_lo_pos : 1 ≤ b_lo) (hj_lo_pos : 1 ≤ j_lo) (ht_lo_pos : 1 ≤ t_lo) (hWlo_pos : 1 ≤ W_lo)
    (hblo : b_lo ≤ (shape4 ctx.g0).b) (hjlo : j_lo ≤ (shape4 ctx.g0).j) (htlo : t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ b_hi) (hjhi : (shape4 ctx.g0).j ≤ j_hi) (hthi : (shape4 ctx.g0).t ≤ t_hi)
    (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ ex_num * ctx.M)
    {alpha_N : Array ℕ}
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    match typeAE0Find24k b_lo j_lo t_lo (1920 * capW8000 W_lo * CAP_UNIT) ex_num
      (baLinWeights (mkBAGram (g0Box b_hi j_hi t_hi))
        (g0Box b_hi j_hi t_hi).b (g0Box b_hi j_hi t_hi).j (g0Box b_hi j_hi t_hi).t)
      alpha_N r (r + 1) 0 with
    | none => Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0
    | some e0 =>
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        if e0 == 0 then S4_24000
        else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * b_lo)
          (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (e0 * b_lo)) := by
  set MA1920 := 1920 * capW8000 W_lo * CAP_UNIT
  set g0B := g0Box b_hi j_hi t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  have hS4_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 := by
    have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
    rw [← jetSubmodule24000_finrank (k := k)]
    exact Submodule.finrank_mono inf_le_left
  cases hfind : typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (r + 1) 0 with
  | none =>
    suffices hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ by rw [hbot, finrank_bot]
    rw [eq_bot_iff]
    intro f ⟨hfB, hfr⟩
    by_contra hf0
    obtain ⟨e, f_rest, hfr0, hndiv, hfeq⟩ := exists_pow_mul_not_dvd_bridge80 (ht_lo_pos.trans htlo) f hf0
    have haux := typeAE0Find24k_sound_aux ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq (r + 1) 0 (Nat.zero_le e)
    rw [hfind] at haux
    -- Note if `e > r`, then `r * b_lo ≤ e * b_lo ≤ B_MAX24000` (same for j, t), so at `eStart = r` `typeAE0Find` returns `some r`, contradicting `hfind = none`!
    -- Notice: in `typeAE0Find24k_sound_aux`, when `eStart + fuel > e`, `none` is IMPOSSIBLE!
    -- For `e ≤ r`, `0 + (r + 1) > e`; for `e > r`, at `eStart = r`, `r * EX_DEN ≤ r * (EX_DEN + ex_num)` forces `some r`!
    -- Unified 1-induction proof for both `e ≤ r` and `e > r` (`target = min e r < r + 1`):
    exfalso
    have hfb : (shape4 f).b ≤ B_MAX24000 := by
      simp only [shape4, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
      rw [finsupp_sum_eq_four_bridge80, ← finsupp_weight_grade_eq_bridge80]; exact h1
    have hfj : (shape4 f).j ≤ J_MAX24000 := by
      simp only [shape4, MvPolynomial.weightedTotalDegree]
      refine Finset.sup_le fun m hm => ?_
      have h1 := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
      rw [finsupp_weight_old_eq_bridge80, ← finsupp_weight_oldWeight_eq_bridge80]; exact h1
    have hft : (shape4 f).t ≤ T_MAX24000 := by
      simp only [shape4, MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
    have hsm := shape4_mul_eq (pow_ne_zero e ctx.hg0_irred.ne_zero) hfr0
    have hsp := shape4_pow_eq ctx.hg0_irred.ne_zero e
    have hne_none : ∀ fuel eStart, eStart ≤ min e r → min e r < eStart + fuel →
        typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r fuel eStart ≠ none := by
      intro fuel
      induction fuel with
      | zero => intro _ h1 h2; omega
      | succ n ihn =>
        intro eStart h1 h2
        unfold typeAE0Find24k; dsimp only
        have heS_le_e : eStart ≤ e := h1.trans (min_le_left _ _)
        have hoob_f : (B_MAX24000 < eStart * b_lo || J_MAX24000 < eStart * j_lo || T_MAX24000 < eStart * t_lo) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
          have : (shape4 f).b = e * (shape4 ctx.g0).b + (shape4 f_rest).b := by rw [hfeq, hsm.1, hsp.1]
          have : (shape4 f).j = e * (shape4 ctx.g0).j + (shape4 f_rest).j := by rw [hfeq, hsm.2.1, hsp.2.1]
          have : (shape4 f).t = e * (shape4 ctx.g0).t + (shape4 f_rest).t := by rw [hfeq, hsm.2.2, hsp.2.2]
          have := Nat.mul_le_mul heS_le_e hblo
          have := Nat.mul_le_mul heS_le_e hjlo
          have := Nat.mul_le_mul heS_le_e htlo
          omega
        rw [hoob_f]; simp only [Bool.false_eq_true, ite_false]
        by_cases h1 : r * EX_DEN ≤ eStart * (EX_DEN + ex_num)
        · rw [ite_eq_left h1]; simp
        · rw [ite_eq_right h1]
          cases hok : ((0 < J_MAX24000 - eStart * j_lo) &&
              ((r * EX_DEN - eStart * (EX_DEN + ex_num)) * MA1920 ≤
                evalBALin wG0 (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo) * EX_DEN) &&
              ((List.range 14).all fun k =>
                (r * EX_DEN - eStart * (EX_DEN + ex_num)) * SCALE_A ≤
                  EX_DEN * alpha_N[k]! * slopeVal k (B_MAX24000 - eStart * b_lo) (J_MAX24000 - eStart * j_lo) (T_MAX24000 - eStart * t_lo)))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases heq : eStart = min e r
            · exfalso
              by_cases hmin_r : min e r = r
              · have hr_sub : r * EX_DEN ≤ eStart * (EX_DEN + ex_num) := by
                  rw [heq, hmin_r]; exact Nat.mul_le_mul_left r (Nat.le_add_right _ _)
                exact h1 hr_sub
              · have heS_eq_e : eStart = e := by omega
                have haux1 := typeAE0Find24k_sound_aux ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
                  hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq 1 e le_rfl
                have h1none : typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r 1 e = none := by
                  rw [← heS_eq_e]
                  unfold typeAE0Find24k; dsimp only; rw [hoob_f]; simp only [Bool.false_eq_true, ite_false]
                  rw [ite_eq_right h1, hok]; rfl
                rw [h1none] at haux1
                exact haux1 (by omega)
            · exact ihn (eStart + 1) (by omega) (by omega)
          · simp
    exact hne_none (r + 1) 0 (Nat.zero_le _) (by omega) hfind
  | some e0 =>
    dsimp only
    split_ifs with he0
    · exact hS4_le
    · refine le_min hS4_le ?_
      -- Every `f ∈ jetSubmodule24000 k ⊓ symPowSubmodule T P r` is divisible by `ctx.g0 ^ e0`!
      set W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
      set h0 := ctx.g0 ^ e0
      have hh0_ne : h0 ≠ 0 := pow_ne_zero e0 ctx.hg0_irred.ne_zero
      have hh0_shape := shape4_pow_eq ctx.hg0_irred.ne_zero e0
      have hdvd_W : ∀ f ∈ W, h0 ∣ f := by
        intro f ⟨hfB, hfr⟩
        by_cases hf0 : f = 0
        · subst hf0; exact dvd_zero _
        · obtain ⟨e, f_rest, hfr0, hndiv, hfeq⟩ := exists_pow_mul_not_dvd_bridge80 (ht_lo_pos.trans htlo) f hf0
          have haux := typeAE0Find24k_sound_aux ctx hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hM hex halpha hf0 hfB hfr hfr0 hndiv hfeq (r + 1) 0 (Nat.zero_le e)
          change (match typeAE0Find24k b_lo j_lo t_lo MA1920 ex_num wG0 alpha_N r (r + 1) 0 with
            | none => e < 0 + (r + 1) → False | some e0 => e0 ≤ e) at haux
          rw [hfind] at haux
          exact ⟨ctx.g0 ^ (e - e0) * f_rest, by rw [hfeq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le haux]⟩
      -- Define quotient submodule `Q := { q | h0 * q ∈ W }`
      let Q : Submodule k (MvPolynomial (Fin 4) k) :=
        { carrier := { q | h0 * q ∈ W }
          add_mem' := fun {a b} ha hb => by change h0 * (a + b) ∈ W; rw [mul_add]; exact W.add_mem ha hb
          zero_mem' := by simp
          smul_mem' := fun c {q} hq => by change h0 * (c • q) ∈ W; rw [mul_smul_comm]; exact W.smul_mem c hq }
      have hmap_eq : Q.map (LinearMap.mulLeft k h0) = W := by
        ext f; constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hfW
          obtain ⟨q, rfl⟩ := hdvd_W f hfW
          exact ⟨q, hfW, rfl⟩
      have hmul_inj : Function.Injective (LinearMap.mulLeft k h0) := fun a b hab => mul_left_cancel₀ hh0_ne hab
      have hfin_eq : Module.finrank k W = Module.finrank k Q := by
        rw [← hmap_eq]
        exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (LinearMap.mulLeft k h0) hmul_inj Q).symm
      have hQ_le : Q ≤ jetSubmoduleShift24k k (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (e0 * b_lo) := by
        refine submodule_le_jetSubmoduleShift24k_of_mul_mem hh0_ne
          (by rw [hh0_shape.1]; exact Nat.mul_le_mul_left e0 hblo)
          (by rw [hh0_shape.2.1]; exact Nat.mul_le_mul_left e0 hjlo)
          (by rw [hh0_shape.2.2]; exact Nat.mul_le_mul_left e0 htlo)
          fun q hq => ?_
        have h1 : ∀ m ∈ (h0 * q).support, m ∈ jetExponents24000 := (MvPolynomial.mem_restrictSupport_iff k).mp hq.1
        rw [jetBoxSubmodule24k, MvPolynomial.mem_restrictSupport_iff]
        intro m hm
        have hm8 := h1 m hm
        refine ⟨hm8, ?_, ?_, hm8.2.2.1⟩
        · rw [finsupp_sum_eq_four_bridge80, ← finsupp_weight_grade_eq_bridge80]; exact hm8.1
        · have ho : (m.sum fun i c => i.val * c) = m.weight oldWeight := by
            rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four, finsupp_weight_oldWeight_eq_bridge80]
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega
          rw [ho]; exact hm8.2.1
      have : Module.Finite k (jetSubmoduleShift24k k (B_MAX24000 - e0 * b_lo) (J_MAX24000 - e0 * j_lo) (T_MAX24000 - e0 * t_lo) (e0 * b_lo)) :=
        jetSubmoduleShift24k_finite _ _ _ _
      rw [hfin_eq]
      exact (Submodule.finrank_mono hQ_le).trans (jetSubmoduleShift24k_finrank_le _ _ _ _)

private theorem typeALoop24k_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {tile : TileCert} {W_lo : ℕ}
    (hb_lo_pos : 1 ≤ tile.b_lo) (hj_lo_pos : 1 ≤ tile.j_lo) (ht_lo_pos : 1 ≤ tile.t_lo)
    (hWlo_pos : 1 ≤ W_lo)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (htlo : tile.t_lo ≤ (shape4 ctx.g0).t)
    (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hWlo : W_lo ≤ ctx.CW) (hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M)
    (hex : EX_DEN * (∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1) * ctx.w i) ≤ tile.ex_num * ctx.M)
    (halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (typeALoop24k wSub tile W_lo (1920 * capW8000 W_lo * CAP_UNIT)
        (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
          (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
          (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeALoop24k wSub tile W_lo (1920 * capW8000 W_lo * CAP_UNIT)
          (baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
            (g0Box tile.b_hi tile.j_hi tile.t_hi).b (g0Box tile.b_hi tile.j_hi tile.t_hi).j
            (g0Box tile.b_hi tile.j_hi tile.t_hi).t) fuel r0 acc).1 := by
  set MA1920 := 1920 * capW8000 W_lo * CAP_UNIT
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  set wG0 := baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [typeALoop24k] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold typeALoop24k at hstop ⊢
    dsimp only at hstop ⊢
    have hdim_zero_all : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) = 0 →
        ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
      intro h0
      refine Finset.sum_eq_zero fun r hr => ?_
      have hge := (Finset.mem_Icc.mp hr).1
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
        Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hge))
      omega
    have hwc := wCapCountN24k_sound ctx hwSub hr0 hWlo
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24k wSub r0 W_lo = 0 := beq_iff_eq.mp hwc0
      rw [hdim_zero_all (by omega), add_zero]
    · have hfind := typeAE0Find24k_dim_bound ctx (r := r0) hb_lo_pos hj_lo_pos ht_lo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hM hex halpha
      cases hf : typeAE0Find24k tile.b_lo tile.j_lo tile.t_lo MA1920 tile.ex_num wG0 tile.alpha_N r0 (r0 + 1) 0 with
      | none =>
        rw [hf] at hfind hstop
        rw [hdim_zero_all hfind, add_zero]
      | some e0 =>
        rw [hf] at hfind hstop
        dsimp only at hstop ⊢
        set c0 := if e0 == 0 then S4_24000
                  else min S4_24000 (ambCount24000_ub4_shift (B_MAX24000 - e0 * tile.b_lo)
                    (J_MAX24000 - e0 * tile.j_lo) (T_MAX24000 - e0 * tile.t_lo) (e0 * tile.b_lo))
        have hdim_le : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ min (wCapCountN24k wSub r0 W_lo) c0 :=
          le_min hwc hfind
        split_ifs at hstop ⊢ with hc0
        · have : min (wCapCountN24k wSub r0 W_lo) c0 = 0 := beq_iff_eq.mp hc0
          rw [hdim_zero_all (by omega), add_zero]
        · have hrec := ih (r0 + 1) (acc + min (wCapCountN24k wSub r0 W_lo) c0) (by omega) hstop
          by_cases hleM : r0 ≤ maxOrder24000
          · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            omega
          · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
            have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            rw [hemp2, Finset.sum_empty, add_zero] at hrec
            omega

private theorem bpsMinAt24k_sound (r0 : ℕ) (bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ))
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ cur, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ cur →
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ bpsMinAt r0 bps cur ∧
      bpsMinAt r0 bps cur ≤ cur := by
  induction bps with
  | nil => intro cur hcur; exact ⟨hcur, le_rfl⟩
  | cons bp rest ih =>
    intro cur hcur
    unfold bpsMinAt
    have hrest : ∀ b ∈ rest, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP b.1) ≤ b.2.1 :=
      fun b hb => hbps b (List.mem_cons_of_mem bp hb)
    have hcur' : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤
        (if bp.1 == r0 then min cur bp.2.1 else cur) := by
      split_ifs with heq
      · have hr : bp.1 = r0 := beq_iff_eq.mp heq
        refine le_min hcur ?_
        rw [← hr]; exact hbps bp (List.mem_cons_self ..)
      · exact hcur
    have ⟨h1, h2⟩ := ih hrest _ hcur'
    refine ⟨h1, h2.trans ?_⟩
    split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private theorem typeBLoop24k_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {bps : List (ℕ × ℕ × ℤ × ℤ × List ℕ)} {W_lo : ℕ} (hWlo : W_lo ≤ ctx.CW)
    (hbps : ∀ bp ∈ bps, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1) :
    ∀ fuel r0 cur acc, 1 ≤ r0 →
      (∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ cur) →
      (typeBLoop24k wSub bps W_lo fuel r0 cur acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (typeBLoop24k wSub bps W_lo fuel r0 cur acc).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro r0 cur acc _ hcur hstop
    unfold typeBLoop24k at hstop ⊢
    have hc0 : cur = 0 := beq_iff_eq.mp hstop
    have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 :=
      Finset.sum_eq_zero fun r hr => Nat.eq_zero_of_le_zero ((hcur r (Finset.mem_Icc.mp hr).1).trans hc0.le)
    rw [hz, add_zero]
  | succ m ih =>
    intro r0 cur acc hr0 hcur hstop
    unfold typeBLoop24k at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := wCapCountN24k_sound ctx hwSub hr0 hWlo
    have ⟨hbp_le, _⟩ := bpsMinAt24k_sound ctx r0 bps hbps cur (hcur r0 le_rfl)
    have hcur'_all : ∀ r ≥ r0, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        bpsMinAt r0 bps cur := fun r hr => by
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      exact (Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone hr))).trans hbp_le
    set c := min (bpsMinAt r0 bps cur) (wCapCountN24k wSub r0 W_lo)
    have hdim_r0 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) ≤ c :=
      le_min hbp_le hwc
    split_ifs at hstop ⊢ with hc0
    · have h0 : c = 0 := beq_iff_eq.mp hc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (bpsMinAt r0 bps cur) (acc + c) (by omega)
        (fun r hr => hcur'_all r (by omega)) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

/-- **Master Tile Certificate Soundness (`checkTileCert24k_sound`):**
If `checkTileCert24k wSub b2Tab gOwnRow tile = true` and `shape4 ctx.g0` lies in `tile` with
`capW8000 W_lo * CAP_UNIT ≤ ctx.M` (where `W_lo = min (b_lo + 5*j_lo + 9*t_lo) W_MAX`),
then the total symbolic-power dimension over `1 ≤ r ≤ maxOrder24000` is strictly `< NEED_EFF_2370 = NEED_EFF_2370`! -/
theorem checkTileCert24k_sound
    {wSub : WSubTable} {b2Tab : Array (ℕ × ℕ × ℕ × ℕ)} {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid24k wSub) (hb2Tab : B2TabValid24k b2Tab)
    (hb2_bounds : ∀ i < b2Tab.size,
      b2Tab[i]!.1 ≤ B_MAX24000 ∧ b2Tab[i]!.2.1 ≤ J_MAX24000 ∧ b2Tab[i]!.2.2.1 ≤ T_MAX24000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) gOwnRow)
    (hM : capW8000 (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX) * CAP_UNIT ≤ ctx.M)
    (hchk : checkTileCert24k wSub b2Tab gOwnRow tile = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370 := by
  unfold checkTileCert24k at hchk
  dsimp only at hchk
  have hvalid : ¬ (tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
      tile.t_lo == 0 || tile.t_hi > 22) = true := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hvalid] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hvalid
  have htlo_pos : 1 ≤ tile.t_lo := by omega
  have hthi22 : tile.t_hi ≤ 22 := by omega
  set W_lo := min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_MAX
  set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_MAX]; omega
  have hWlo_le : W_lo ≤ ctx.CW := by
    have : tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; omega
    exact (min_le_left _ _).trans this
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
  have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hgram_ok] at hchk
  have hGeq : tile.gram = mkBAGram g0B := by
    have h1 : (mkBAGram g0B).beq tile.gram = true := by
      cases hb : (mkBAGram g0B).beq tile.gram <;> simp_all
    exact ((BAGram.beq_iff _ _).mp h1).symm
  rw [hGeq] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hex_chk, halpha_chk⟩, hmain_chk⟩ := hchk
  have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
  have halpha : ∀ f : MvPolynomial (Fin 4) k, f ≠ 0 → ¬ (ctx.g0 ∣ f) → (shape4 f).t ≤ 4320 →
      ∀ kIdx < 14, SCALE_A * (∑ i ∈ ctx.T, ctx.vP i f * ctx.w i) ≤
        tile.alpha_N[kIdx]! * slopeVal kIdx (shape4 f).b (shape4 f).j (shape4 f).t * ctx.M :=
    fun f hf0 hndiv hft =>
      checkAlphaAllN_sound24k ctx (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_chk hf0 hndiv hft
  change ∑ r ∈ Finset.Icc 3 maxOrder24000,
    Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370
  split_ifs at hmain_chk with htypeA
  · -- Type A!
    unfold checkTypeAN24k at hmain_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hsum := typeALoop24k_sound ctx hwSub hblo_pos hjlo_pos htlo_pos hWlo_pos
      hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha 4800 3 0 (by omega) hmain_chk.1
    rw [zero_add] at hsum
    exact hsum.trans_lt hmain_chk.2
  · -- Type B!
    unfold checkTypeBN24k at hmain_chk
    dsimp only at hmain_chk
    split_ifs at hmain_chk with hbps_neg
    have hbps_ok : (tile.bps.toList.all fun bp =>
        let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
        (3 ≤ r) &&
        if 0 ≤ b2i then
          let box := b2Tab[b2i.toNat]!
          let dim2 := box.2.2.2 + Nr - S4_24000
          let W_r_need := (r * W_lo + 1) / 2
          (b2i.toNat < b2Tab.size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
          match checkHStream24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
            0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
          | some [] => true
          | _ => false
        else if 0 ≤ subi then
          let box := b2Tab[subi.toNat]!
          (subi.toNat < b2Tab.size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
          !(canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N box.1 box.2.1 box.2.2.1 (4 * r) r)
        else if Nr == 0 then
          !(canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
        else wCapCountN24k wSub r W_lo ≤ Nr) = true := by
      exact Bool.eq_true_of_not_eq_false fun hf => hbps_neg (congrArg (!·) hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
    have hbps_sound : ∀ bp ∈ tile.bps.toList,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
      intro bp hbp
      have hok := List.all_eq_true.mp hbps_ok bp hbp
      dsimp only at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hr1, hbranch⟩ := hok
      set r := bp.1
      set Nr := bp.2.1
      set b2i := bp.2.2.1
      set subi := bp.2.2.2.1
      set ws := bp.2.2.2.2
      by_cases hb2i : 0 ≤ b2i
      · -- Grassmann + UFD GCD splitting + `checkHStream24k_sound`!
        rw [ite_eq_left hb2i] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
        obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
        set box := b2Tab[b2i.toNat]!
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
        have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
        by_contra hgt
        push Not at hgt
        -- `W₂ := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 ⊓ symPowSubmodule T P r` has `finrank W₂ ≥ dim2`!
        set W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
        set B2 := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1
        set W2 := W ⊓ B2
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k) (W := W) (B₂ := B2)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        set dim2 := box.2.2.2 + Nr - S4_24000
        have hW2_dim : dim2 ≤ Module.finrank k W2 := by
          have hW_gt : Nr < Module.finrank k W := hgt
          have hgr' : Module.finrank k W + box.2.2.2 ≤ S4_24000 + Module.finrank k W2 := hgr
          omega
        have hW2_nz : ∃ f ∈ W2, f ≠ 0 := by
          have hne_bot : W2 ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hW2_dim; omega
          by_contra hno; push Not at hno; exact hne_bot (eq_bot_iff.mpr hno)
        -- UFD GCD splitting on `W2` over infinite field `k`!
        obtain ⟨h, hh0, _, hU_dim_eq, hU_cop⟩ := exists_gcd_quotient_submodule W2 hW2_nz
        set U := quotientSubmodule W2 h
        have hU_dim : dim2 ≤ Module.finrank k U := by rw [hU_dim_eq]; exact hW2_dim
        have hU_mem : ∀ q ∈ U, h * q ∈ B2 ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r := fun q hqU =>
          ⟨hqU.2, hqU.1.2⟩
        have hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q' := by
          intro q hqU hq0
          exact exists_coprime_in_submodule_infinite hU_cop hqU hq0
        -- Bounds on `h` at root: `0 ≤ 4*∑ ≤ 4*r*M`, `0 ≤ shape4 h ≤ (box.1, box.2.1, box.2.2.1)`
        have hU_ne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
        obtain ⟨q0, hq0U, hq0_ne⟩ : ∃ q ∈ U, q ≠ 0 := by
          by_contra hno; push Not at hno; exact hU_ne_bot (eq_bot_iff.mpr hno)
        have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ (hU_mem q0 hq0U).1)
        have hsm0 := shape4_mul_eq hh0 hq0_ne
        have hh_le_b : (shape4 h).b ≤ box.1 := by
          have : (shape4 (h * q0)).b = (shape4 h).b + (shape4 q0).b := hsm0.1
          omega
        have hh_le_j : (shape4 h).j ≤ box.2.1 := by
          have : (shape4 (h * q0)).j = (shape4 h).j + (shape4 q0).j := hsm0.2.1
          omega
        have hh_le_t : (shape4 h).t ≤ box.2.2.1 := by
          have : (shape4 (h * q0)).t = (shape4 h).t + (shape4 q0).t := hsm0.2.2
          omega
        have hs_ub : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * r * ctx.M := by
          have h1 : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤ r * ctx.M := by
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
          calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
            _ = 4 * r * ctx.M := by ring
        cases hres : checkHStream24k tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
          r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 ((r * W_lo + 1) / 2)
          0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws.length ws with
        | none => rw [hres] at hstream; cases hstream
        | some rest =>
          exact checkHStream24k_sound ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex halpha hr1 (by omega)
            hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
            ws.length 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 ws rest hres
            (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
      rw [ite_eq_right hb2i] at hbranch
      by_cases hsubi : 0 ≤ subi
      · -- Sub-box `canFitN = false` kill!
        rw [ite_eq_left hsubi] at hbranch
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
        obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf⟩ := hbranch
        set box := b2Tab[subi.toNat]!
        have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
        have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
        have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
            jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 = ⊥ := by
          rw [eq_bot_iff]
          intro f ⟨⟨_, hfr⟩, hfb⟩
          by_contra hf0
          have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ hfb)
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf
            hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by
                have hvi := ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi)
                rw [min_eq_right hvi]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hgr := grassmann_inf_finrank (B₀ := jetSubmodule24000 k)
          (W := jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r)
          (B₂ := jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1)
          inf_le_left (jetBoxSubmodule24k_le_jetSubmodule24000 _ _ _)
        rw [hdisj, finrank_bot, add_zero, jetSubmodule24000_finrank, jetBoxSubmodule24k_finrank, ← hbox_card] at hgr
        omega
      rw [ite_eq_right hsubi] at hbranch
      by_cases hNr0 : (Nr == 0) = true
      · -- `Nr == 0` full-box `canFitN = false` kill!
        rw [ite_eq_left hNr0] at hbranch
        have hcf : canFitN tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
            B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r = false := by
          simpa [Bool.not_eq_true'] using hbranch
        have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
          rw [eq_bot_iff]
          intro f ⟨hfB, hfr⟩
          by_contra hf0
          have hfb : (shape4 f).b ≤ B_MAX24000 := by
            simp only [shape4, MvPolynomial.totalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).1
            have hg : m.sum (fun _ e => e) = m.weight gradeWeight := by
              simp [Finsupp.weight_apply, Finsupp.sum_fintype, gradeWeight, Fin.sum_univ_four]
            rw [hg]; exact this
          have hfj : (shape4 f).j ≤ J_MAX24000 := by
            simp only [shape4, MvPolynomial.weightedTotalDegree]
            refine Finset.sup_le fun m hm => ?_
            have := ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.1
            have ho : Finsupp.weight (fun i : Fin 4 => i.val) m = m.weight oldWeight := by
              rw [finsupp_weight_old_eq_bridge80, finsupp_weight_oldWeight_eq_bridge80]
            rw [ho]; exact this
          have hft : (shape4 f).t ≤ T_MAX24000 := by
            simp only [shape4, MvPolynomial.degreeOf_eq_sup]
            exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
          have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
            hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
          have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
            have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
              dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => by
                rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
            calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
              _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
          omega
        rw [hbot, finrank_bot]; exact Nat.zero_le _
      · -- Fallback `wCapCountN24k wSub r W_lo ≤ Nr`
        rw [ite_eq_right hNr0] at hbranch
        exact (wCapCountN24k_sound ctx hwSub (by omega) hWlo_le).trans (of_decide_eq_true hbranch)
    have hS4_all : ∀ r ≥ 3, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ S4_24000 := by
      intro r _
      have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
      rw [← jetSubmodule24000_finrank (k := k)]
      exact Submodule.finrank_mono inf_le_left
    have hsum := typeBLoop24k_sound ctx hwSub hWlo_le hbps_sound 1500 3 S4_24000 0 (by omega) hS4_all hmain_chk.1
    rw [zero_add] at hsum
    exact hsum.trans_lt hmain_chk.2



/-! ### Theorem 6.8: `branch1_kill_sound24k` (`r ≥ 3` against `NEED_EFF_2370`) -/

private theorem checkBranch1Kill24kLoop_sound {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) :
    ∀ fuel r0 acc, 1 ≤ r0 →
      (checkBranch1Kill24kLoop wSub CW_kill fuel r0 acc).2 = true →
      acc + ∑ r ∈ Finset.Icc r0 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
        (checkBranch1Kill24kLoop wSub CW_kill fuel r0 acc).1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkBranch1Kill24kLoop] at h
  | succ m ih =>
    intro r0 acc hr0 hstop
    unfold checkBranch1Kill24kLoop at hstop ⊢
    dsimp only at hstop ⊢
    have hwc := wCapCountN24k_sound ctx hwSub hr0 hCW
    split_ifs at hstop ⊢ with hwc0
    · have h0 : wCapCountN24k wSub r0 CW_kill = 0 := beq_iff_eq.mp hwc0
      have hz : ∑ r ∈ Finset.Icc r0 maxOrder24000,
          Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
        have hmono : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤
            Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r0) :=
          Submodule.finrank_mono (inf_le_inf_left _ (ctx.symPowSubmodule_antitone (Finset.mem_Icc.mp hr).1))
        omega
      rw [hz, add_zero]
    · have hrec := ih (r0 + 1) (acc + wCapCountN24k wSub r0 CW_kill) (by omega) hstop
      by_cases hleM : r0 ≤ maxOrder24000
      · have hsplit : Finset.Icc r0 maxOrder24000 = insert r0 (Finset.Icc (r0 + 1) maxOrder24000) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        omega
      · have hemp : Finset.Icc r0 maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        have hemp2 : Finset.Icc (r0 + 1) maxOrder24000 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        rw [hemp2, Finset.sum_empty, add_zero] at hrec
        omega

theorem branch1_kill_sound24k {wSub : WSubTable} (hwSub : WSubValid24k wSub)
    {CW_kill : ℕ} (hCW : CW_kill ≤ ctx.CW) (hchk : checkBranch1Kill24k wSub CW_kill = true) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370 := by
  unfold checkBranch1Kill24k at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsum := checkBranch1Kill24kLoop_sound ctx hwSub hCW 1500 3 0 (by omega) hchk.1
  rw [zero_add] at hsum
  exact hsum.trans_lt hchk.2

/-- 2-line corollary: `< NEED_EFF_2370` (`layerNeed24000 - 4 * S4_24000`) on `Icc 3 maxOrder24000`
implies `< layerNeed24000 - 2 * symCount24000` on `Icc 1 maxOrder24000`
(since `r = 1, 2` each have `finrank ≤ S4_24000`). -/
theorem sum_Icc1_lt_of_sum_Icc3_lt
    (h3 : ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_2370) :
    ∑ r ∈ Finset.Icc 1 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) <
      layerNeed24000 - 2 * symCount24000 := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  have h1 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP 1) ≤ S4_24000 := by
    rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
  have h2 : Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP 2) ≤ S4_24000 := by
    rw [← jetSubmodule24000_finrank (k := k)]; exact Submodule.finrank_mono inf_le_left
  have h3m : 3 ≤ maxOrder24000 := by decide
  have hsp : Finset.Icc 1 maxOrder24000 = insert 1 (insert 2 (Finset.Icc 3 maxOrder24000)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hneed : NEED_EFF_2370 + 2 * S4_24000 = layerNeed24000 - 2 * symCount24000 := by decide
  omega

end Sound24k

end

end Koala6978.Jet4.Subcase2bSound24k
