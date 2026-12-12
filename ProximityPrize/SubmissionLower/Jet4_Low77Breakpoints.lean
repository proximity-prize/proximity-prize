import ProximityPrize.SubmissionLower.Jet4_Low77Alpha
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V4
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Subcase2bSound24k_V4
open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_Alpha
open K1_13 (Shape InBox)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open Koala6978.Jet4.Row4Bank24000 (cap24000 maxOrder24000 layerNeed24000 symCount24000)
open scoped BigOperators

private theorem ble_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h

private theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin; cases h : Nat.ble a b
  · have hgt : b < a := ble_false_lt h
    simp [Nat.min_eq_right (le_of_lt hgt)]
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.min_eq_left hle]

private theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax; cases h : Nat.ble a b
  · have hgt : b < a := ble_false_lt h
    simp [Nat.max_eq_left (le_of_lt hgt)]
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.max_eq_right hle]

private theorem baLinWeightsFast_eq (G : BAGram) (qb qj qt : ℕ) :
    baLinWeightsFast G qb qj qt = baLinWeights G qb qj qt := by
  unfold baLinWeightsFast baLinWeights; simp only [nmax_eq, nmin_eq]; rfl

theorem breakpoint_bound_77 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    {unpack : List ℕ → List ℕ} {t34Top32 : ℕ → ℕ}
    {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} {b2F : ℕ → ℕ × ℕ × ℕ × ℕ} {b2Size : ℕ}
    {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid24kF wSubF) (hb2Tab : B2TabValid24kF b2F b2Size)
    (hb2_bounds : ∀ i < b2Size,
      (b2F i).1 ≤ B_MAX24000 ∧ (b2F i).2.1 ≤ J_MAX24000 ∧ (b2F i).2.2.1 ≤ T_MAX24000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_CAP_EFF_MAX) gOwnRow)
    (hM_cap : capW24k ctx.CW * CAP_UNIT ≤ ctx.M)
    (htypeA : tile.isTypeA = false)
    (hchk : checkTileCert24kV4 unpack t34Top32 wSubF b2F b2Size gOwnRow tile = true) :
    ∀ bp ∈ tile.bps.toList,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
  unfold checkTileCert24kV4 at hchk; dsimp only at hchk
  have hvalid : ¬ (tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
      tile.t_lo == 0 || tile.t_hi > 22) = true := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hvalid] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hvalid
  have htlo_pos : 1 ≤ tile.t_lo := by omega
  have hthi22 : tile.t_hi ≤ 22 := by omega
  simp only [nmin_eq, baLinWeightsFast_eq] at hchk
  set W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  set W_lo := min W_raw W_CAP_EFF_MAX
  set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_raw, W_CAP_EFF_MAX]; omega
  have hWlo_551 : W_lo ≤ W_CAP_EFF_MAX := min_le_right _ _
  have hWraw_le : W_raw ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; dsimp [W_raw]; omega
  have hWlo_le : W_lo ≤ ctx.CW := (min_le_left _ _).trans hWraw_le
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
  have hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M :=
    (Nat.mul_le_mul_right _ (capW8000_le_capW24k_of_le_551 hWlo_551 hWlo_le)).trans hM_cap
  have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hgram_ok] at hchk
  have hGeq : tile.gram = mkBAGram g0B := by
    have h1 : (mkBAGram g0B).beq tile.gram = true := by
      cases hb : (mkBAGram g0B).beq tile.gram
      · exfalso; exact hgram_ok (by simp [hb])
      · rfl
    exact ((BAGram.beq_iff _ _).mp h1).symm
  rw [hGeq] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hex_fast, halpha_fast⟩, hmain_chk⟩ := hchk
  have hex_chk : checkExNumN W_lo W_hi tile.t_lo g0B (mkBAGram g0B) tile.ex_num = true :=
    checkExNumNFast_imp hex_fast
  rw [capW8000F_eq] at halpha_fast hmain_chk
  obtain ⟨hsz_a, hak_pos, halpha⟩ :=
    checkAlphaAllN24kFast_sound ctx (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_fast
  have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
  rw [ite_eq_right (by simp [htypeA])] at hmain_chk
  unfold checkTypeBN24kV4 at hmain_chk; dsimp only at hmain_chk
  split_ifs at hmain_chk with hbps_neg
  have hbps_ok : (tile.bps.toList.all fun bp =>
      let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
      (3 ≤ r) &&
      if 0 ≤ b2i then
        let box := b2F b2i.toNat
        let dim2 := box.2.2.2 + Nr - S4_24000
        let W_r_need := (r * W_lo + 1) / 2
        (b2i.toNat < b2Size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
        match checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N (Alpha14.ofList tile.alpha_N.toList)
            (mkFarkasTab tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
              (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList))
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
            65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
        | some _ => true
        | none => false
      else if 0 ≤ subi then
        let box := b2F subi.toNat
        (subi.toNat < b2Size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
        !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
          box.1 box.2.1 box.2.2.1 (4 * r) r)
      else if Nr == 0 then
        !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
          B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
      else wCapCountN24kF wSubF r W_raw ≤ Nr) = true :=
    Bool.eq_true_of_not_eq_false fun hf => hbps_neg (congrArg (!·) hf)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain_chk
  have hbps_sound : ∀ bp ∈ tile.bps.toList,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
    intro bp hbp
    have hok := List.all_eq_true.mp hbps_ok bp hbp
    dsimp only at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hr1, hbranch⟩ := hok
    set r := bp.1; set Nr := bp.2.1; set b2i := bp.2.2.1; set subi := bp.2.2.2.1; set ws := bp.2.2.2.2
    by_cases hb2i : 0 ≤ b2i
    · rw [ite_eq_left hb2i] at hbranch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
      obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
      set box := b2F b2i.toNat
      have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
      have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
      by_contra hgt; push Not at hgt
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
      obtain ⟨h, hh0, _, hU_dim_eq, hU_cop⟩ := exists_gcd_quotient_submodule W2 hW2_nz
      set U := quotientSubmodule W2 h
      have hU_dim : dim2 ≤ Module.finrank k U := by rw [hU_dim_eq]; exact hW2_dim
      have hU_mem : ∀ q ∈ U, h * q ∈ B2 ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r := fun q hqU => ⟨hqU.2, hqU.1.2⟩
      have hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q' := fun q hqU hq0 =>
        exists_coprime_in_submodule_infinite hU_cop hqU hq0
      have hU_ne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
      obtain ⟨q0, hq0U, hq0_ne⟩ : ∃ q ∈ U, q ≠ 0 := by
        by_contra hno; push Not at hno; exact hU_ne_bot (eq_bot_iff.mpr hno)
      have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ (hU_mem q0 hq0U).1)
      have hsm0 := shape4_mul_eq hh0 hq0_ne
      have hh_le_b : (shape4 h).b ≤ box.1 := by have := hsm0.1; omega
      have hh_le_j : (shape4 h).j ≤ box.2.1 := by have := hsm0.2.1; omega
      have hh_le_t : (shape4 h).t ≤ box.2.2.1 := by have := hsm0.2.2; omega
      have hs_ub : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * r * ctx.M := by
        have h1 : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤ r * ctx.M := by
          dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
        calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
          _ = 4 * r * ctx.M := by ring
      cases hres : checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
          (Alpha14.ofList tile.alpha_N.toList)
          (mkFarkasTab tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList))
          r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 ((r * W_lo + 1) / 2)
          65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
      | none => rw [hres] at hstream; cases hstream
      | some out =>
        exact checkBC8_sound ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
          hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex hsz_a hak_pos halpha hr1 (by omega)
          hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
          65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) out hres
          (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
    rw [ite_eq_right hb2i] at hbranch
    by_cases hsubi : 0 ≤ subi
    · rw [ite_eq_left hsubi] at hbranch
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
      obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf_fast⟩ := hbranch
      have hcf := canFitN_eq_false_of_canFitN24k (canFitN24k_false_of_fast hsz_a hcf_fast)
      set box := b2F subi.toNat
      have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
      have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
      have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
          jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 = ⊥ := by
        rw [eq_bot_iff]; intro f ⟨⟨_, hfr⟩, hfb⟩; by_contra hf0
        have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ hfb)
        have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
          hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
        have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
          have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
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
    · rw [ite_eq_left hNr0] at hbranch
      have hcf_fast : canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
          B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r = false := by simpa [Bool.not_eq_true'] using hbranch
      have hcf := canFitN_eq_false_of_canFitN24k (canFitN24k_false_of_fast hsz_a hcf_fast)
      have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
        rw [eq_bot_iff]; intro f ⟨hfB, hfr⟩; by_contra hf0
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
            simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]
          rw [ho]; exact this
        have hft : (shape4 f).t ≤ T_MAX24000 := by
          simp only [shape4, MvPolynomial.degreeOf_eq_sup]
          exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
        have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
          hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
        have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
          have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
            dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
          calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
            _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
        omega
      rw [hbot, finrank_bot]; exact Nat.zero_le _
    · rw [ite_eq_right hNr0] at hbranch
      rw [wCapCountN24kF_eq] at hbranch
      exact (wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) (by omega) hWraw_le).trans (of_decide_eq_true hbranch)
  exact hbps_sound

theorem root_rates_77 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    {unpack : List ℕ → List ℕ} {t34Top32 : ℕ → ℕ}
    {wSubF : ℕ → ℕ × ℕ × ℕ × ℕ} {b2F : ℕ → ℕ × ℕ × ℕ × ℕ} {b2Size : ℕ}
    {gOwnRow : Array ℕ} {tile : TileCert}
    (hwSub : WSubValid24kF wSubF) (hb2Tab : B2TabValid24kF b2F b2Size)
    (hb2_bounds : ∀ i < b2Size,
      (b2F i).1 ≤ B_MAX24000 ∧ (b2F i).2.1 ≤ J_MAX24000 ∧ (b2F i).2.2.1 ≤ T_MAX24000)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo)
    (hgOwn : GOwnRowValid24k ctx.T ctx.w ctx.vP (min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_CAP_EFF_MAX) gOwnRow)
    (hM_cap : capW24k ctx.CW * CAP_UNIT ≤ ctx.M)
    (hchk : checkTileCert24kV4 unpack t34Top32 wSubF b2F b2Size gOwnRow tile = true) :
    Koala6977.Low.Alpha.Rates ctx tile.ex_num tile.alpha_N := by
  unfold checkTileCert24kV4 at hchk; dsimp only at hchk
  have hvalid : ¬ (tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo ||
      tile.t_lo == 0 || tile.t_hi > 22) = true := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hvalid] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt] at hvalid
  have htlo_pos : 1 ≤ tile.t_lo := by omega
  have hthi22 : tile.t_hi ≤ 22 := by omega
  simp only [nmin_eq, baLinWeightsFast_eq] at hchk
  set W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  set W_lo := min W_raw W_CAP_EFF_MAX
  set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_raw, W_CAP_EFF_MAX]; omega
  have hWlo_551 : W_lo ≤ W_CAP_EFF_MAX := min_le_right _ _
  have hWraw_le : W_raw ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; dsimp [W_raw]; omega
  have hWlo_le : W_lo ≤ ctx.CW := (min_le_left _ _).trans hWraw_le
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
  have hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M :=
    (Nat.mul_le_mul_right _ (capW8000_le_capW24k_of_le_551 hWlo_551 hWlo_le)).trans hM_cap
  have hgram_ok : ¬ ((!(mkBAGram g0B).beq tile.gram) = true) := by
    intro h; rw [ite_eq_left h] at hchk; simp at hchk
  rw [ite_eq_right hgram_ok] at hchk
  have hGeq : tile.gram = mkBAGram g0B := by
    have h1 : (mkBAGram g0B).beq tile.gram = true := by
      cases hb : (mkBAGram g0B).beq tile.gram
      · exfalso; exact hgram_ok (by simp [hb])
      · rfl
    exact ((BAGram.beq_iff _ _).mp h1).symm
  rw [hGeq] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hex_fast, halpha_fast⟩, hmain_chk⟩ := hchk
  have hex_chk : checkExNumN W_lo W_hi tile.t_lo g0B (mkBAGram g0B) tile.ex_num = true :=
    checkExNumNFast_imp hex_fast
  rw [capW8000F_eq] at halpha_fast hmain_chk
  obtain ⟨hsz_a, hak_pos, halpha⟩ :=
    checkAlphaAllN24kFast_sound ctx (by omega) hWlo_pos hbhi hjhi hthi hM hgOwn halpha_fast
  have hex := ctx.checkExNumN_sound htlo_pos htlo hbhi hjhi hthi hthi22 hWlo_pos hWlo_le hWhi_ge hM hex_chk
  exact ⟨hex,halpha⟩
open Koala6978.Jet4.Subcase2bTables24k
theorem single_bound_77 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (tile : TileCert) (bp : ℕ × ℕ × ℤ × ℤ × List ℕ)
    (hblo : tile.b_lo ≤ (shape4 ctx.g0).b) (hbhi : (shape4 ctx.g0).b ≤ tile.b_hi)
    (hjlo : tile.j_lo ≤ (shape4 ctx.g0).j) (hjhi : (shape4 ctx.g0).j ≤ tile.j_hi)
    (htlo : tile.t_lo ≤ (shape4 ctx.g0).t) (hthi : (shape4 ctx.g0).t ≤ tile.t_hi)
    (hblo_pos : 1 ≤ tile.b_lo) (hjlo_pos : 1 ≤ tile.j_lo) (htlo_pos : 1 ≤ tile.t_lo)
    (hM_cap : capW24k ctx.CW * CAP_UNIT ≤ ctx.M)
    (hrates : Koala6977.Low.Alpha.Rates ctx tile.ex_num tile.alpha_N)
    (hsz_a : tile.alpha_N.size=14) (hak_pos : ∀ i<14,0<tile.alpha_N[i]!)
    (hgram : tile.gram = mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi))
    (check : checkBp24k tile bp=true) :
    Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP bp.1) ≤ bp.2.1 := by
  let b2F := b2Tree24k
  let wSubF := wSubTree24k
  let b2Size := b2Size24k
  let t34Top32 := t34Top32_24k
  let unpack := @id (List Nat)
  have hwSub := wSubTree24k_valid
  have hb2Tab := b2Tree24k_valid
  have hb2_bounds := b2Tree24k_bounds
  have hex := hrates.excess
  have halpha := hrates.slopes
  set W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  set W_lo := min W_raw W_CAP_EFF_MAX
  set W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  set g0B := g0Box tile.b_hi tile.j_hi tile.t_hi
  have hWlo_pos : 1 ≤ W_lo := by dsimp [W_lo, W_raw, W_CAP_EFF_MAX]; omega
  have hWlo_551 : W_lo ≤ W_CAP_EFF_MAX := min_le_right _ _
  have hWraw_le : W_raw ≤ ctx.CW := by unfold Subcase2bCtx.CW linWeight; dsimp [W_raw]; omega
  have hWlo_le : W_lo ≤ ctx.CW := (min_le_left _ _).trans hWraw_le
  have hWhi_ge : ctx.CW ≤ W_hi := by unfold Subcase2bCtx.CW linWeight; omega
  have hM : capW8000 W_lo * CAP_UNIT ≤ ctx.M :=
    (Nat.mul_le_mul_right _ (capW8000_le_capW24k_of_le_551 hWlo_551 hWlo_le)).trans hM_cap
  have hok : ((let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
      (3 ≤ r) &&
      if 0 ≤ b2i then
        let box := b2F b2i.toNat
        let dim2 := box.2.2.2 + Nr - S4_24000
        let W_r_need := (r * W_lo + 1) / 2
        (b2i.toNat < b2Size) && (S4_24000 + 2 ≤ box.2.2.2 + Nr) &&
        match checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num (mkBAGram g0B)
            (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N (Alpha14.ofList tile.alpha_N.toList)
            (mkFarkasTab tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
              (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList))
            r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 W_r_need
            65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
        | some _ => true
        | none => false
      else if 0 ≤ subi then
        let box := b2F subi.toNat
        (subi.toNat < b2Size) && (S4_24000 - box.2.2.2 ≤ Nr) &&
        !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
          box.1 box.2.1 box.2.2.1 (4 * r) r)
      else if Nr == 0 then
        !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
          (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
          B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r)
      else wCapCountN24kF wSubF r W_raw ≤ Nr)) = true := by
    unfold checkBp24k at check
    rw [hgram] at check
    simp only [nmin_eq,baLinWeightsFast_eq,capW8000F_eq,W_lo,W_raw,g0B,b2F,b2Size,t34Top32,unpack,wSubF] at check ⊢
    generalize baLinWeights (mkBAGram (g0Box tile.b_hi tile.j_hi tile.t_hi)) (g0Box tile.b_hi tile.j_hi tile.t_hi).b
      (g0Box tile.b_hi tile.j_hi tile.t_hi).j (g0Box tile.b_hi tile.j_hi tile.t_hi).t = weights at check ⊢
    rcases weights with ⟨x,y,z⟩
    exact check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hr1, hbranch⟩ := hok
  set r := bp.1; set Nr := bp.2.1; set b2i := bp.2.2.1; set subi := bp.2.2.2.1; set ws := bp.2.2.2.2
  by_cases hb2i : 0 ≤ b2i
  · rw [ite_eq_left hb2i] at hbranch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    obtain ⟨⟨hb2_lt, hdim_ge2⟩, hstream⟩ := hbranch
    set box := b2F b2i.toNat
    have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab b2i.toNat hb2_lt
    have ⟨hB2b, hB2j, hB2t⟩ := hb2_bounds b2i.toNat hb2_lt
    by_contra hgt; push Not at hgt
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
    obtain ⟨h, hh0, _, hU_dim_eq, hU_cop⟩ := exists_gcd_quotient_submodule W2 hW2_nz
    set U := quotientSubmodule W2 h
    have hU_dim : dim2 ≤ Module.finrank k U := by rw [hU_dim_eq]; exact hW2_dim
    have hU_mem : ∀ q ∈ U, h * q ∈ B2 ∧ h * q ∈ symPowSubmodule ctx.T ctx.P ctx.hP r := fun q hqU => ⟨hqU.2, hqU.1.2⟩
    have hU_coprime : ∀ q ∈ U, q ≠ 0 → ∃ q' ∈ U, q' ≠ 0 ∧ IsRelPrime q q' := fun q hqU hq0 =>
      exists_coprime_in_submodule_infinite hU_cop hqU hq0
    have hU_ne_bot : U ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hU_dim; omega
    obtain ⟨q0, hq0U, hq0_ne⟩ : ∃ q ∈ U, q ≠ 0 := by
      by_contra hno; push Not at hno; exact hU_ne_bot (eq_bot_iff.mpr hno)
    have hhq0 := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ (hU_mem q0 hq0U).1)
    have hsm0 := shape4_mul_eq hh0 hq0_ne
    have hh_le_b : (shape4 h).b ≤ box.1 := by have := hsm0.1; omega
    have hh_le_j : (shape4 h).j ≤ box.2.1 := by have := hsm0.2.1; omega
    have hh_le_t : (shape4 h).t ≤ box.2.2.1 := by have := hsm0.2.2; omega
    have hs_ub : 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * r * ctx.M := by
      have h1 : ∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i ≤ r * ctx.M := by
        dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (min_le_right _ _)
      calc 4 * (∑ i ∈ ctx.T, min (ctx.vP i h) r * ctx.w i) ≤ 4 * (r * ctx.M) := Nat.mul_le_mul_left 4 h1
        _ = 4 * r * ctx.M := by ring
    cases hres : checkBC8 t34Top32 tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
        (mkBAGram g0B) (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) tile.alpha_N
        (Alpha14.ofList tile.alpha_N.toList)
        (mkFarkasTab tile.b_lo tile.j_lo tile.t_lo (capW8000 W_lo) tile.ex_num
          (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList))
        r dim2 box.2.2.2 box.1 box.2.1 box.2.2.1 ((r * W_lo + 1) / 2)
        65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) with
    | none => rw [hres] at hstream; cases hstream
    | some out =>
      exact checkBC8_sound ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hWlo_le hM hex hsz_a hak_pos halpha hr1 (by omega)
        hbox_card hB2b hB2j hB2t hh0 hU_dim hU_mem hU_coprime
        65536 0 (4 * r) 0 box.1 0 box.2.1 0 box.2.2.1 (unpack ws) out hres
        (by simp) hs_ub (Nat.zero_le _) hh_le_b (Nat.zero_le _) hh_le_j (Nat.zero_le _) hh_le_t le_rfl
  rw [ite_eq_right hb2i] at hbranch
  by_cases hsubi : 0 ≤ subi
  · rw [ite_eq_left hsubi] at hbranch
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hbranch
    obtain ⟨⟨hsub_lt, hNr_ge⟩, hcf_fast⟩ := hbranch
    have hcf := canFitN_eq_false_of_canFitN24k (canFitN24k_false_of_fast hsz_a hcf_fast)
    set box := b2F subi.toNat
    have hbox_card : box.2.2.2 = ambCount24000 box.1 box.2.1 box.2.2.1 := hb2Tab subi.toNat hsub_lt
    have ⟨_, _, hB2t⟩ := hb2_bounds subi.toNat hsub_lt
    have hdisj : (jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ⊓
        jetBoxSubmodule24k k box.1 box.2.1 box.2.2.1 = ⊥ := by
      rw [eq_bot_iff]; intro f ⟨⟨_, hfr⟩, hfb⟩; by_contra hf0
      have hbox_f := mem_box4Submodule_iff.mp (jetBoxSubmodule24k_le_box4 _ _ _ hfb)
      have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by omega) hex halpha hcf hf0 hbox_f.1 hbox_f.2.1 hbox_f.2.2
      have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
        have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
          dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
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
  · rw [ite_eq_left hNr0] at hbranch
    have hcf_fast : canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_lo (capW8000 W_lo) tile.ex_num
        (baLinWeights (mkBAGram g0B) g0B.b g0B.j g0B.t) (Alpha14.ofList tile.alpha_N.toList)
        B_MAX24000 J_MAX24000 T_MAX24000 (4 * r) r = false := by simpa [Bool.not_eq_true'] using hbranch
    have hcf := canFitN_eq_false_of_canFitN24k (canFitN24k_false_of_fast hsz_a hcf_fast)
    have hbot : jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r = ⊥ := by
      rw [eq_bot_iff]; intro f ⟨hfB, hfr⟩; by_contra hf0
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
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, oldWeight, Fin.sum_univ_four]
        rw [ho]; exact this
      have hft : (shape4 f).t ≤ T_MAX24000 := by
        simp only [shape4, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => ((MvPolynomial.mem_restrictSupport_iff k).mp hfB hm).2.2.1
      have hlt := canFitN_sound24k ctx hblo_pos hjlo_pos htlo_pos hWlo_pos
        hblo hjlo htlo hbhi hjhi hthi hWlo_le hM (by decide) hex halpha hcf hf0 hfb hfj hft
      have hge : 4 * r * ctx.M ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := by
        have h1 : r * ctx.M ≤ ∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i := by
          dsimp only [Subcase2bCtx.M, Subcase2bCtx.mass]; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i hi => by rw [min_eq_right (ctx.vP_ge_of_mem_symPow i hi r f hf0 (hfr i hi))]
        calc 4 * r * ctx.M = 4 * (r * ctx.M) := by ring
          _ ≤ 4 * (∑ i ∈ ctx.T, min (ctx.vP i f) r * ctx.w i) := Nat.mul_le_mul_left 4 h1
      omega
    rw [hbot, finrank_bot]; exact Nat.zero_le _
  · rw [ite_eq_right hNr0] at hbranch
    rw [wCapCountN24kF_eq] at hbranch
    exact (wCapCountN24k_sound ctx (mkWSubTable_valid hwSub) (by omega) hWraw_le).trans (of_decide_eq_true hbranch)
end Koala6978.Jet4.Subcase2bSound24k_V4
