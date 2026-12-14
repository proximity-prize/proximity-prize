import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_0
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_1
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_2
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_3
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_4
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_5
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_6
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_7
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_8
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_9
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_10
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_11
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_12
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_13
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_14
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_15
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_16
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_17
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_18
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_19
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_20
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_21
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_22
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_23
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_24
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_25
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_26
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_27
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_28
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_29
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_30
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCert24k_31

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bCertCover24k

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_V4 Koala6978.Jet4.Subcase2bTables24k
open K1_13 (Shape InBox)
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000)

theorem branch1_kill_535 : checkBranch1Kill24kV4 wSubTree24k 535 = true := by decide +kernel

def isPersPR714Shape (b j t : ℕ) : Bool :=
  (1 ≤ t && t ≤ 3 && 3 * t ≤ j && j ≤ 10) &&
  let maxB := match j with
    | 3 => 38 | 4 => 35 | 5 => 32 | 6 => 30 | 7 => 27 | 8 => 23 | 9 => 18 | 10 => 10 | _ => 0
  b ≤ maxB

def allTileBoxesList : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Koala6978.Jet4.Subcase2bCert24k_0.tileBoxes_0.toList ++ Koala6978.Jet4.Subcase2bCert24k_1.tileBoxes_1.toList ++ Koala6978.Jet4.Subcase2bCert24k_2.tileBoxes_2.toList ++ Koala6978.Jet4.Subcase2bCert24k_3.tileBoxes_3.toList ++ Koala6978.Jet4.Subcase2bCert24k_4.tileBoxes_4.toList ++ Koala6978.Jet4.Subcase2bCert24k_5.tileBoxes_5.toList ++ Koala6978.Jet4.Subcase2bCert24k_6.tileBoxes_6.toList ++ Koala6978.Jet4.Subcase2bCert24k_7.tileBoxes_7.toList ++ Koala6978.Jet4.Subcase2bCert24k_8.tileBoxes_8.toList ++ Koala6978.Jet4.Subcase2bCert24k_9.tileBoxes_9.toList ++ Koala6978.Jet4.Subcase2bCert24k_10.tileBoxes_10.toList ++ Koala6978.Jet4.Subcase2bCert24k_11.tileBoxes_11.toList ++ Koala6978.Jet4.Subcase2bCert24k_12.tileBoxes_12.toList ++ Koala6978.Jet4.Subcase2bCert24k_13.tileBoxes_13.toList ++ Koala6978.Jet4.Subcase2bCert24k_14.tileBoxes_14.toList ++ Koala6978.Jet4.Subcase2bCert24k_15.tileBoxes_15.toList ++ Koala6978.Jet4.Subcase2bCert24k_16.tileBoxes_16.toList ++ Koala6978.Jet4.Subcase2bCert24k_17.tileBoxes_17.toList ++ Koala6978.Jet4.Subcase2bCert24k_18.tileBoxes_18.toList ++ Koala6978.Jet4.Subcase2bCert24k_19.tileBoxes_19.toList ++ Koala6978.Jet4.Subcase2bCert24k_20.tileBoxes_20.toList ++ Koala6978.Jet4.Subcase2bCert24k_21.tileBoxes_21.toList ++ Koala6978.Jet4.Subcase2bCert24k_22.tileBoxes_22.toList ++ Koala6978.Jet4.Subcase2bCert24k_23.tileBoxes_23.toList ++ Koala6978.Jet4.Subcase2bCert24k_24.tileBoxes_24.toList ++ Koala6978.Jet4.Subcase2bCert24k_25.tileBoxes_25.toList ++ Koala6978.Jet4.Subcase2bCert24k_26.tileBoxes_26.toList ++ Koala6978.Jet4.Subcase2bCert24k_27.tileBoxes_27.toList ++ Koala6978.Jet4.Subcase2bCert24k_28.tileBoxes_28.toList ++ Koala6978.Jet4.Subcase2bCert24k_29.tileBoxes_29.toList ++ Koala6978.Jet4.Subcase2bCert24k_30.tileBoxes_30.toList ++ Koala6978.Jet4.Subcase2bCert24k_31.tileBoxes_31.toList

def tileCoversPt (b j t : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  e.1 ≤ b && b ≤ e.2.1 && e.2.2.1 ≤ j && j ≤ e.2.2.2.1 && e.2.2.2.2.1 ≤ t && t ≤ e.2.2.2.2.2

private def checkCoverT (t : ℕ) : Bool :=
  let boxesT := allTileBoxesList.filter fun e => e.2.2.2.2.1 ≤ t && t ≤ e.2.2.2.2.2
  let jmax := (534 - 9 * t) / 5
  (List.range (jmax + 1)).all fun j =>
    if j < 3 * t then true
    else
      let boxesJ := boxesT.filter fun e => e.2.2.1 ≤ j && j ≤ e.2.2.2.1
      let bmin := (j - t + 1) / 2
      let bmax := 534 - 5 * j - 9 * t
      (List.range (bmax + 1)).all fun b =>
        if b < bmin || isPersPR714Shape b j t then true
        else boxesJ.any (tileCoversPt b j t)

private theorem cover_3d_t1 : checkCoverT 1 = true := by decide +kernel
private theorem cover_3d_t2 : checkCoverT 2 = true := by decide +kernel
private theorem cover_3d_t3 : checkCoverT 3 = true := by decide +kernel
private theorem cover_3d_t4 : checkCoverT 4 = true := by decide +kernel
private theorem cover_3d_t5 : checkCoverT 5 = true := by decide +kernel
private theorem cover_3d_t6 : checkCoverT 6 = true := by decide +kernel
private theorem cover_3d_t7 : checkCoverT 7 = true := by decide +kernel
private theorem cover_3d_t8 : checkCoverT 8 = true := by decide +kernel
private theorem cover_3d_t9 : checkCoverT 9 = true := by decide +kernel
private theorem cover_3d_t10 : checkCoverT 10 = true := by decide +kernel
private theorem cover_3d_t11 : checkCoverT 11 = true := by decide +kernel
private theorem cover_3d_t12 : checkCoverT 12 = true := by decide +kernel
private theorem cover_3d_t13 : checkCoverT 13 = true := by decide +kernel
private theorem cover_3d_t14 : checkCoverT 14 = true := by decide +kernel
private theorem cover_3d_t15 : checkCoverT 15 = true := by decide +kernel
private theorem cover_3d_t16 : checkCoverT 16 = true := by decide +kernel
private theorem cover_3d_t17 : checkCoverT 17 = true := by decide +kernel
private theorem cover_3d_t18 : checkCoverT 18 = true := by decide +kernel
private theorem cover_3d_t19 : checkCoverT 19 = true := by decide +kernel
private theorem cover_3d_t20 : checkCoverT 20 = true := by decide +kernel
private theorem cover_3d_t21 : checkCoverT 21 = true := by decide +kernel
private theorem cover_3d_chk : (List.range 21).all (fun i => checkCoverT (i + 1)) = true := by
  rw [List.all_eq_true]; intro i hi; rw [List.mem_range] at hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact cover_3d_t1
  · exact cover_3d_t2
  · exact cover_3d_t3
  · exact cover_3d_t4
  · exact cover_3d_t5
  · exact cover_3d_t6
  · exact cover_3d_t7
  · exact cover_3d_t8
  · exact cover_3d_t9
  · exact cover_3d_t10
  · exact cover_3d_t11
  · exact cover_3d_t12
  · exact cover_3d_t13
  · exact cover_3d_t14
  · exact cover_3d_t15
  · exact cover_3d_t16
  · exact cover_3d_t17
  · exact cover_3d_t18
  · exact cover_3d_t19
  · exact cover_3d_t20
  · exact cover_3d_t21
  · omega

private noncomputable def allTilesFlat : List TileCert :=
  Koala6978.Jet4.Subcase2bCert24k_0.tiles_0.toList ++ Koala6978.Jet4.Subcase2bCert24k_1.tiles_1.toList ++ Koala6978.Jet4.Subcase2bCert24k_2.tiles_2.toList ++ Koala6978.Jet4.Subcase2bCert24k_3.tiles_3.toList ++ Koala6978.Jet4.Subcase2bCert24k_4.tiles_4.toList ++ Koala6978.Jet4.Subcase2bCert24k_5.tiles_5.toList ++ Koala6978.Jet4.Subcase2bCert24k_6.tiles_6.toList ++ Koala6978.Jet4.Subcase2bCert24k_7.tiles_7.toList ++ Koala6978.Jet4.Subcase2bCert24k_8.tiles_8.toList ++ Koala6978.Jet4.Subcase2bCert24k_9.tiles_9.toList ++ Koala6978.Jet4.Subcase2bCert24k_10.tiles_10.toList ++ Koala6978.Jet4.Subcase2bCert24k_11.tiles_11.toList ++ Koala6978.Jet4.Subcase2bCert24k_12.tiles_12.toList ++ Koala6978.Jet4.Subcase2bCert24k_13.tiles_13.toList ++ Koala6978.Jet4.Subcase2bCert24k_14.tiles_14.toList ++ Koala6978.Jet4.Subcase2bCert24k_15.tiles_15.toList ++ Koala6978.Jet4.Subcase2bCert24k_16.tiles_16.toList ++ Koala6978.Jet4.Subcase2bCert24k_17.tiles_17.toList ++ Koala6978.Jet4.Subcase2bCert24k_18.tiles_18.toList ++ Koala6978.Jet4.Subcase2bCert24k_19.tiles_19.toList ++ Koala6978.Jet4.Subcase2bCert24k_20.tiles_20.toList ++ Koala6978.Jet4.Subcase2bCert24k_21.tiles_21.toList ++ Koala6978.Jet4.Subcase2bCert24k_22.tiles_22.toList ++ Koala6978.Jet4.Subcase2bCert24k_23.tiles_23.toList ++ Koala6978.Jet4.Subcase2bCert24k_24.tiles_24.toList ++ Koala6978.Jet4.Subcase2bCert24k_25.tiles_25.toList ++ Koala6978.Jet4.Subcase2bCert24k_26.tiles_26.toList ++ Koala6978.Jet4.Subcase2bCert24k_27.tiles_27.toList ++ Koala6978.Jet4.Subcase2bCert24k_28.tiles_28.toList ++ Koala6978.Jet4.Subcase2bCert24k_29.tiles_29.toList ++ Koala6978.Jet4.Subcase2bCert24k_30.tiles_30.toList ++ Koala6978.Jet4.Subcase2bCert24k_31.tiles_31.toList

private theorem allTileBoxesList_eq_map :
    allTileBoxesList = allTilesFlat.map (fun t => (t.b_lo, t.b_hi, t.j_lo, t.j_hi, t.t_lo, t.t_hi)) := by
  simp only [allTileBoxesList, allTilesFlat, List.map_append,
    Koala6978.Jet4.Subcase2bCert24k_0.tileBoxes_0_eq, Koala6978.Jet4.Subcase2bCert24k_1.tileBoxes_1_eq, Koala6978.Jet4.Subcase2bCert24k_2.tileBoxes_2_eq, Koala6978.Jet4.Subcase2bCert24k_3.tileBoxes_3_eq, Koala6978.Jet4.Subcase2bCert24k_4.tileBoxes_4_eq, Koala6978.Jet4.Subcase2bCert24k_5.tileBoxes_5_eq, Koala6978.Jet4.Subcase2bCert24k_6.tileBoxes_6_eq, Koala6978.Jet4.Subcase2bCert24k_7.tileBoxes_7_eq, Koala6978.Jet4.Subcase2bCert24k_8.tileBoxes_8_eq, Koala6978.Jet4.Subcase2bCert24k_9.tileBoxes_9_eq, Koala6978.Jet4.Subcase2bCert24k_10.tileBoxes_10_eq, Koala6978.Jet4.Subcase2bCert24k_11.tileBoxes_11_eq, Koala6978.Jet4.Subcase2bCert24k_12.tileBoxes_12_eq, Koala6978.Jet4.Subcase2bCert24k_13.tileBoxes_13_eq, Koala6978.Jet4.Subcase2bCert24k_14.tileBoxes_14_eq, Koala6978.Jet4.Subcase2bCert24k_15.tileBoxes_15_eq, Koala6978.Jet4.Subcase2bCert24k_16.tileBoxes_16_eq, Koala6978.Jet4.Subcase2bCert24k_17.tileBoxes_17_eq, Koala6978.Jet4.Subcase2bCert24k_18.tileBoxes_18_eq, Koala6978.Jet4.Subcase2bCert24k_19.tileBoxes_19_eq, Koala6978.Jet4.Subcase2bCert24k_20.tileBoxes_20_eq, Koala6978.Jet4.Subcase2bCert24k_21.tileBoxes_21_eq, Koala6978.Jet4.Subcase2bCert24k_22.tileBoxes_22_eq, Koala6978.Jet4.Subcase2bCert24k_23.tileBoxes_23_eq, Koala6978.Jet4.Subcase2bCert24k_24.tileBoxes_24_eq, Koala6978.Jet4.Subcase2bCert24k_25.tileBoxes_25_eq, Koala6978.Jet4.Subcase2bCert24k_26.tileBoxes_26_eq, Koala6978.Jet4.Subcase2bCert24k_27.tileBoxes_27_eq, Koala6978.Jet4.Subcase2bCert24k_28.tileBoxes_28_eq, Koala6978.Jet4.Subcase2bCert24k_29.tileBoxes_29_eq, Koala6978.Jet4.Subcase2bCert24k_30.tileBoxes_30_eq, Koala6978.Jet4.Subcase2bCert24k_31.tileBoxes_31_eq]

private theorem allTilesFlat_ok :
    ∀ t ∈ allTilesFlat,
      let W_lo := min (t.b_lo + 5 * t.j_lo + 9 * t.t_lo) W_CAP_EFF_MAX
      (1 ≤ t.b_lo ∧ 1 ≤ t.j_lo ∧ 1 ≤ W_lo) ∧
      checkTileCert24kV4 id t34Top32_24k wSubTree24k b2Tree24k b2Size24k globalOwnW24k[W_lo - 1]! t = true := by
  intro t ht
  have hall : (allTilesFlat.all checkTileWrap24k) = true := by
    simp only [allTilesFlat, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Koala6978.Jet4.Subcase2bCert24k_0.tiles_0_ok, Koala6978.Jet4.Subcase2bCert24k_1.tiles_1_ok⟩, Koala6978.Jet4.Subcase2bCert24k_2.tiles_2_ok⟩, Koala6978.Jet4.Subcase2bCert24k_3.tiles_3_ok⟩, Koala6978.Jet4.Subcase2bCert24k_4.tiles_4_ok⟩, Koala6978.Jet4.Subcase2bCert24k_5.tiles_5_ok⟩, Koala6978.Jet4.Subcase2bCert24k_6.tiles_6_ok⟩, Koala6978.Jet4.Subcase2bCert24k_7.tiles_7_ok⟩, Koala6978.Jet4.Subcase2bCert24k_8.tiles_8_ok⟩, Koala6978.Jet4.Subcase2bCert24k_9.tiles_9_ok⟩, Koala6978.Jet4.Subcase2bCert24k_10.tiles_10_ok⟩, Koala6978.Jet4.Subcase2bCert24k_11.tiles_11_ok⟩, Koala6978.Jet4.Subcase2bCert24k_12.tiles_12_ok⟩, Koala6978.Jet4.Subcase2bCert24k_13.tiles_13_ok⟩, Koala6978.Jet4.Subcase2bCert24k_14.tiles_14_ok⟩, Koala6978.Jet4.Subcase2bCert24k_15.tiles_15_ok⟩, Koala6978.Jet4.Subcase2bCert24k_16.tiles_16_ok⟩, Koala6978.Jet4.Subcase2bCert24k_17.tiles_17_ok⟩, Koala6978.Jet4.Subcase2bCert24k_18.tiles_18_ok⟩, Koala6978.Jet4.Subcase2bCert24k_19.tiles_19_ok⟩, Koala6978.Jet4.Subcase2bCert24k_20.tiles_20_ok⟩, Koala6978.Jet4.Subcase2bCert24k_21.tiles_21_ok⟩, Koala6978.Jet4.Subcase2bCert24k_22.tiles_22_ok⟩, Koala6978.Jet4.Subcase2bCert24k_23.tiles_23_ok⟩, Koala6978.Jet4.Subcase2bCert24k_24.tiles_24_ok⟩, Koala6978.Jet4.Subcase2bCert24k_25.tiles_25_ok⟩, Koala6978.Jet4.Subcase2bCert24k_26.tiles_26_ok⟩, Koala6978.Jet4.Subcase2bCert24k_27.tiles_27_ok⟩, Koala6978.Jet4.Subcase2bCert24k_28.tiles_28_ok⟩, Koala6978.Jet4.Subcase2bCert24k_29.tiles_29_ok⟩, Koala6978.Jet4.Subcase2bCert24k_30.tiles_30_ok⟩, Koala6978.Jet4.Subcase2bCert24k_31.tiles_31_ok⟩
  have h := List.all_eq_true.mp hall t ht
  dsimp only [checkTileWrap24k] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩

theorem subcase2b_nonpers_cap_24k_6976 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    (hc : Koala6977.Shadow.Regular (jetProfile ctx))
    (hbent_sub : ∀ (T' : Finset ι), T' ⊆ ctx.T → ∀ (g0_box : Shape) (g0 : MvPolynomial (Fin 4) k),
      Irreducible g0 → 1 ≤ (shape4 g0).t → (shape4 g0).t < K1.p →
      (∀ i ∈ T', g0 ∈ ctx.P i) → InBox (shape4 g0) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', ctx.vP i f₁ * ctx.vP i f₂ * ctx.w i) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)))
    (ht1 : 1 ≤ (shape4 ctx.g0).t)
    (hnotpers : isPersPR714Shape (shape4 ctx.g0).b (shape4 ctx.g0).j (shape4 ctx.g0).t = false)
    (hM : capW24k ctx.CW * CAP_UNIT ≤ ctx.M) :
    ∑ r ∈ Finset.Icc 3 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) < NEED_EFF_SHIFT1 := by
  by_cases hkill : 535 ≤ ctx.CW
  · exact branch1_kill_sound24kV4 ctx wSubTree24k_valid hkill hc branch1_kill_535
  · set b := (shape4 ctx.g0).b
    set j := (shape4 ctx.g0).j
    set t := (shape4 ctx.g0).t
    have h3tj : 3 * t ≤ j := shape4_three_t_le_j ctx.g0
    have hj2bt : j ≤ 2 * b + t := shape4_j_le_two_b_add_t ctx.g0
    have hCW_eq : ctx.CW = b + 5 * j + 9 * t := by simp [Subcase2bCtx.CW, b, j, t, linWeight]
    have hWcov : b + 5 * j + 9 * t ≤ 534 := by omega
    have ht21 : t ≤ 21 := by omega
    have hcov := List.all_eq_true.mp cover_3d_chk (t - 1) (List.mem_range.mpr (by omega))
    rw [show t - 1 + 1 = t by omega] at hcov
    unfold checkCoverT at hcov
    dsimp only at hcov
    have hcovJ := List.all_eq_true.mp hcov j (List.mem_range.mpr (by omega))
    rw [ite_eq_right (by omega : ¬ j < 3 * t)] at hcovJ
    have hcovB := List.all_eq_true.mp hcovJ b (List.mem_range.mpr (by omega))
    have hcond : ¬ ((b < (j - t + 1) / 2 || isPersPR714Shape b j t) = true) := by
      simp only [hnotpers, Bool.or_false, decide_eq_true_eq]; omega
    rw [ite_eq_right hcond] at hcovB
    obtain ⟨box, hbox_memJ, hbox_cov⟩ := List.any_eq_true.mp hcovB
    have hbox_mem : box ∈ allTileBoxesList := (List.mem_filter.mp (List.mem_filter.mp hbox_memJ).1).1
    rw [allTileBoxesList_eq_map, List.mem_map] at hbox_mem
    obtain ⟨tile, htile_mem, rfl⟩ := hbox_mem
    obtain ⟨⟨hblo1, hjlo1, hWlo1⟩, htile_ok⟩ := allTilesFlat_ok tile htile_mem
    simp only [tileCoversPt, Bool.and_eq_true, decide_eq_true_eq] at hbox_cov
    obtain ⟨⟨⟨⟨⟨hblo, hbhi⟩, hjlo⟩, hjhi⟩, htlo⟩, hthi⟩ := hbox_cov
    set W_lo := min (tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo) W_CAP_EFF_MAX
    have hWlo_le : W_lo ≤ ctx.CW := (min_le_left _ _).trans (by omega)
    have hWlo_max : W_lo ≤ 554 := (min_le_right _ _).trans (by decide)
    have hgOwn := globalOwnW24k_valid ctx hbent_sub hWlo1 hWlo_le hWlo_max
    exact checkTileCert24kV4_sound ctx wSubTree24k_valid b2Tree24k_valid b2Tree24k_bounds
      hblo hbhi hjlo hjhi htlo hthi hblo1 hjlo1 hgOwn hM hc (by omega) htile_ok

theorem subcase2b_kill_nonpers_24k_6976 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι)
    (hc : Koala6977.Shadow.Regular (jetProfile ctx))
    (hbent_sub : ∀ (T' : Finset ι), T' ⊆ ctx.T → ∀ (g0_box : Shape) (g0 : MvPolynomial (Fin 4) k),
      Irreducible g0 → 1 ≤ (shape4 g0).t → (shape4 g0).t < K1.p →
      (∀ i ∈ T', g0 ∈ ctx.P i) → InBox (shape4 g0) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', ctx.vP i f₁ * ctx.vP i f₂ * ctx.w i) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)))
    (ht1 : 1 ≤ (shape4 ctx.g0).t)
    (hnotpers : isPersPR714Shape (shape4 ctx.g0).b (shape4 ctx.g0).j (shape4 ctx.g0).t = false)
    (hM : capW24k ctx.CW * CAP_UNIT ≤ ctx.M)
    {N : ℕ} (hN : N ≤ maxOrder24000) :
    ∑ r ∈ Finset.Icc 1 N,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) <
      NEED_SHIFT1_6976 :=
  sum_Icc1_le_of_sum_Icc1_lt_shift1 ctx hN (subcase2b_nonpers_cap_24k_6976 ctx hc hbent_sub ht1 hnotpers hM)

end Koala6978.Jet4.Subcase2bCertCover24k
