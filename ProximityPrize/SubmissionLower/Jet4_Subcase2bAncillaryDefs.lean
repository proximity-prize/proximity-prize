import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncAuxDefs
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

/-!
# 100%-Sound Pure-`ℕ` Certificates for 69.76 Ancillary Assembly (`Jet4_Subcase2bAncillaryDefs`)

Low-RAM (`≤ 5.5 GB` RSS) certificates for:
1. `checkW17Kill24K22With200_6976`: `∑ W17(R3) + ∑ W17(K_200) ≤ 585` (step 2, `m = 0..40`) at `layerNeed24000_6976`,
2. Exact shape envelopes for `B_230@0` (`W17 ≤ 229`), `B_PR0@0` (`W17 ≤ 75`), `B_8K60` (`t ≥ 1` & `t = 0`, `W17 ≤ 146`),
3. 100%-sound cost formulas `g230BvpOutCost` & `g230EnxSoundCost` (incl. `ni`, `prCut`, `cont(bQ = c1.1)`, `pureSing`),
4. `p8k60Tiles` (`Pers_8K60 \ PR0 → T_8K30`), `persPr0Tiles` (`PR0 \ T1 \ K_200 → T_24K1`), & `persNotPr0Tiles` (`Pers24B \ PR0 \ T1`).
-/

namespace Koala6978.Jet4.Subcase2bAncillaryDefs

open Koala6978.Jet4.Case2C (BJHCap bjhLiftedCap)
open Koala6978.Jet4.Row4Bank8000 (symCount8000 layerNeed8000)
open Koala6978.Jet4.Row4Bank24000 (symCount24000)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Descent (pr714LayerNeed77)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4 checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bBudgets (cdivNat bvpTerm enxTerm bjhMixFast mainSharedCostBvp
  mainSharedCostEnx w17RectLb)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)

/-! ### 1. `24K@22 + shift-200` Factor `W17` Kill at 69.76 (`W_R3 + W_K200 ≤ 585`, step 2) -/

def w17L24K22With200_6976 (wr3 w200 r : ℕ) : ℕ :=
  if r ≤ 23 then 0
  else if r ≤ 200 then ((r - 22) * wr3 + 1) / 2
  else ((r - 22) * wr3 + 2 * (r - 200) * w200 + 1) / 2

def w17Kill24K22With200Block_6976 (wr3 w200 r_max : ℕ) : ℕ :=
  (List.range 260).foldl (fun acc k =>
    let lo := k * 2
    let hi := min (lo + 2) (r_max - 23)
    if lo < hi then
      let r_lo := 23 + lo + 1
      let L_lo := w17L24K22With200_6976 wr3 w200 r_lo
      if 129600 < L_lo then acc
      else
        let lb := w17RectLb 28799 13920 4320 L_lo
        acc + (hi - lo) * (symCount24000 - min symCount24000 lb)
    else acc)
    (23 * symCount24000)

def checkW17Kill24K22With200_6976 (m : ℕ) : Bool :=
  let w200 := 2 * m
  let wr3 := 580 - 2 * m
  let r_max := 510
  decide (129600 < w17L24K22With200_6976 wr3 w200 (r_max + 1)) &&
  decide (w17Kill24K22With200Block_6976 wr3 w200 r_max < layerNeed24000_6976)

private theorem w17_6976_chk_0 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 k) = true := by decide +kernel
private theorem w17_6976_chk_1 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 4)) = true := by decide +kernel
private theorem w17_6976_chk_2 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 8)) = true := by decide +kernel
private theorem w17_6976_chk_3 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 12)) = true := by decide +kernel
private theorem w17_6976_chk_4 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 16)) = true := by decide +kernel
private theorem w17_6976_chk_5 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 20)) = true := by decide +kernel
private theorem w17_6976_chk_6 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 24)) = true := by decide +kernel
private theorem w17_6976_chk_7 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 28)) = true := by decide +kernel
private theorem w17_6976_chk_8 : (List.range 4).all (fun k => checkW17Kill24K22With200_6976 (k + 32)) = true := by decide +kernel
private theorem w17_6976_chk_9 : (List.range 5).all (fun k => checkW17Kill24K22With200_6976 (k + 36)) = true := by decide +kernel

theorem checkW17Kill24K22With200_6976_ok {m : ℕ} (hm40 : m ≤ 40) :
    checkW17Kill24K22With200_6976 m = true := by
  by_cases h0 : m < 4
  · exact List.all_eq_true.mp w17_6976_chk_0 m (List.mem_range.mpr h0)
  by_cases h1 : m < 8
  · have h := List.all_eq_true.mp w17_6976_chk_1 (m - 4) (List.mem_range.mpr (by omega)); simpa [show m - 4 + 4 = m by omega] using h
  by_cases h2 : m < 12
  · have h := List.all_eq_true.mp w17_6976_chk_2 (m - 8) (List.mem_range.mpr (by omega)); simpa [show m - 8 + 8 = m by omega] using h
  by_cases h3 : m < 16
  · have h := List.all_eq_true.mp w17_6976_chk_3 (m - 12) (List.mem_range.mpr (by omega)); simpa [show m - 12 + 12 = m by omega] using h
  by_cases h4 : m < 20
  · have h := List.all_eq_true.mp w17_6976_chk_4 (m - 16) (List.mem_range.mpr (by omega)); simpa [show m - 16 + 16 = m by omega] using h
  by_cases h5 : m < 24
  · have h := List.all_eq_true.mp w17_6976_chk_5 (m - 20) (List.mem_range.mpr (by omega)); simpa [show m - 20 + 20 = m by omega] using h
  by_cases h6 : m < 28
  · have h := List.all_eq_true.mp w17_6976_chk_6 (m - 24) (List.mem_range.mpr (by omega)); simpa [show m - 24 + 24 = m by omega] using h
  by_cases h7 : m < 32
  · have h := List.all_eq_true.mp w17_6976_chk_7 (m - 28) (List.mem_range.mpr (by omega)); simpa [show m - 28 + 28 = m by omega] using h
  by_cases h8 : m < 36
  · have h := List.all_eq_true.mp w17_6976_chk_8 (m - 32) (List.mem_range.mpr (by omega)); simpa [show m - 32 + 32 = m by omega] using h
  have h := List.all_eq_true.mp w17_6976_chk_9 (m - 36) (List.mem_range.mpr (by omega)); simpa [show m - 36 + 36 = m by omega] using h

/-! ### 2. Exact Shape Envelopes for `B_230@0`, `B_PR0@0`, & `B_8K60` -/

def g230Sh0MaxBList : List ℕ :=
  [0, 0, 0, 110, 108, 107, 106, 104, 102, 100, 97, 95, 93, 91, 89, 87, 84, 82, 80, 77, 73, 70, 67, 62, 58, 52, 46, 40, 32, 24, 15, 6]

def g230Sh0MaxB (j : ℕ) : ℕ := g230Sh0MaxBList.getD j 0

theorem g230_sh0_j32_kill :
    checkFactorFailBox4 308 129 43 1 32 1 16136054 10544360 0 = true := by decide +kernel

private theorem g230_sh0_maxB_ok_a :
    (List.range 15).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 308 129 43 (g230Sh0MaxB j + 1) j 1 16136054 10544360 0) = true := by
  decide +kernel

private theorem g230_sh0_maxB_ok_b :
    (List.range 14).all (fun k =>
      let j := k + 18
      checkFactorFailBox4 308 129 43 (g230Sh0MaxB j + 1) j 1 16136054 10544360 0) = true := by
  decide +kernel

theorem g230_sh0_maxB_kill {j : ℕ} (hj3 : 3 ≤ j) (hj31 : j ≤ 31) :
    checkFactorFailBox4 308 129 43 (g230Sh0MaxB j + 1) j 1 16136054 10544360 0 = true := by
  by_cases h17 : j ≤ 17
  · have h := List.all_eq_true.mp g230_sh0_maxB_ok_a (j - 3) (List.mem_range.mpr (by omega))
    simpa [show j - 3 + 3 = j by omega] using h
  · have h := List.all_eq_true.mp g230_sh0_maxB_ok_b (j - 18) (List.mem_range.mpr (by omega))
    simpa [show j - 18 + 18 = j by omega] using h

theorem g230_sh0_w17_le :
    (List.range 29).all (fun k => let j := k + 3; decide (g230Sh0MaxB j + 7 * j ≤ 229)) = true := by
  decide +kernel

def pr0Sh0MaxB (j : ℕ) : ℕ :=
  match j with
  | 3 => 33 | 4 => 31 | 5 => 29 | 6 => 26 | 7 => 23 | 8 => 18 | 9 => 12 | _ => 0

theorem pr0_sh0_j10_kill :
    checkFactorFailBox4 4024 1679 500 4 10 1 427286700047 pr714LayerNeed77 0 = true := by decide +kernel

theorem pr0_sh0_maxB_ok :
    (List.range 7).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 4024 1679 500 (pr0Sh0MaxB j + 1) j 1 427286700047 pr714LayerNeed77 0) = true := by
  decide +kernel

theorem pr0_sh0_maxB_kill {j : ℕ} (hj3 : 3 ≤ j) (hj9 : j ≤ 9) :
    checkFactorFailBox4 4024 1679 500 (pr0Sh0MaxB j + 1) j 1 427286700047 pr714LayerNeed77 0 = true := by
  have h := List.all_eq_true.mp pr0_sh0_maxB_ok (j - 3) (List.mem_range.mpr (by omega))
  simpa [show j - 3 + 3 = j by omega] using h

def p8k60MaxBList : List ℕ :=
  [0, 0, 0, 67, 65, 63, 62, 60, 58, 56, 53, 51, 48, 45, 42, 38, 33, 27, 20, 12, 3]

def p8k60MaxB (j : ℕ) : ℕ := p8k60MaxBList.getD j 0

theorem p8k60_j21_kill :
    checkFactorFailBox4 10667 4667 1390 1 21 1 symCount8000 layerNeed8000 60 = true := by decide +kernel

private theorem p8k60_maxB_ok_a :
    (List.range 9).all (fun k =>
      let j := k + 3
      checkFactorFailBox4 10667 4667 1390 (p8k60MaxB j + 1) j 1 symCount8000 layerNeed8000 60) = true := by
  decide +kernel

private theorem p8k60_maxB_ok_b :
    (List.range 9).all (fun k =>
      let j := k + 12
      checkFactorFailBox4 10667 4667 1390 (p8k60MaxB j + 1) j 1 symCount8000 layerNeed8000 60) = true := by
  decide +kernel

theorem p8k60_maxB_kill {j : ℕ} (hj3 : 3 ≤ j) (hj20 : j ≤ 20) :
    checkFactorFailBox4 10667 4667 1390 (p8k60MaxB j + 1) j 1 symCount8000 layerNeed8000 60 = true := by
  by_cases h11 : j ≤ 11
  · have h := List.all_eq_true.mp p8k60_maxB_ok_a (j - 3) (List.mem_range.mpr (by omega))
    simpa [show j - 3 + 3 = j by omega] using h
  · have h := List.all_eq_true.mp p8k60_maxB_ok_b (j - 12) (List.mem_range.mpr (by omega))
    simpa [show j - 12 + 12 = j by omega] using h

theorem p8k60_w17_le :
    (List.range 18).all (fun k => let j := k + 3; decide (p8k60MaxB j + 7 * j ≤ 146)) = true := by
  decide +kernel

def p8k60T0MaxBList : List ℕ :=
  [71, 70, 68, 67, 65, 63, 62, 60, 58, 56, 53, 51, 48, 45, 42, 38, 33, 27, 20, 12, 3]

def p8k60T0MaxB (j : ℕ) : ℕ := p8k60T0MaxBList.getD j 0

theorem p8k60_t0_j21_kill :
    checkFactorFailBox4 10667 4667 1390 1 21 0 symCount8000 layerNeed8000 60 = true := by decide +kernel

private theorem p8k60_t0_maxB_ok_a :
    (List.range 11).all (fun j =>
      checkFactorFailBox4 10667 4667 1390 (p8k60T0MaxB j + 1) j 0 symCount8000 layerNeed8000 60) = true := by
  decide +kernel

private theorem p8k60_t0_maxB_ok_b :
    (List.range 10).all (fun k =>
      let j := k + 11
      checkFactorFailBox4 10667 4667 1390 (p8k60T0MaxB j + 1) j 0 symCount8000 layerNeed8000 60) = true := by
  decide +kernel

theorem p8k60_t0_maxB_kill {j : ℕ} (hj20 : j ≤ 20) :
    checkFactorFailBox4 10667 4667 1390 (p8k60T0MaxB j + 1) j 0 symCount8000 layerNeed8000 60 = true := by
  by_cases h10 : j ≤ 10
  · exact List.all_eq_true.mp p8k60_t0_maxB_ok_a j (List.mem_range.mpr (by omega))
  · have h := List.all_eq_true.mp p8k60_t0_maxB_ok_b (j - 11) (List.mem_range.mpr (by omega))
    simpa [show j - 11 + 11 = j by omega] using h

theorem p8k60_t0_w17_le :
    (List.range 21).all (fun j => decide (p8k60T0MaxB j + 7 * j ≤ 146)) = true := by
  decide +kernel

/-! ### 3. 100%-Sound Cost Formulas (`g230BvpOutCost` & `g230EnxSoundCost`) -/

def pureSingCostGen (b1 j1 t1 : ℕ) (c0 c_cut : BJHCap) (l_cut multW : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := c0.1; let jf := c0.2.1
  let c0_sep : BJHCap := (max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, 0)
  let c2_s : BJHCap := (max bf (jf + 2), jf + 2, 1)
  let c4_s1 : BJHCap := if 2 ≤ pt then bjhLiftedCap ⟨max (pb - 1) (max (pj - 3) 4), max (pj - 3) 4, max 1 (pt - 1)⟩ 133437 else (4, 4, 1)
  let c4_s2 : BJHCap := bjhLiftedCap ⟨max pb (pj + 1), pj + 1, 1⟩ 133437
  let c4_j : BJHCap := (max c4_s1.1 c4_s2.1, max c4_s1.2.1 c4_s2.2.1, max c4_s1.2.2 c4_s2.2.2)
  bvpTerm c0 c0_sep c2_s c_cut c4_j (multW * l_cut) +
  cdivNat (bjhMixFast c0 c0_sep c2_s c_cut c0) (13824 * multW * l_cut) +
  cdivNat (bjhMixFast c0 c0_sep c2_s c_cut c_cut) (13824 * multW)

def g230BvpOutCost (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ) (c_out : BJHCap) (lZ : ℕ)
    (c_sing : BJHCap) (l_sing : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c4B : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  mainSharedCostBvp c0 c1 c2 c_out c4B l1 lZ +
  (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
  cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1)) +
  pureSingCostGen b1 j1 pt c0 c_sing l_sing 1

def g230EnxSoundCost (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ) (c_out : BJHCap) (lZ : ℕ)
    (c_sing : BJHCap) (l_sing : ℕ) (addPr : Bool) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c3p : BJHCap := (max (bf - 1) 4, max (jf - 2) 4, 0)
  let c4E : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133669
  let c4B : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  let s2z := if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0
  let cont := 2 * (1 + 2 * 133672 * (bf - 1)) * (bf * c1.1) + 2 * 133671 * (bf * c1.1)
  let ni := mainSharedCostBvp c0 c1 c2 c1 c4B l1 1 + bvpTerm c0 c1 c2 c3p c4B 1 + s2z
  let prCut := if addPr then
      mainSharedCostBvp c0 c1 c2 (4024, 1679, 0) c4B l1 1 + s2z +
      cdivNat (bjhMixFast c0 c1 c2 (4024, 1679, 0) (4024, 1679, 0)) (13824 * l1)
    else 0
  mainSharedCostEnx c0 c1 c2 c_out c4E l1 lZ + s2z +
  cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1)) +
  ni + prCut + cont + pureSingCostGen b1 j1 pt c0 c_sing l_sing 1

/-! ### 4. `Pers_8K60 \ PR0 → T_8K30` Pure-BVP Tiles (`≤ 153 B/W17` / `≤ 124 B/W17`) -/

structure P8k60Tile where
  b0 : ℕ
  b1 : ℕ
  j0 : ℕ
  j1 : ℕ
  t0 : ℕ
  t1 : ℕ
  m : ℕ
  l1 : ℕ

def checkP8k60Tile (T : P8k60Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (1 ≤ T.l1 ∧ T.l1 ≤ 500) &&
  (if T.m == 0 then decide (T.l1 = 1)
   else checkFactorFailBox4Weff 4024 1679 500 T.b0 T.j0 T.t0 427286700047 pr714LayerNeed77 1 T.l1) &&
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (4024, 1679, 0) T.l1 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 153000000000 * w0) &&
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 124000000000 * w0)

def p8k60Tiles : List P8k60Tile := [
  ⟨1, 34, 3, 3, 1, 1, 0, 1⟩,
  ⟨35, 67, 3, 3, 1, 1, 0, 1⟩,
  ⟨2, 33, 4, 4, 1, 1, 0, 1⟩,
  ⟨34, 65, 4, 4, 1, 1, 0, 1⟩,
  ⟨2, 32, 5, 5, 1, 1, 0, 1⟩,
  ⟨33, 63, 5, 5, 1, 1, 0, 1⟩,
  ⟨2, 17, 6, 6, 1, 2, 0, 1⟩,
  ⟨18, 32, 6, 6, 1, 2, 0, 1⟩,
  ⟨33, 47, 6, 6, 1, 2, 0, 1⟩,
  ⟨48, 62, 6, 6, 1, 2, 0, 1⟩,
  ⟨3, 17, 7, 7, 1, 2, 0, 1⟩,
  ⟨18, 31, 7, 7, 1, 2, 0, 1⟩,
  ⟨32, 46, 7, 7, 1, 2, 0, 1⟩,
  ⟨47, 60, 7, 7, 1, 2, 1, 16⟩,
  ⟨3, 16, 8, 8, 1, 2, 0, 1⟩,
  ⟨17, 30, 8, 8, 1, 2, 0, 1⟩,
  ⟨31, 37, 8, 8, 1, 2, 0, 1⟩,
  ⟨38, 44, 8, 8, 1, 2, 0, 1⟩,
  ⟨45, 58, 8, 8, 1, 2, 1, 16⟩,
  ⟨3, 16, 9, 9, 1, 3, 0, 1⟩,
  ⟨17, 23, 9, 9, 1, 3, 0, 1⟩,
  ⟨24, 29, 9, 9, 1, 3, 0, 1⟩,
  ⟨30, 33, 9, 9, 1, 3, 0, 1⟩,
  ⟨34, 36, 9, 9, 1, 3, 0, 1⟩,
  ⟨37, 40, 9, 9, 1, 3, 1, 13⟩,
  ⟨41, 43, 9, 9, 1, 3, 1, 15⟩,
  ⟨44, 56, 9, 9, 1, 3, 1, 16⟩,
  ⟨4, 16, 10, 10, 1, 3, 0, 1⟩,
  ⟨17, 22, 10, 10, 1, 3, 0, 1⟩,
  ⟨23, 28, 10, 10, 1, 3, 0, 1⟩,
  ⟨29, 30, 10, 10, 1, 3, 0, 1⟩,
  ⟨31, 32, 10, 10, 1, 3, 0, 1⟩,
  ⟨33, 35, 10, 10, 1, 3, 1, 13⟩,
  ⟨36, 41, 10, 10, 1, 3, 1, 14⟩,
  ⟨42, 53, 10, 10, 1, 3, 1, 17⟩,
  ⟨4, 15, 11, 11, 1, 3, 0, 1⟩,
  ⟨16, 21, 11, 11, 1, 3, 0, 1⟩,
  ⟨22, 24, 11, 11, 1, 3, 0, 1⟩,
  ⟨25, 26, 11, 11, 1, 3, 0, 1⟩,
  ⟨27, 27, 11, 11, 1, 3, 0, 1⟩,
  ⟨28, 30, 11, 11, 1, 3, 1, 13⟩,
  ⟨31, 33, 11, 11, 1, 3, 1, 14⟩,
  ⟨34, 39, 11, 11, 1, 3, 1, 15⟩,
  ⟨40, 51, 11, 11, 1, 3, 1, 17⟩,
  ⟨4, 15, 12, 12, 1, 4, 0, 1⟩,
  ⟨16, 18, 12, 12, 1, 4, 0, 1⟩,
  ⟨19, 21, 12, 12, 1, 4, 0, 1⟩,
  ⟨22, 24, 12, 12, 1, 4, 1, 13⟩,
  ⟨25, 26, 12, 12, 1, 4, 1, 14⟩,
  ⟨27, 29, 12, 12, 1, 4, 1, 14⟩,
  ⟨30, 32, 12, 12, 1, 4, 1, 15⟩,
  ⟨33, 37, 12, 12, 1, 4, 1, 16⟩,
  ⟨38, 48, 12, 12, 1, 4, 1, 18⟩,
  ⟨5, 10, 13, 13, 1, 4, 0, 1⟩,
  ⟨11, 15, 13, 13, 1, 4, 0, 1⟩,
  ⟨16, 20, 13, 13, 1, 4, 1, 13⟩,
  ⟨21, 25, 13, 13, 1, 4, 1, 14⟩,
  ⟨26, 30, 13, 13, 1, 4, 1, 16⟩,
  ⟨31, 35, 13, 13, 1, 4, 1, 17⟩,
  ⟨36, 45, 13, 13, 1, 4, 1, 18⟩,
  ⟨5, 14, 14, 14, 1, 4, 1, 13⟩,
  ⟨15, 23, 14, 14, 1, 4, 1, 15⟩,
  ⟨24, 33, 14, 14, 1, 4, 1, 17⟩,
  ⟨34, 42, 14, 14, 1, 4, 1, 19⟩,
  ⟨5, 13, 15, 15, 1, 5, 1, 15⟩,
  ⟨14, 21, 15, 15, 1, 5, 1, 16⟩,
  ⟨22, 30, 15, 15, 1, 5, 1, 18⟩,
  ⟨31, 38, 15, 15, 1, 5, 1, 20⟩,
  ⟨6, 19, 16, 16, 1, 5, 1, 16⟩,
  ⟨20, 33, 16, 16, 1, 5, 1, 19⟩,
  ⟨6, 16, 17, 17, 1, 5, 1, 18⟩,
  ⟨17, 27, 17, 17, 1, 5, 1, 20⟩,
  ⟨6, 20, 18, 18, 1, 6, 1, 19⟩,
  ⟨7, 12, 19, 19, 1, 6, 1, 21⟩
]

private theorem p8k60Tiles_ok_0 : ((p8k60Tiles.drop 0).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_1 : ((p8k60Tiles.drop 10).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_2 : ((p8k60Tiles.drop 20).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_3 : ((p8k60Tiles.drop 30).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_4 : ((p8k60Tiles.drop 40).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_5 : ((p8k60Tiles.drop 50).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_6 : ((p8k60Tiles.drop 60).take 10).all checkP8k60Tile = true := by decide +kernel
private theorem p8k60Tiles_ok_7 : ((p8k60Tiles.drop 70).take 4).all checkP8k60Tile = true := by decide +kernel
theorem p8k60Tiles_all_ok : p8k60Tiles.all checkP8k60Tile = true := by
  rw [List.all_eq_true]; intro T hT
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hlen : p8k60Tiles.length = 74 := rfl
  rw [hlen] at hi
  by_cases h0 : i < 10
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 0).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i, by simp [hlen]; omega, by simp; rfl⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_0 _ hm
  by_cases h1 : i < 20
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 10).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 10, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_1 _ hm
  by_cases h2 : i < 30
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 20).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 20, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_2 _ hm
  by_cases h3 : i < 40
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 30).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 30, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_3 _ hm
  by_cases h4 : i < 50
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 40).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 40, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_4 _ hm
  by_cases h5 : i < 60
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 50).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 50, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_5 _ hm
  by_cases h6 : i < 70
  · have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 60).take 10 := by
      rw [List.mem_iff_getElem]; refine ⟨i - 60, by simp [hlen]; omega, by simp; congr 1; omega⟩
    exact List.all_eq_true.mp p8k60Tiles_ok_6 _ hm
  have hm : p8k60Tiles[i] ∈ (p8k60Tiles.drop 70).take 4 := by
    rw [List.mem_iff_getElem]; refine ⟨i - 70, by simp [hlen]; omega, by simp; congr 1; omega⟩
  exact List.all_eq_true.mp p8k60Tiles_ok_7 _ hm

theorem p8k60Tiles_cover :
    (List.range 18).all (fun kj =>
      let j := kj + 3
      (List.range (j / 3)).all (fun kt =>
        let t := kt + 1
        let blo := max 1 ((j - t + 1) / 2)
        let bhi := p8k60MaxB j
        (List.range (bhi + 1 - blo)).all (fun kb =>
          let b := kb + blo
          p8k60Tiles.any (fun T => decide (T.b0 ≤ b ∧ b ≤ T.b1 ∧ T.j0 ≤ j ∧ j ≤ T.j1 ∧ T.t0 ≤ t ∧ t ≤ T.t1))))) = true := by
  decide +kernel

/-! ### 5. Fast `O(N)` 1D Interval-Sweep Tile Cover Checker (`checkTileCoverJT`) -/

def insInterval (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs =>
    match Nat.ble p.1 q.1 with
    | true => p :: q :: qs
    | false => q :: insInterval p qs

def sortIntervals : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => insInterval p (sortIntervals ps)

private theorem mem_insInterval {p x : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : x ∈ insInterval p l) :
    x = p ∨ x ∈ l := by
  induction l with
  | nil => simp [insInterval] at h; exact Or.inl h
  | cons q qs ih =>
    unfold insInterval at h
    cases hb : Nat.ble p.1 q.1 <;> rw [hb] at h <;> dsimp only at h
    · simp only [List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inr (Or.inl rfl)
      · rcases ih h' with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hq)
    · simp only [List.mem_cons] at h ⊢
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'

private theorem mem_sortIntervals {x : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : x ∈ sortIntervals l) :
    x ∈ l := by
  induction l with
  | nil => simp [sortIntervals] at h
  | cons p ps ih =>
    rcases mem_insInterval h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem p (ih h')

def sweepIntervals (hi : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | cur, [] => Nat.ble hi cur
  | cur, (a, b) :: rest =>
    match Nat.ble hi cur with
    | true => true
    | false =>
      match Nat.ble a (cur + 1) with
      | true => sweepIntervals hi (if Nat.ble cur b then b else cur) rest
      | false => false

theorem sweepIntervals_sound (hi : ℕ) : ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ),
    sweepIntervals hi cur ivs = true →
    ∀ b, cur < b → b ≤ hi → ∃ p ∈ ivs, p.1 ≤ b ∧ b ≤ p.2 := by
  intro ivs; induction ivs with
  | nil =>
    intro cur h b hcb hbh
    unfold sweepIntervals at h
    have : hi ≤ cur := by rw [← Nat.ble_eq]; exact h
    omega
  | cons p rest ih =>
    intro cur h b hcb hbh
    rcases p with ⟨a, c⟩
    unfold sweepIntervals at h
    cases hdone : Nat.ble hi cur
    · rw [hdone] at h; dsimp only at h
      cases hcov : Nat.ble a (cur + 1)
      · rw [hcov] at h; dsimp only at h; exact absurd h (by decide)
      · rw [hcov] at h; dsimp only at h
        have ha : a ≤ cur + 1 := by rw [← Nat.ble_eq]; exact hcov
        by_cases hbc : b ≤ c
        · exact ⟨(a, c), List.mem_cons_self, by omega, hbc⟩
        · have hcur' : (if Nat.ble cur c then c else cur) < b := by
            cases hcc : Nat.ble cur c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          obtain ⟨q, hqm, hq1, hq2⟩ := ih _ h b hcur' hbh
          exact ⟨q, List.mem_cons_of_mem _ hqm, hq1, hq2⟩
    · have : hi ≤ cur := by rw [← Nat.ble_eq]; exact hdone
      omega

def checkTileCoverJT {α : Type*} (b0 b1 j0 j1 t0 t1 : α → ℕ)
    (tiles : List α) (nJ : ℕ) (bhiFn : ℕ → ℕ) (skipPers : Bool) : Bool :=
  (List.range nJ).all fun kj =>
    let j := kj + 3
    (List.range (j / 3)).all fun kt =>
      let t := kt + 1
      let blo := max 1 ((j - t + 1) / 2)
      let bhi := bhiFn j
      let cur0 :=
        if skipPers && Nat.ble j 10 && Nat.ble t 3 then
          max (blo - 1) (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j)
        else blo - 1
      let ivs := sortIntervals (tiles.filterMap fun T =>
        if Nat.ble (j0 T) j && Nat.ble j (j1 T) && Nat.ble (t0 T) t && Nat.ble t (t1 T) then
          some (b0 T, b1 T)
        else none)
      sweepIntervals bhi cur0 ivs

theorem checkTileCoverJT_point {α : Type*} (b0 b1 j0 j1 t0 t1 : α → ℕ)
    (tiles : List α) (nJ : ℕ) (bhiFn : ℕ → ℕ) (skipPers : Bool)
    (h : checkTileCoverJT b0 b1 j0 j1 t0 t1 tiles nJ bhiFn skipPers = true)
    {kj kt b : ℕ} (hkj : kj < nJ) (hkt : kt < (kj + 3) / 3)
    (hlo : max 1 ((kj + 3 - (kt + 1) + 1) / 2) ≤ b) (hhi : b ≤ bhiFn (kj + 3)) :
    (skipPers = true ∧ isPers24BShape2b b (kj + 3) (kt + 1) = true) ∨
    ∃ T ∈ tiles, b0 T ≤ b ∧ b ≤ b1 T ∧ j0 T ≤ kj + 3 ∧ kj + 3 ≤ j1 T ∧ t0 T ≤ kt + 1 ∧ kt + 1 ≤ t1 T := by
  have h1 := List.all_eq_true.mp h kj (List.mem_range.mpr hkj)
  have h2 := List.all_eq_true.mp h1 kt (List.mem_range.mpr hkt)
  dsimp only at h2
  set j := kj + 3
  set t := kt + 1
  set blo := max 1 ((j - t + 1) / 2)
  set cur0 :=
    if skipPers && Nat.ble j 10 && Nat.ble t 3 then
      max (blo - 1) (Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j)
    else blo - 1
  by_cases hcur : cur0 < b
  · obtain ⟨p, hpm, hp1, hp2⟩ := sweepIntervals_sound (bhiFn j) _ cur0 h2 b hcur hhi
    have hfm := mem_sortIntervals hpm
    rw [List.mem_filterMap] at hfm
    obtain ⟨T, hTm, hTeq⟩ := hfm
    split_ifs at hTeq with hjt
    cases hTeq
    simp only [Bool.and_eq_true, Nat.ble_eq] at hjt
    exact Or.inr ⟨T, hTm, hp1, hp2, hjt.1.1.1, hjt.1.1.2, hjt.1.2, hjt.2⟩
  · have hle : b ≤ cur0 := by omega
    have hblo1 : 1 ≤ blo := le_max_left _ _
    cases hs : skipPers
    · simp only [cur0, hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hle
      omega
    · by_cases hjt : j ≤ 10 ∧ t ≤ 3
      · have hble : (true && Nat.ble j 10 && Nat.ble t 3) = true := by
          simp only [Bool.true_and, Bool.and_eq_true, Nat.ble_eq]; exact hjt
        simp only [cur0, hs, hble, ↓reduceIte] at hle
        have hbp : b ≤ Koala6978.Jet4.Subcase2bPers24BDefs.maxPersistentB24B j := by omega
        left; refine ⟨rfl, ?_⟩
        unfold isPers24BShape2b
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨by omega, hjt.2⟩, by omega⟩, hjt.1⟩, hbp⟩
      · have hble : (true && Nat.ble j 10 && Nat.ble t 3) = false := by
          cases h10 : Nat.ble j 10 <;> cases h3 : Nat.ble t 3 <;> simp only [Bool.true_and, Bool.and_false, Bool.false_and, Bool.and_true]
          exfalso; exact hjt ⟨by rw [← Nat.ble_eq]; exact h10, by rw [← Nat.ble_eq]; exact h3⟩
        simp only [cur0, hs, hble, Bool.false_eq_true, ↓reduceIte] at hle
        omega

end Koala6978.Jet4.Subcase2bAncillaryDefs
