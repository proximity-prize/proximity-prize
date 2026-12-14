import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24BSingle

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bPers24Base Koala6978.Jet4.Subcase2bPers24Defs Koala6978.Jet4.Subcase2bPers24BDefs
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000)


/-- The separate total and weighted degrees give a smaller quotient box for these factors. -/
def singleResidual (hb hj wi : ℕ) : ℕ :=
  let rb := B_MAX24000 - hb
  let rj := J_MAX24000 - hj
  let rt := min T_MAX24000 (rj / 3)
  let sc := ambCount24000_ub_shift_fast rb rj rt hb
  let (wsb, wsj, wst, wsc) := wSubPers24Get wi
  if wi == 0 then sc
  else if wi * PERS24_WSTEP > rb + 5 * rj + 9 * rt then 0
  else if wsc == 0 then sc
  else
    let mb := min wsb rb
    let mj := min wsj rj
    let mt := min wst rt
    let sub := if mb == wsb && mj == wsj && mt == wst then wsc else subMaxLB24 mb mj mt
    sc - sub

def singleCombine80 (b j x y : ℕ) : ℕ :=
  if (j == 3 && b == 1) || (j == 3 && b == 6) || (j == 4 && b == 2) || (j == 8 && b ≥ 22) || (j == 9 && b ≥ 16) || j == 10 then min x y else x

theorem singleCombine80_bound {b j x y u : ℕ} (hx : u ≤ x) (hy : u ≤ y) :
    u ≤ singleCombine80 b j x y := by
  unfold singleCombine80
  split
  · exact le_min hx hy
  · exact hx

def singleT1StepCostFast (b j t W2 r : ℕ) : ℕ :=
  let e := r - 33
  let Lw_q := if W2 == 0 then 0 else if r == 1 then W2 else (r * W2 + 1) / 2
  let vidx := (e * (b + 5 * j)) / PERS24_VSTEP
  let widx_q := min (Lw_q / PERS24_WSTEP) (PERS24_NW - 1)
  let c1 := if PERS24_NV ≤ vidx then 0 else boxMaxVW24Get vidx widx_q
  let Lw_tot := e * (b + 5 * j + 9 * t) + Lw_q
  let c2 :=
    if Lw_tot == 0 then S4_24000
    else if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < Lw_tot then 0
    else S4_24000 - (wSubPers24Get (min (Lw_tot / PERS24_WSTEP) (PERS24_NW - 1))).2.2.2
  singleCombine80 b j (min c1 c2) (singleResidual (e*b) (e*j) widx_q)

/-- Larger steps are used when the shape has sufficient slack. -/
def singleT1StepOf (idx : ℕ) : ℕ :=
  if [305].contains idx then 2 else
  if [4, 6, 7, 39, 281, 282, 283, 306, 307].contains idx then 4 else
  if [1, 2, 8, 40, 41, 224, 267, 268, 315].contains idx then 8 else
  if [0, 3, 5, 9, 10, 11, 38, 42, 43, 44, 45, 72, 73, 74, 103, 104, 154, 155, 174, 196, 197, 204, 205, 225, 226, 227, 231, 248, 249, 250, 261, 262, 263, 264, 265, 266, 269, 270, 276, 277, 278, 279, 280, 284, 285, 286, 292, 293, 300, 301, 302, 303, 304, 308, 309, 310].contains idx then 16 else
  32

theorem singleT1StepOf_pos (idx : ℕ) : 1 ≤ singleT1StepOf idx := by
  unfold singleT1StepOf; split_ifs <;> omega

/-- Block-antitone summation of `singleT1StepCostFast` with stride `step ≥ 1`. -/
def checkSingleT1GoFast (step b j t W2 r tot : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let cc := singleT1StepCostFast b j t W2 r
    if cc == 0 then (tot < 642157965723626011)
    else checkSingleT1GoFast step b j t W2 (r + step) (tot + step * cc) fuel

def checkSingleT1IdxFast (idx : ℕ) : Bool :=
  let (b, j, t, tp) := t1Data24B[idx]!
  let W2 := singleT1W2[idx]!
  (W2 == 0 || (W2 <= 554 && capW8000 (W2 - 1) * CAP_UNIT + tp <= 27176 * CAP_UNIT)) &&
  checkSingleT1GoFast (singleT1StepOf idx) b j t W2 6 0 1000

private theorem singleT1Fast_0_raw : ((List.range 80).all fun i => checkSingleT1IdxFast i) = true := by decide +kernel
private theorem singleT1Fast_1_raw : ((List.range 80).all fun i => checkSingleT1IdxFast (80 + i)) = true := by decide +kernel
private theorem singleT1Fast_2_raw : ((List.range 80).all fun i => checkSingleT1IdxFast (160 + i)) = true := by decide +kernel
private theorem singleT1Fast_3_raw : ((List.range 80).all fun i => checkSingleT1IdxFast (240 + i)) = true := by decide +kernel

theorem singleT1Fast_all_chk (idx : ℕ) (hidx : idx < 320) : checkSingleT1IdxFast idx = true := by
  if h0 : idx < 80 then
    have h := List.all_eq_true.mp singleT1Fast_0_raw idx (List.mem_range.mpr h0); simpa using h
  else if h1 : idx < 160 then
    have h := List.all_eq_true.mp singleT1Fast_1_raw (idx - 80) (List.mem_range.mpr (by omega))
    rwa [show 80 + (idx - 80) = idx by omega] at h
  else if h2 : idx < 240 then
    have h := List.all_eq_true.mp singleT1Fast_2_raw (idx - 160) (List.mem_range.mpr (by omega))
    rwa [show 160 + (idx - 160) = idx by omega] at h
  else
    have h := List.all_eq_true.mp singleT1Fast_3_raw (idx - 240) (List.mem_range.mpr (by omega))
    rwa [show 240 + (idx - 240) = idx by omega] at h

end Koala6978.Jet4.Subcase2bPers24BSingle
