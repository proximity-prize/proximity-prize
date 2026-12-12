import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bPers24BSingle

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bPers24Base Koala6978.Jet4.Subcase2bPers24Defs Koala6978.Jet4.Subcase2bPers24BDefs
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000)

/-- O(1) table-backed per-step finrank upper bound for a single kept persistent factor `F₀ = (b, j, t)`
    at `s₁ = 60`, `s₂ = 1` (`Δ = 59`) paired with `T2` having `W_cut ≥ W2` (`badR2 = []`). -/
def singleT1StepCostFast (b j t W2 r : ℕ) : ℕ :=
  let e := r - 59
  let Lw_q := if W2 == 0 then 0 else if r == 1 then W2 else (r * W2 + 1) / 2
  let vidx := (e * (b + 5 * j)) / PERS24_VSTEP
  let widx_q := min (Lw_q / PERS24_WSTEP) (PERS24_NW - 1)
  let c1 := if PERS24_NV ≤ vidx then 0 else boxMaxVW24Get vidx widx_q
  let Lw_tot := e * (b + 5 * j + 9 * t) + Lw_q
  let c2 :=
    if Lw_tot == 0 then S4_24000
    else if B_MAX24000 + 5 * J_MAX24000 + 9 * T_MAX24000 < Lw_tot then 0
    else S4_24000 - (wSubPers24Get (min (Lw_tot / PERS24_WSTEP) (PERS24_NW - 1))).2.2.2
  min c1 c2

/-- Block step size per shape index (`≥ 1` always): `1` on `{284, 308}`, `8` on `{0, 285, 286, 309}`,
    `16` on the other 13 tight shapes, `32` on all remaining 297 shapes. -/
def singleT1StepOf (idx : ℕ) : ℕ :=
  if idx == 284 || idx == 308 then 1
  else if idx == 0 || idx == 285 || idx == 286 || idx == 309 then 8
  else if idx == 38 || idx == 1 || idx == 2 || idx == 3 || idx == 4 || idx == 5 || idx == 130 || idx == 224 ||
          idx == 283 || idx == 287 || idx == 288 || idx == 307 || idx == 310 || idx == 311 then 16
  else 32

theorem singleT1StepOf_pos (idx : ℕ) : 1 ≤ singleT1StepOf idx := by
  unfold singleT1StepOf; split_ifs <;> omega

/-- Block-antitone summation of `singleT1StepCostFast` with stride `step ≥ 1`. -/
def checkSingleT1GoFast (step b j t W2 r tot : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let cc := singleT1StepCostFast b j t W2 r
    if cc == 0 then (tot < 688041626617453382)
    else checkSingleT1GoFast step b j t W2 (r + step) (tot + step * cc) fuel

def checkSingleT1IdxFast (idx : ℕ) : Bool :=
  let (b, j, t, tp) := t1Data24B[idx]!
  let W2 := singleT1W2[idx]!
  (W2 == 0 || (W2 <= 554 && capW8000 (W2 - 1) * CAP_UNIT + tp <= 27344 * CAP_UNIT)) &&
  checkSingleT1GoFast (singleT1StepOf idx) b j t W2 6 0 1000

private theorem singleT1Fast_0_raw : ((List.range 79).all fun i => checkSingleT1IdxFast i) = true := by decide +kernel
private theorem singleT1Fast_1_raw : ((List.range 79).all fun i => checkSingleT1IdxFast (79 + i)) = true := by decide +kernel
private theorem singleT1Fast_2_raw : ((List.range 79).all fun i => checkSingleT1IdxFast (158 + i)) = true := by decide +kernel
private theorem singleT1Fast_3_raw : ((List.range 79).all fun i => checkSingleT1IdxFast (237 + i)) = true := by decide +kernel

theorem singleT1Fast_all_chk (idx : ℕ) (hidx : idx < 316) : checkSingleT1IdxFast idx = true := by
  if h0 : idx < 79 then
    have h := List.all_eq_true.mp singleT1Fast_0_raw idx (List.mem_range.mpr h0); simpa using h
  else if h1 : idx < 158 then
    have h := List.all_eq_true.mp singleT1Fast_1_raw (idx - 79) (List.mem_range.mpr (by omega))
    rwa [show 79 + (idx - 79) = idx by omega] at h
  else if h2 : idx < 237 then
    have h := List.all_eq_true.mp singleT1Fast_2_raw (idx - 158) (List.mem_range.mpr (by omega))
    rwa [show 158 + (idx - 158) = idx by omega] at h
  else
    have h := List.all_eq_true.mp singleT1Fast_3_raw (idx - 237) (List.mem_range.mpr (by omega))
    rwa [show 237 + (idx - 237) = idx by omega] at h

end Koala6978.Jet4.Subcase2bPers24BSingle
