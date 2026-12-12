import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24BDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2b77Pers24BDefs

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bPers24Base Koala6978.Jet4.Subcase2bPers24Defs
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000)
open Koala6978.Jet4.Case2C (totalPrice78)

export Koala6978.Jet4.Subcase2bPers24BDefs (PERS_W_KILL_24_B PERS_S1_24_B PERS_DELTA_24_B NEED_EFF_PERS24_B maxPersistentB24B t1Data24B ratT1V ratT1W checkT1Data24BCov checkT1Data24BTp t1Data24B_sz t1Data24B_cov_chk t1Data24B_tp_chk checkT1Ratios t1Ratios_chk PersTree5 cellStepCost5R cellStepCost5 cellStepCost5RFast cellStepCost5RFast_eq checkPersLeaf5GoRStep checkPersLeaf5GoR ubT1 t1VLo t1WLo)

abbrev PERS_TARGET_24_B : ℕ := 27345

def singleT1W2 : Array ℕ := #[500, 500, 500, 498, 497, 496, 495, 494, 494, 493, 492, 492, 491, 490, 489, 489, 488, 487, 485, 484, 483, 482, 480, 479, 477, 475, 472, 457, 437, 437, 437, 430, 417, 413, 413, 413, 410, 402, 492, 492, 492, 492, 491, 490, 489, 488, 486, 485, 484, 483, 482, 480, 479, 477, 476, 474, 469, 445, 437, 437, 437, 430, 421, 413, 413, 413, 413, 407, 402, 402, 402, 402, 486, 486, 486, 486, 484, 483, 481, 478, 476, 474, 461, 437, 437, 437, 430, 417, 413, 413, 413, 413, 402, 402, 402, 402, 402, 402, 402, 395, 380, 375, 375, 473, 473, 473, 473, 446, 437, 437, 417, 413, 413, 413, 402, 402, 402, 402, 402, 400, 389, 375, 375, 375, 375, 375, 375, 375, 365, 350, 413, 413, 413, 413, 413, 413, 402, 402, 402, 402, 391, 375, 375, 375, 375, 375, 375, 358, 343, 341, 341, 341, 341, 341, 400, 400, 400, 400, 400, 380, 375, 375, 375, 375, 356, 341, 341, 341, 341, 341, 331, 313, 293, 281, 371, 371, 371, 371, 371, 371, 349, 341, 341, 341, 341, 319, 293, 281, 278, 338, 338, 338, 338, 338, 338, 314, 437, 437, 437, 437, 437, 437, 417, 413, 413, 404, 402, 402, 402, 402, 395, 378, 375, 375, 375, 375, 375, 371, 358, 343, 341, 341, 341, 341, 402, 402, 402, 402, 402, 402, 402, 389, 375, 375, 375, 375, 369, 347, 341, 341, 341, 341, 341, 328, 310, 292, 281, 281, 375, 375, 375, 375, 375, 375, 375, 363, 341, 341, 341, 341, 328, 304, 281, 281, 274, 266, 258, 249, 240, 341, 341, 341, 341, 341, 341, 338, 306, 281, 277, 268, 257, 246, 233, 219, 265, 265, 265, 265, 265, 265, 265, 254, 341, 341, 341, 341, 341, 341, 341, 336, 304, 281, 276, 266, 255, 243, 230, 215, 263, 263, 263, 263, 263, 263, 263, 252]

def checkPersLeaf5 (isMulti : Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ci0 ci1 ci2 ci3 ci4 W_need : ℕ) : Bool :=
  let ub0 := bUb b0; let ub1 := bUb b1; let ub2 := bUb b2; let ub3 := bUb b3; let ub4 := ubT1 b4
  let sumUb := ub0 + ub1 + ub2 + ub3 + ub4
  (ci0 < 32) && (ci1 < 32) && (ci2 < 32) && (ci3 < 32) && (1 <= ci4) && (ci4 < 32) &&
  (b0 == 0 || 1 <= ci0) && (b1 == 0 || 1 <= ci1) && (b2 == 0 || 1 <= ci2) && (b3 == 0 || 1 <= ci3) &&
  (ub0 <= persCaps[ci0]!) && (ub1 <= persCaps[ci1]!) && (ub2 <= persCaps[ci2]!) && (ub3 <= persCaps[ci3]!) &&
  (ub4 <= persCaps[ci4]!) &&
  (W_need == 0 || (W_need <= 554 && sumUb < 27345 && capW8000 (W_need - 1) <= 27345 - sumUb)) &&
  let v1 := t1VLo isMulti a4 ci4; let w1 := t1WLo isMulti a4 ci4
  let r0 := mrlEnvGet 0 ci0; let r1 := mrlEnvGet 1 ci1; let r2 := mrlEnvGet 2 ci2; let r3 := mrlEnvGet 3 ci3
  (checkPersLeaf5GoRStep 8 a0 a1 a2 a3 v1 w1 r0 r1 r2 r3 W_need 6 0 250 ||
   checkPersLeaf5GoRStep 2 a0 a1 a2 a3 v1 w1 r0 r1 r2 r3 W_need 6 0 900 ||
   checkPersLeaf5GoRStep 1 a0 a1 a2 a3 v1 w1 r0 r1 r2 r3 W_need 6 0 1800)

def checkPersTree5 (isMulti : Bool) (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : ℕ) : PersTree5 → Bool
  | .leaf ci0 ci1 ci2 ci3 ci4 W_need => checkPersLeaf5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 ci0 ci1 ci2 ci3 ci4 W_need
  | .infeas bk ci =>
    let bval := match bk with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
    (bk < 4) && (ci < 32) && (0 < bval) && (bUb bval <= persCaps[ci]!) && !((persFeas[bk]!)[ci]!)
  | .split bk mid lo hi =>
    match bk with
    | 0 => (a0 <= mid) && (mid < b0) && checkPersTree5 isMulti a0 mid a1 b1 a2 b2 a3 b3 a4 b4 lo && checkPersTree5 isMulti (mid + 1) b0 a1 b1 a2 b2 a3 b3 a4 b4 hi
    | 1 => (a1 <= mid) && (mid < b1) && checkPersTree5 isMulti a0 b0 a1 mid a2 b2 a3 b3 a4 b4 lo && checkPersTree5 isMulti a0 b0 (mid + 1) b1 a2 b2 a3 b3 a4 b4 hi
    | 2 => (a2 <= mid) && (mid < b2) && checkPersTree5 isMulti a0 b0 a1 b1 a2 mid a3 b3 a4 b4 lo && checkPersTree5 isMulti a0 b0 a1 b1 (mid + 1) b2 a3 b3 a4 b4 hi
    | 3 => (a3 <= mid) && (mid < b3) && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 mid a4 b4 lo && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 (mid + 1) b3 a4 b4 hi
    | 4 => (a4 <= mid) && (mid < b4) && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 mid lo && checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 (mid + 1) b4 hi
    | _ => false

theorem checkPersTree5_split_0 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a0 ≤ mid) = true) (h2 : decide (mid < b0) = true)
    (hlo : checkPersTree5 isMulti a0 mid a1 b1 a2 b2 a3 b3 a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti (mid + 1) b0 a1 b1 a2 b2 a3 b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 0 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_1 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a1 ≤ mid) = true) (h2 : decide (mid < b1) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 mid a2 b2 a3 b3 a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 (mid + 1) b1 a2 b2 a3 b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 1 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_2 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a2 ≤ mid) = true) (h2 : decide (mid < b2) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 b1 a2 mid a3 b3 a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 a1 b1 (mid + 1) b2 a3 b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 2 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_3 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a3 ≤ mid) = true) (h2 : decide (mid < b3) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 mid a4 b4 lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 (mid + 1) b3 a4 b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 3 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

theorem checkPersTree5_split_4 {isMulti : Bool} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 mid : ℕ} {lo hi : PersTree5}
    (h1 : decide (a4 ≤ mid) = true) (h2 : decide (mid < b4) = true)
    (hlo : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 mid lo = true)
    (hhi : checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 (mid + 1) b4 hi = true) :
    checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 (.split 4 mid lo hi) = true := by
  simp [checkPersTree5, h1, h2, hlo, hhi]

def checkOnePersTree5 (isMulti : Bool) (mask : ℕ) (tr : PersTree5) : Bool :=
  let a0 := if mask % 2 == 1 then 25 else 0; let b0 := if mask % 2 == 1 then 27500 else 0
  let a1 := if (mask / 2) % 2 == 1 then 25 else 0; let b1 := if (mask / 2) % 2 == 1 then 27500 else 0
  let a2 := if (mask / 4) % 2 == 1 then 25 else 0; let b2 := if (mask / 4) % 2 == 1 then 27500 else 0
  let a3 := if (mask / 8) % 2 == 1 then 25 else 0; let b3 := if (mask / 8) % 2 == 1 then 27500 else 0
  let b4 := if isMulti then 27500 else 22168
  checkPersTree5 isMulti a0 b0 a1 b1 a2 b2 a3 b3 0 b4 tr

end Koala6978.Jet4.Subcase2b77Pers24BDefs
