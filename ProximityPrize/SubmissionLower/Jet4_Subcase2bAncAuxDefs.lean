import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

/-!
# Low-RAM `decide +kernel` Certificates for `Jet4_Subcase2bAncAux` (`Jet4_Subcase2bAncAuxDefs`)

Isolates all pure-`ℕ` certificates for `G_230 \ T1` routing (only 24 coarse tiles total!) and
`W_r3 + W_150 ≤ 609` with minimal imports so peak RSS stays `≤ 4.5 GB` and compile time `< 5s`.
-/

namespace Koala6978.Jet4.Subcase2bAncAuxDefs

open Koala6978.Jet4.Case2C (BJHCap bjhLiftedCap)
open Koala6978.Jet4.Row4Bank24000 (layerNeed24000)
open Koala6978.Jet4.Subcase2bPers24Base (S4_24000)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)
open Koala6978.Jet4.Subcase2bAncLeadDefs (isPers24BShape2b)
open Koala6978.Jet4.Subcase2bBudgets (cdivNat bjhMixFast bvpTerm enxTerm mainSharedCostBvp pureSingCost
  checkBankWeff w17RectLb)

/-! ### 1. `PR@0` Kills All 10 Minimal Non-`isPers24BShape2b` Shapes -/

theorem pr0_kill_t4 : checkBankWeff 0 0 1 1 4 12 4 = true := by decide +kernel
theorem pr0_kill_j11 : checkBankWeff 0 0 1 1 4 11 1 = true := by decide +kernel
theorem pr0_kill_j3 : checkBankWeff 0 0 1 1 39 3 1 = true := by decide +kernel
theorem pr0_kill_j4 : checkBankWeff 0 0 1 1 36 4 1 = true := by decide +kernel
theorem pr0_kill_j5 : checkBankWeff 0 0 1 1 33 5 1 = true := by decide +kernel
theorem pr0_kill_j6 : checkBankWeff 0 0 1 1 30 6 1 = true := by decide +kernel
theorem pr0_kill_j7 : checkBankWeff 0 0 1 1 27 7 1 = true := by decide +kernel
theorem pr0_kill_j8 : checkBankWeff 0 0 1 1 24 8 1 = true := by decide +kernel
theorem pr0_kill_j9 : checkBankWeff 0 0 1 1 19 9 1 = true := by decide +kernel
theorem pr0_kill_j10 : checkBankWeff 0 0 1 1 12 10 1 = true := by decide +kernel

/-! ### 2. 64-Block `w17RectLb` Kill on `24K` Proving `W_r3 + W_150 ≤ 609` (when `20 ≤ W_150 ≤ 139`) -/

def w17L24K22With150 (wr3 w150 r : ℕ) : ℕ :=
  ((r - 22) * wr3 + 1) / 2 + (r - 150) * w150

def w17Kill24K22With150Block (wr3 w150 r_max : ℕ) : ℕ :=
  let span := r_max - 23
  (List.range 64).foldl (fun acc i =>
    let lo := (span * i) / 64
    let hi := (span * (i + 1)) / 64
    if lo < hi then
      let r_lo := 23 + lo + 1
      let L_lo := w17L24K22With150 wr3 w150 r_lo
      let lb := w17RectLb 28799 13920 4320 L_lo
      acc + (hi - lo) * (S4_24000 - min S4_24000 lb)
    else acc)
    (23 * S4_24000)

def checkW17Kill24K22With150 (m : ℕ) : Bool :=
  let w150 := 10 * m
  let wr3 := 601 - 10 * m
  let r_max := 450
  decide (129600 < w17L24K22With150 wr3 w150 (r_max + 1)) &&
  decide (w17Kill24K22With150Block wr3 w150 r_max < layerNeed24000)

private theorem w17_150_chk_2 : checkW17Kill24K22With150 2 = true := by decide +kernel
private theorem w17_150_chk_3 : checkW17Kill24K22With150 3 = true := by decide +kernel
private theorem w17_150_chk_4 : checkW17Kill24K22With150 4 = true := by decide +kernel
private theorem w17_150_chk_5 : checkW17Kill24K22With150 5 = true := by decide +kernel
private theorem w17_150_chk_6 : checkW17Kill24K22With150 6 = true := by decide +kernel
private theorem w17_150_chk_7 : checkW17Kill24K22With150 7 = true := by decide +kernel
private theorem w17_150_chk_8 : checkW17Kill24K22With150 8 = true := by decide +kernel
private theorem w17_150_chk_9 : checkW17Kill24K22With150 9 = true := by decide +kernel
private theorem w17_150_chk_10 : checkW17Kill24K22With150 10 = true := by decide +kernel
private theorem w17_150_chk_11 : checkW17Kill24K22With150 11 = true := by decide +kernel
private theorem w17_150_chk_12 : checkW17Kill24K22With150 12 = true := by decide +kernel
private theorem w17_150_chk_13 : checkW17Kill24K22With150 13 = true := by decide +kernel

theorem checkW17Kill24K22With150_ok {m : ℕ} (hm2 : 2 ≤ m) (hm13 : m ≤ 13) :
    checkW17Kill24K22With150 m = true := by
  have hc : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w17_150_chk_2
  · exact w17_150_chk_3
  · exact w17_150_chk_4
  · exact w17_150_chk_5
  · exact w17_150_chk_6
  · exact w17_150_chk_7
  · exact w17_150_chk_8
  · exact w17_150_chk_9
  · exact w17_150_chk_10
  · exact w17_150_chk_11
  · exact w17_150_chk_12
  · exact w17_150_chk_13

/-! ### 3. Pure-BVP Cut Cost Formula & Ultra-Compact 24-Tile `G_230 \ T1` Certificates -/

def g230PureBvpCost (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ) (c_out : BJHCap) (lZ : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c4B : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
  mainSharedCostBvp c0 c1 c2 c_out c4B l1 lZ +
  (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
  cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1)) +
  pureSingCost b1 j1 pt c0 c_out lZ 1

private theorem t2a_0 : g230PureBvpCost 14 6 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (1 + 7 * 3) := by decide +kernel
private theorem t2a_1 : g230PureBvpCost 28 6 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (15 + 7 * 3) := by decide +kernel
private theorem t2a_2 : g230PureBvpCost 15 10 3 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (3 + 7 * 7) := by decide +kernel
private theorem t2a_3 : g230PureBvpCost 28 10 3 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (16 + 7 * 7) := by decide +kernel
private theorem t2a_4 : g230PureBvpCost 55 6 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (29 + 7 * 3) := by decide +kernel
private theorem t2a_5 : g230PureBvpCost 42 10 3 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (29 + 7 * 7) := by decide +kernel
private theorem t2a_6 : g230PureBvpCost 55 8 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (43 + 7 * 7) := by decide +kernel
private theorem t2a_7 : g230PureBvpCost 55 10 3 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (43 + 7 * 9) := by decide +kernel
private theorem t2a_8 : g230PureBvpCost 16 14 4 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (4 + 7 * 11) := by decide +kernel
private theorem t2a_9 : g230PureBvpCost 28 12 4 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (17 + 7 * 11) := by decide +kernel
private theorem t2a_10 : g230PureBvpCost 28 14 4 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (17 + 7 * 13) := by decide +kernel
private theorem t2a_11 : g230PureBvpCost 15 17 5 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (5 + 7 * 15) := by decide +kernel
private theorem t2a_12 : g230PureBvpCost 25 16 5 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (16 + 7 * 15) := by decide +kernel
private theorem t2a_13 : g230PureBvpCost 41 12 4 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (29 + 7 * 11) := by decide +kernel
private theorem t2a_14 : g230PureBvpCost 39 14 4 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (29 + 7 * 13) := by decide +kernel
private theorem t2a_15 : g230PureBvpCost 53 12 4 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (42 + 7 * 11) := by decide +kernel
private theorem t2a_16 : g230PureBvpCost 82 6 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (56 + 7 * 3) := by decide +kernel
private theorem t2a_17 : g230PureBvpCost 68 8 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (56 + 7 * 7) := by decide +kernel
private theorem t2a_18 : g230PureBvpCost 67 10 3 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (56 + 7 * 9) := by decide +kernel
private theorem t2a_19 : g230PureBvpCost 81 8 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (69 + 7 * 7) := by decide +kernel
private theorem t2a_20 : g230PureBvpCost 109 6 2 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (83 + 7 * 3) := by decide +kernel
private theorem t2b_21 : g230PureBvpCost 14 6 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (1 + 7 * 3) := by decide +kernel
private theorem t2b_22 : g230PureBvpCost 28 6 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (15 + 7 * 3) := by decide +kernel
private theorem t2b_23 : g230PureBvpCost 15 10 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (3 + 7 * 7) := by decide +kernel
private theorem t2b_24 : g230PureBvpCost 28 10 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (16 + 7 * 7) := by decide +kernel
private theorem t2b_25 : g230PureBvpCost 42 6 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (29 + 7 * 3) := by decide +kernel
private theorem t2b_26 : g230PureBvpCost 55 6 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (43 + 7 * 3) := by decide +kernel
private theorem t2b_27 : g230PureBvpCost 42 8 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (29 + 7 * 7) := by decide +kernel
private theorem t2b_28 : g230PureBvpCost 42 10 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (29 + 7 * 9) := by decide +kernel
private theorem t2b_29 : g230PureBvpCost 55 8 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (43 + 7 * 7) := by decide +kernel
private theorem t2b_30 : g230PureBvpCost 55 10 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (43 + 7 * 9) := by decide +kernel
private theorem t2b_31 : g230PureBvpCost 16 14 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (4 + 7 * 11) := by decide +kernel
private theorem t2b_32 : g230PureBvpCost 28 12 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (17 + 7 * 11) := by decide +kernel
private theorem t2b_33 : g230PureBvpCost 28 14 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (17 + 7 * 13) := by decide +kernel
private theorem t2b_34 : g230PureBvpCost 15 16 5 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (5 + 7 * 15) := by decide +kernel
private theorem t2b_35 : g230PureBvpCost 11 17 5 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (6 + 7 * 17) := by decide +kernel
private theorem t2b_36 : g230PureBvpCost 25 16 5 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (16 + 7 * 15) := by decide +kernel
private theorem t2b_37 : g230PureBvpCost 35 12 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (29 + 7 * 11) := by decide +kernel
private theorem t2b_38 : g230PureBvpCost 41 12 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (36 + 7 * 11) := by decide +kernel
private theorem t2b_39 : g230PureBvpCost 34 14 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (29 + 7 * 13) := by decide +kernel
private theorem t2b_40 : g230PureBvpCost 39 13 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (35 + 7 * 13) := by decide +kernel
private theorem t2b_41 : g230PureBvpCost 47 12 4 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (42 + 7 * 11) := by decide +kernel
private theorem t2b_42 : g230PureBvpCost 53 11 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (48 + 7 * 11) := by decide +kernel
private theorem t2b_43 : g230PureBvpCost 82 6 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (56 + 7 * 3) := by decide +kernel
private theorem t2b_44 : g230PureBvpCost 68 8 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (56 + 7 * 7) := by decide +kernel
private theorem t2b_45 : g230PureBvpCost 61 10 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (56 + 7 * 9) := by decide +kernel
private theorem t2b_46 : g230PureBvpCost 67 9 3 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (62 + 7 * 9) := by decide +kernel
private theorem t2b_47 : g230PureBvpCost 81 8 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (69 + 7 * 7) := by decide +kernel
private theorem t2b_48 : g230PureBvpCost 109 6 2 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (83 + 7 * 3) := by decide +kernel
private theorem t3a_49 : g230PureBvpCost 19 4 1 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (1 + 7 * 3) := by decide +kernel
private theorem t3a_50 : g230PureBvpCost 10 6 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (2 + 7 * 5) := by decide +kernel
private theorem t3a_51 : g230PureBvpCost 19 6 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (11 + 7 * 5) := by decide +kernel
private theorem t3a_52 : g230PureBvpCost 38 4 1 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (20 + 7 * 3) := by decide +kernel
private theorem t3a_53 : g230PureBvpCost 26 6 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (20 + 7 * 5) := by decide +kernel
private theorem t3a_54 : g230PureBvpCost 32 6 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (27 + 7 * 5) := by decide +kernel
private theorem t3a_55 : g230PureBvpCost 14 8 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (3 + 7 * 7) := by decide +kernel
private theorem t3a_56 : g230PureBvpCost 8 10 3 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (3 + 7 * 9) := by decide +kernel
private theorem t3a_57 : g230PureBvpCost 14 9 3 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (9 + 7 * 9) := by decide +kernel
private theorem t3a_58 : g230PureBvpCost 11 10 3 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (9 + 7 * 10) := by decide +kernel
private theorem t3a_59 : g230PureBvpCost 20 7 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (15 + 7 * 7) := by decide +kernel
private theorem t3a_60 : g230PureBvpCost 20 8 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (15 + 7 * 8) := by decide +kernel
private theorem t3a_61 : g230PureBvpCost 26 7 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (21 + 7 * 7) := by decide +kernel
private theorem t3a_62 : g230PureBvpCost 23 8 2 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (21 + 7 * 8) := by decide +kernel
private theorem t3a_63 : g230PureBvpCost 18 9 3 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (15 + 7 * 9) := by decide +kernel
private theorem t3b_64 : g230PureBvpCost 19 4 1 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (1 + 7 * 3) := by decide +kernel
private theorem t3b_65 : g230PureBvpCost 19 6 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (2 + 7 * 5) := by decide +kernel
private theorem t3b_66 : g230PureBvpCost 38 4 1 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (20 + 7 * 3) := by decide +kernel
private theorem t3b_67 : g230PureBvpCost 26 6 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (20 + 7 * 5) := by decide +kernel
private theorem t3b_68 : g230PureBvpCost 32 6 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (27 + 7 * 5) := by decide +kernel
private theorem t3b_69 : g230PureBvpCost 14 8 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (3 + 7 * 7) := by decide +kernel
private theorem t3b_70 : g230PureBvpCost 8 10 3 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (3 + 7 * 9) := by decide +kernel
private theorem t3b_71 : g230PureBvpCost 14 10 3 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (9 + 7 * 9) := by decide +kernel
private theorem t3b_72 : g230PureBvpCost 20 8 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (15 + 7 * 7) := by decide +kernel
private theorem t3b_73 : g230PureBvpCost 26 7 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (21 + 7 * 7) := by decide +kernel
private theorem t3b_74 : g230PureBvpCost 23 8 2 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (21 + 7 * 8) := by decide +kernel
private theorem t3b_75 : g230PureBvpCost 18 9 3 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (15 + 7 * 9) := by decide +kernel
private theorem t3c_76 : g230PureBvpCost 19 4 1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (1 + 7 * 3) := by decide +kernel
private theorem t3c_77 : g230PureBvpCost 19 6 2 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (2 + 7 * 5) := by decide +kernel
private theorem t3c_78 : g230PureBvpCost 38 4 1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (20 + 7 * 3) := by decide +kernel
private theorem t3c_79 : g230PureBvpCost 32 6 2 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (20 + 7 * 5) := by decide +kernel
private theorem t3c_80 : g230PureBvpCost 14 8 2 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (3 + 7 * 7) := by decide +kernel
private theorem t3c_81 : g230PureBvpCost 14 10 3 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (3 + 7 * 9) := by decide +kernel
private theorem t3c_82 : g230PureBvpCost 26 8 2 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (15 + 7 * 7) := by decide +kernel
private theorem t3c_83 : g230PureBvpCost 18 9 3 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (15 + 7 * 9) := by decide +kernel

theorem g230PureBvp_2a_tile {b j t : ℕ}
    (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j) (hb1 : 1 ≤ b) (hjt : j - t ≤ 2 * b) (hw : b + 7 * j ≤ 130) :
    ∃ b1 j1 t1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ t ≤ t1 ∧ b1 ≤ 109 ∧ j1 ≤ 18 ∧ 3 * t1 ≤ j1 ∧ 1 ≤ t1 ∧
      g230PureBvpCost b1 j1 t1 (4024, 1679, 0) 1 (10667, 4667, 0) 31 ≤ 248000000000 * (b + 7 * j) := by
  by_cases h_b55 : b ≤ 55
  · by_cases h_j10 : j ≤ 10
    · by_cases h_b28 : b ≤ 28
      · by_cases h_j6 : j ≤ 6
        · by_cases h_b14 : b ≤ 14
          · exact ⟨14, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_0.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨28, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b15 : b ≤ 15
          · exact ⟨15, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨28, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_j6 : j ≤ 6
        · exact ⟨55, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t2a_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b42 : b ≤ 42
          · exact ⟨42, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases h_j8 : j ≤ 8
            · exact ⟨55, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2a_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨55, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2a_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_b28 : b ≤ 28
      · by_cases h_j14 : j ≤ 14
        · by_cases h_b16 : b ≤ 16
          · exact ⟨16, 14, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases h_j12 : j ≤ 12
            · exact ⟨28, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2a_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨28, 14, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2a_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b15 : b ≤ 15
          · exact ⟨15, 17, 5, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨25, 16, 5, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b41 : b ≤ 41
        · by_cases h_j12 : j ≤ 12
          · exact ⟨41, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨39, 14, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨53, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t2a_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases h_b82 : b ≤ 82
    · by_cases h_j6 : j ≤ 6
      · exact ⟨82, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t2a_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b68 : b ≤ 68
        · by_cases h_j8 : j ≤ 8
          · exact ⟨68, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨67, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2a_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨81, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t2a_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · exact ⟨109, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        t2a_20.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem g230PureBvp_2b_tile {b j t : ℕ}
    (ht1 : 1 ≤ t) (h3t : 3 * t ≤ j) (hb1 : 1 ≤ b) (hjt : j - t ≤ 2 * b) (hw : b + 7 * j ≤ 130) :
    ∃ b1 j1 t1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ t ≤ t1 ∧ b1 ≤ 109 ∧ j1 ≤ 18 ∧ 3 * t1 ≤ j1 ∧ 1 ≤ t1 ∧
      g230PureBvpCost b1 j1 t1 (4024, 1679, 0) 1 (32160, 13920, 0) 23 ≤ 913000000000 * (b + 7 * j) := by
  by_cases h_b55 : b ≤ 55
  · by_cases h_j10 : j ≤ 10
    · by_cases h_b28 : b ≤ 28
      · by_cases h_j6 : j ≤ 6
        · by_cases h_b14 : b ≤ 14
          · exact ⟨14, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨28, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b15 : b ≤ 15
          · exact ⟨15, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨28, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_j6 : j ≤ 6
        · by_cases h_b42 : b ≤ 42
          · exact ⟨42, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨55, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b42 : b ≤ 42
          · by_cases h_j8 : j ≤ 8
            · exact ⟨42, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨42, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_28.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases h_j8 : j ≤ 8
            · exact ⟨55, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨55, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_b28 : b ≤ 28
      · by_cases h_j14 : j ≤ 14
        · by_cases h_b16 : b ≤ 16
          · exact ⟨16, 14, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_31.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases h_j12 : j ≤ 12
            · exact ⟨28, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_32.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨28, 14, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_33.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b15 : b ≤ 15
          · by_cases h_j16 : j ≤ 16
            · exact ⟨15, 16, 5, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_34.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨11, 17, 5, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_35.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨25, 16, 5, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_36.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b41 : b ≤ 41
        · by_cases h_j12 : j ≤ 12
          · by_cases h_b35 : b ≤ 35
            · exact ⟨35, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_37.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨41, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_38.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases h_b34 : b ≤ 34
            · exact ⟨34, 14, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_39.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨39, 13, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_40.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_b47 : b ≤ 47
          · exact ⟨47, 12, 4, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_41.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨53, 11, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_42.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases h_b82 : b ≤ 82
    · by_cases h_j6 : j ≤ 6
      · exact ⟨82, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t2b_43.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b68 : b ≤ 68
        · by_cases h_j8 : j ≤ 8
          · exact ⟨68, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t2b_44.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases h_b61 : b ≤ 61
            · exact ⟨61, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_45.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨67, 9, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
                t2b_46.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨81, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t2b_47.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · exact ⟨109, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        t2b_48.trans (Nat.mul_le_mul_left _ (by omega))⟩

private theorem pers24B_bounds {b j t : ℕ}
    (hp : isPers24BShape2b b j t = true) :
    1 ≤ t ∧ t ≤ 3 ∧ 3 * t ≤ j ∧ j ≤ 10 ∧
      (j = 3 → b ≤ 38) ∧ (j = 4 → b ≤ 35) ∧ (j = 5 → b ≤ 32) ∧ (j = 6 → b ≤ 29) ∧
      (j = 7 → b ≤ 26) ∧ (j = 8 → b ≤ 23) ∧ (j = 9 → b ≤ 18) ∧ (j = 10 → b ≤ 11) := by
  unfold isPers24BShape2b at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have hM : maxPersistentB24B 3 = 38 ∧ maxPersistentB24B 4 = 35 ∧ maxPersistentB24B 5 = 32 ∧
      maxPersistentB24B 6 = 29 ∧ maxPersistentB24B 7 = 26 ∧ maxPersistentB24B 8 = 23 ∧
      maxPersistentB24B 9 = 18 ∧ maxPersistentB24B 10 = 11 := by decide
  refine ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hj; subst hj; omega)

theorem g230PureBvp_3a_tile {b j t : ℕ}
    (hp : isPers24BShape2b b j t = true) (hb1 : 1 ≤ b) (hjt : j - t ≤ 2 * b) :
    ∃ b1 j1 t1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ t ≤ t1 ∧ b1 ≤ 109 ∧ j1 ≤ 18 ∧ 3 * t1 ≤ j1 ∧ 1 ≤ t1 ∧
      g230PureBvpCost b1 j1 t1 (10667, 4667, 0) 31 (10667, 4667, 0) 31 ≤ 343000000000 * (b + 7 * j) := by
  obtain ⟨ht1, ht3, h3t, hj10, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pers24B_bounds hp
  by_cases h_j6 : j ≤ 6
  · by_cases h_b19 : b ≤ 19
    · by_cases h_j4 : j ≤ 4
      · exact ⟨19, 4, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3a_49.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b10 : b ≤ 10
        · exact ⟨10, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3a_50.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨19, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3a_51.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_j4 : j ≤ 4
      · exact ⟨38, 4, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3a_52.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b26 : b ≤ 26
        · exact ⟨26, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3a_53.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨32, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3a_54.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases h_b14 : b ≤ 14
    · by_cases h_j8 : j ≤ 8
      · exact ⟨14, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3a_55.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b8 : b ≤ 8
        · exact ⟨8, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3a_56.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_j9 : j ≤ 9
          · exact ⟨14, 9, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3a_57.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨11, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3a_58.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_j8 : j ≤ 8
      · by_cases h_b20 : b ≤ 20
        · by_cases h_j7 : j ≤ 7
          · exact ⟨20, 7, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3a_59.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨20, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3a_60.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_j7 : j ≤ 7
          · exact ⟨26, 7, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3a_61.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨23, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3a_62.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨18, 9, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3a_63.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem g230PureBvp_3b_tile {b j t : ℕ}
    (hp : isPers24BShape2b b j t = true) (hb1 : 1 ≤ b) (hjt : j - t ≤ 2 * b) :
    ∃ b1 j1 t1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ t ≤ t1 ∧ b1 ≤ 109 ∧ j1 ≤ 18 ∧ 3 * t1 ≤ j1 ∧ 1 ≤ t1 ∧
      g230PureBvpCost b1 j1 t1 (32160, 13920, 0) 151 (32160, 13920, 0) 2 ≤ 686000000000 * (b + 7 * j) := by
  obtain ⟨ht1, ht3, h3t, hj10, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pers24B_bounds hp
  by_cases h_j6 : j ≤ 6
  · by_cases h_b19 : b ≤ 19
    · by_cases h_j4 : j ≤ 4
      · exact ⟨19, 4, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3b_64.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨19, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3b_65.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_j4 : j ≤ 4
      · exact ⟨38, 4, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3b_66.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b26 : b ≤ 26
        · exact ⟨26, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3b_67.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨32, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3b_68.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases h_b14 : b ≤ 14
    · by_cases h_j8 : j ≤ 8
      · exact ⟨14, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3b_69.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases h_b8 : b ≤ 8
        · exact ⟨8, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3b_70.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨14, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3b_71.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_j8 : j ≤ 8
      · by_cases h_b20 : b ≤ 20
        · exact ⟨20, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            t3b_72.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases h_j7 : j ≤ 7
          · exact ⟨26, 7, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3b_73.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨23, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              t3b_74.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨18, 9, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3b_75.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem g230PureBvp_3c_tile {b j t : ℕ}
    (hp : isPers24BShape2b b j t = true) (hb1 : 1 ≤ b) (hjt : j - t ≤ 2 * b) :
    ∃ b1 j1 t1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ t ≤ t1 ∧ b1 ≤ 109 ∧ j1 ≤ 18 ∧ 3 * t1 ≤ j1 ∧ 1 ≤ t1 ∧
      g230PureBvpCost b1 j1 t1 (32160, 13920, 0) 61 (32160, 13920, 0) 2 ≤ 1959000000000 * (b + 7 * j) := by
  obtain ⟨ht1, ht3, h3t, hj10, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pers24B_bounds hp
  by_cases h_j6 : j ≤ 6
  · by_cases h_b19 : b ≤ 19
    · by_cases h_j4 : j ≤ 4
      · exact ⟨19, 4, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_76.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨19, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_77.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_j4 : j ≤ 4
      · exact ⟨38, 4, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_78.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨32, 6, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_79.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases h_b14 : b ≤ 14
    · by_cases h_j8 : j ≤ 8
      · exact ⟨14, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_80.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨14, 10, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_81.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases h_j8 : j ≤ 8
      · exact ⟨26, 8, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_82.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · exact ⟨18, 9, 3, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          t3c_83.trans (Nat.mul_le_mul_left _ (by omega))⟩



/-! ### 4. Coarse Tile Certificates for `t = 0` (`Row 3`) Factors in `R1`, `R2`, `R3` -/

def row3OneShotCost (b j : ℕ) (c_out : BJHCap) (lZ : ℕ) : ℕ :=
  let pb := max b (j + 1)
  let c0 : BJHCap := (max b (max j 5), max j 4, 0)
  let c1 : BJHCap := (max pb 5, max (j + 1) 4, 0)
  let c2 : BJHCap := (max pb (max (j + 2) 5), max (j + 2) 4, 1)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j + 1, 1⟩ 133437
  bvpTerm c0 c1 c2 c_out c4b lZ + cdivNat (bjhMixFast c0 c1 c2 c_out c0) (13824 * lZ) +
  cdivNat (bjhMixFast c0 c1 c2 c_out c_out) 13824

def row2ElimCost (B J : ℕ) : ℕ :=
  let B2 := max 2 B
  let tot := 1 + 267339 * (B2 - 1)
  let top := min tot (267339 * (max J 1 - 1) + 133671)
  let mb := B2 * top + J * (tot - top)
  cdivNat (82482 * mb + 46221 * (B2 * B2)) 46221

def row3R3Cost (b j : ℕ) : ℕ :=
  let pb := max b (j + 1)
  let bf := max pb (max (j + 2) 5)
  let jf := max (j + 1) 4
  let c0 : BJHCap := (bf, jf, 0)
  let c1 : BJHCap := (max b (max j 4), max j 4, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j + 1, 1⟩ 133437
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j + 1, 1⟩ 133669
  bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 +
  bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 31 +
  cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824 +
  bvpTerm c0 c1 c2 (4024, 1679, 0) c4b 1 +
  (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
  enxTerm c0 c1 c2 (32160, 13920, 0) c4E 2 +
  cdivNat (bjhMixFast c0 c1 c2 (32160, 13920, 0) (32160, 13920, 0)) 13824 +
  row2ElimCost (j * b) (j * j / 2)

private theorem r3_R1_1 : row3OneShotCost 71 22 (10667, 4667, 0) 31 ≤ 124000000000 * 15 := by decide +kernel
private theorem r3_R1_2 : row3OneShotCost 142 22 (10667, 4667, 0) 31 ≤ 124000000000 * 86 := by decide +kernel
private theorem r3_R1_3 : row3OneShotCost 142 42 (10667, 4667, 0) 31 ≤ 124000000000 * 173 := by decide +kernel
private theorem r3_R1_4 : row3OneShotCost 283 42 (10667, 4667, 0) 31 ≤ 124000000000 * 157 := by decide +kernel
private theorem r3_R1_5 : row3OneShotCost 283 62 (10667, 4667, 0) 31 ≤ 124000000000 * 323 := by decide +kernel
private theorem r3_R1_6 : row3OneShotCost 283 82 (10667, 4667, 0) 31 ≤ 124000000000 * 473 := by decide +kernel
private theorem r3_R1_7 : row3OneShotCost 565 42 (10667, 4667, 0) 31 ≤ 124000000000 * 298 := by decide +kernel
private theorem r3_R1_8 : row3OneShotCost 424 62 (10667, 4667, 0) 31 ≤ 124000000000 * 585 := by decide +kernel
private theorem r3_R1_9 : row3OneShotCost 424 82 (10667, 4667, 0) 31 ≤ 124000000000 * 725 := by decide +kernel
private theorem r3_R1_10 : row3OneShotCost 565 62 (10667, 4667, 0) 31 ≤ 124000000000 * 726 := by decide +kernel
private theorem r3_R1_11 : row3OneShotCost 565 82 (10667, 4667, 0) 31 ≤ 124000000000 * 866 := by decide +kernel
private theorem r3_R1_12 : row3OneShotCost 172 120 (10667, 4667, 0) 31 ≤ 124000000000 * 623 := by decide +kernel
private theorem r3_R1_13 : row3OneShotCost 302 101 (10667, 4667, 0) 31 ≤ 124000000000 * 754 := by decide +kernel
private theorem r3_R1_14 : row3OneShotCost 237 120 (10667, 4667, 0) 31 ≤ 124000000000 * 887 := by decide +kernel
private theorem r3_R1_15 : row3OneShotCost 302 111 (10667, 4667, 0) 31 ≤ 124000000000 * 952 := by decide +kernel
private theorem r3_R1_16 : row3OneShotCost 302 120 (10667, 4667, 0) 31 ≤ 124000000000 * 1022 := by decide +kernel
private theorem r3_R1_17 : row3OneShotCost 178 137 (10667, 4667, 0) 31 ≤ 124000000000 * 908 := by decide +kernel
private theorem r3_R1_18 : row3OneShotCost 177 153 (10667, 4667, 0) 31 ≤ 124000000000 * 1035 := by decide +kernel
private theorem r3_R1_19 : row3OneShotCost 237 129 (10667, 4667, 0) 31 ≤ 124000000000 * 1026 := by decide +kernel
private theorem r3_R1_20 : row3OneShotCost 233 137 (10667, 4667, 0) 31 ≤ 124000000000 * 1089 := by decide +kernel
private theorem r3_R1_21 : row3OneShotCost 267 129 (10667, 4667, 0) 31 ≤ 124000000000 * 1085 := by decide +kernel
private theorem r3_R1_22 : row3OneShotCost 296 125 (10667, 4667, 0) 31 ≤ 124000000000 * 1115 := by decide +kernel
private theorem r3_R1_23 : row3OneShotCost 367 101 (10667, 4667, 0) 31 ≤ 124000000000 * 884 := by decide +kernel
private theorem r3_R1_24 : row3OneShotCost 432 92 (10667, 4667, 0) 31 ≤ 124000000000 * 949 := by decide +kernel
private theorem r3_R1_25 : row3OneShotCost 432 101 (10667, 4667, 0) 31 ≤ 124000000000 * 1019 := by decide +kernel
private theorem r3_R1_26 : row3OneShotCost 334 111 (10667, 4667, 0) 31 ≤ 124000000000 * 1017 := by decide +kernel
private theorem r3_R1_27 : row3OneShotCost 366 111 (10667, 4667, 0) 31 ≤ 124000000000 * 1049 := by decide +kernel
private theorem r3_R1_28a : row3OneShotCost 331 116 (10667, 4667, 0) 31 ≤ 124000000000 * 1087 := by decide +kernel
private theorem r3_R1_28b : row3OneShotCost 331 120 (10667, 4667, 0) 31 ≤ 124000000000 * 1122 := by decide +kernel
private theorem r3_R1_29 : row3OneShotCost 359 115 (10667, 4667, 0) 31 ≤ 124000000000 * 1116 := by decide +kernel
private theorem r3_R1_30 : row3OneShotCost 398 106 (10667, 4667, 0) 31 ≤ 124000000000 * 1081 := by decide +kernel
private theorem r3_R1_31 : row3OneShotCost 394 110 (10667, 4667, 0) 31 ≤ 124000000000 * 1116 := by decide +kernel
private theorem r3_R1_32 : row3OneShotCost 429 106 (10667, 4667, 0) 31 ≤ 124000000000 * 1113 := by decide +kernel
private theorem r3_R1_33 : row3OneShotCost 497 92 (10667, 4667, 0) 31 ≤ 124000000000 * 1014 := by decide +kernel
private theorem r3_R1_34 : row3OneShotCost 462 101 (10667, 4667, 0) 31 ≤ 124000000000 * 1084 := by decide +kernel
private theorem r3_R1_35 : row3OneShotCost 492 97 (10667, 4667, 0) 31 ≤ 124000000000 * 1114 := by decide +kernel
private theorem r3_R1_36 : row3OneShotCost 562 92 (10667, 4667, 0) 31 ≤ 124000000000 * 1079 := by decide +kernel
private theorem r3_R1_37 : row3OneShotCost 847 42 (10667, 4667, 0) 31 ≤ 124000000000 * 580 := by decide +kernel
private theorem r3_R1_38 : row3OneShotCost 704 62 (10667, 4667, 0) 31 ≤ 124000000000 * 867 := by decide +kernel
private theorem r3_R1_39 : row3OneShotCost 634 82 (10667, 4667, 0) 31 ≤ 124000000000 * 1007 := by decide +kernel
private theorem r3_R1_40 : row3OneShotCost 702 72 (10667, 4667, 0) 31 ≤ 124000000000 * 1076 := by decide +kernel
private theorem r3_R1_41 : row3OneShotCost 842 62 (10667, 4667, 0) 31 ≤ 124000000000 * 1006 := by decide +kernel
private theorem r3_R1_42 : row3OneShotCost 1129 42 (10667, 4667, 0) 31 ≤ 124000000000 * 862 := by decide +kernel

private theorem r3_R2_43 : row3OneShotCost 94 15 (32160, 13920, 0) 23 ≤ 219000000000 * 15 := by decide +kernel
private theorem r3_R2_44 : row3OneShotCost 94 28 (32160, 13920, 0) 23 ≤ 219000000000 * 120 := by decide +kernel
private theorem r3_R2_45 : row3OneShotCost 188 28 (32160, 13920, 0) 23 ≤ 219000000000 * 109 := by decide +kernel
private theorem r3_R2_46 : row3OneShotCost 188 42 (32160, 13920, 0) 23 ≤ 219000000000 * 218 := by decide +kernel
private theorem r3_R2_47 : row3OneShotCost 188 55 (32160, 13920, 0) 23 ≤ 219000000000 * 323 := by decide +kernel
private theorem r3_R2_48 : row3OneShotCost 376 28 (32160, 13920, 0) 23 ≤ 219000000000 * 203 := by decide +kernel
private theorem r3_R2_49 : row3OneShotCost 282 42 (32160, 13920, 0) 23 ≤ 219000000000 * 392 := by decide +kernel
private theorem r3_R2_50 : row3OneShotCost 282 55 (32160, 13920, 0) 23 ≤ 219000000000 * 490 := by decide +kernel
private theorem r3_R2_51 : row3OneShotCost 376 42 (32160, 13920, 0) 23 ≤ 219000000000 * 486 := by decide +kernel
private theorem r3_R2_52 : row3OneShotCost 376 55 (32160, 13920, 0) 23 ≤ 219000000000 * 584 := by decide +kernel
private theorem r3_R2_53 : row3OneShotCost 114 80 (32160, 13920, 0) 23 ≤ 219000000000 * 420 := by decide +kernel
private theorem r3_R2_54 : row3OneShotCost 201 68 (32160, 13920, 0) 23 ≤ 219000000000 * 507 := by decide +kernel
private theorem r3_R2_55 : row3OneShotCost 158 80 (32160, 13920, 0) 23 ≤ 219000000000 * 598 := by decide +kernel
private theorem r3_R2_56 : row3OneShotCost 201 74 (32160, 13920, 0) 23 ≤ 219000000000 * 642 := by decide +kernel
private theorem r3_R2_57 : row3OneShotCost 201 80 (32160, 13920, 0) 23 ≤ 219000000000 * 684 := by decide +kernel
private theorem r3_R2_58 : row3OneShotCost 120 92 (32160, 13920, 0) 23 ≤ 219000000000 * 608 := by decide +kernel
private theorem r3_R2_59 : row3OneShotCost 115 102 (32160, 13920, 0) 23 ≤ 219000000000 * 698 := by decide +kernel
private theorem r3_R2_60 : row3OneShotCost 160 86 (32160, 13920, 0) 23 ≤ 219000000000 * 688 := by decide +kernel
private theorem r3_R2_61 : row3OneShotCost 157 92 (32160, 13920, 0) 23 ≤ 219000000000 * 730 := by decide +kernel
private theorem r3_R2_62 : row3OneShotCost 180 86 (32160, 13920, 0) 23 ≤ 219000000000 * 728 := by decide +kernel
private theorem r3_R2_63 : row3OneShotCost 199 83 (32160, 13920, 0) 23 ≤ 219000000000 * 748 := by decide +kernel
private theorem r3_R2_64 : row3OneShotCost 245 68 (32160, 13920, 0) 23 ≤ 219000000000 * 594 := by decide +kernel
private theorem r3_R2_65 : row3OneShotCost 288 62 (32160, 13920, 0) 23 ≤ 219000000000 * 638 := by decide +kernel
private theorem r3_R2_66 : row3OneShotCost 288 68 (32160, 13920, 0) 23 ≤ 219000000000 * 687 := by decide +kernel
private theorem r3_R2_67a : row3OneShotCost 222 74 (32160, 13920, 0) 23 ≤ 219000000000 * 685 := by decide +kernel
private theorem r3_R2_67b : row3OneShotCost 242 74 (32160, 13920, 0) 23 ≤ 219000000000 * 706 := by decide +kernel
private theorem r3_R2_68 : row3OneShotCost 221 77 (32160, 13920, 0) 23 ≤ 219000000000 * 727 := by decide +kernel
private theorem r3_R2_69 : row3OneShotCost 220 80 (32160, 13920, 0) 23 ≤ 219000000000 * 748 := by decide +kernel
private theorem r3_R2_70 : row3OneShotCost 241 77 (32160, 13920, 0) 23 ≤ 219000000000 * 747 := by decide +kernel
private theorem r3_R2_71 : row3OneShotCost 263 71 (32160, 13920, 0) 23 ≤ 219000000000 * 726 := by decide +kernel
private theorem r3_R2_72 : row3OneShotCost 262 74 (32160, 13920, 0) 23 ≤ 219000000000 * 747 := by decide +kernel
private theorem r3_R2_73 : row3OneShotCost 283 71 (32160, 13920, 0) 23 ≤ 219000000000 * 747 := by decide +kernel
private theorem r3_R2_74 : row3OneShotCost 331 62 (32160, 13920, 0) 23 ≤ 219000000000 * 681 := by decide +kernel
private theorem r3_R2_75a : row3OneShotCost 307 65 (32160, 13920, 0) 23 ≤ 219000000000 * 730 := by decide +kernel
private theorem r3_R2_75b : row3OneShotCost 307 68 (32160, 13920, 0) 23 ≤ 219000000000 * 751 := by decide +kernel
private theorem r3_R2_76 : row3OneShotCost 325 65 (32160, 13920, 0) 23 ≤ 219000000000 * 749 := by decide +kernel
private theorem r3_R2_77 : row3OneShotCost 353 62 (32160, 13920, 0) 23 ≤ 219000000000 * 724 := by decide +kernel
private theorem r3_R2_78 : row3OneShotCost 374 58 (32160, 13920, 0) 23 ≤ 219000000000 * 746 := by decide +kernel
private theorem r3_R2_79 : row3OneShotCost 564 28 (32160, 13920, 0) 23 ≤ 219000000000 * 391 := by decide +kernel
private theorem r3_R2_80 : row3OneShotCost 470 42 (32160, 13920, 0) 23 ≤ 219000000000 * 580 := by decide +kernel
private theorem r3_R2_81 : row3OneShotCost 421 55 (32160, 13920, 0) 23 ≤ 219000000000 * 678 := by decide +kernel
private theorem r3_R2_82 : row3OneShotCost 465 49 (32160, 13920, 0) 23 ≤ 219000000000 * 723 := by decide +kernel
private theorem r3_R2_83 : row3OneShotCost 563 42 (32160, 13920, 0) 23 ≤ 219000000000 * 674 := by decide +kernel
private theorem r3_R2_84 : row3OneShotCost 752 28 (32160, 13920, 0) 23 ≤ 219000000000 * 579 := by decide +kernel

private theorem r3_R3_85 : row3R3Cost 74 12 ≤ 1273000000000 * 15 := by decide +kernel
private theorem r3_R3_86 : row3R3Cost 74 22 ≤ 1273000000000 * 98 := by decide +kernel
private theorem r3_R3_87 : row3R3Cost 147 22 ≤ 1273000000000 * 89 := by decide +kernel
private theorem r3_R3_88 : row3R3Cost 147 33 ≤ 1273000000000 * 173 := by decide +kernel
private theorem r3_R3_89 : row3R3Cost 147 43 ≤ 1273000000000 * 255 := by decide +kernel
private theorem r3_R3_90 : row3R3Cost 293 22 ≤ 1273000000000 * 162 := by decide +kernel
private theorem r3_R3_91 : row3R3Cost 220 33 ≤ 1273000000000 * 309 := by decide +kernel
private theorem r3_R3_92 : row3R3Cost 220 43 ≤ 1273000000000 * 386 := by decide +kernel
private theorem r3_R3_93 : row3R3Cost 293 33 ≤ 1273000000000 * 382 := by decide +kernel
private theorem r3_R3_94 : row3R3Cost 257 43 ≤ 1273000000000 * 459 := by decide +kernel
private theorem r3_R3_95 : row3R3Cost 293 43 ≤ 1273000000000 * 496 := by decide +kernel
private theorem r3_R3_96 : row3R3Cost 89 53 ≤ 1273000000000 * 330 := by decide +kernel
private theorem r3_R3_97 : row3R3Cost 89 63 ≤ 1273000000000 * 405 := by decide +kernel
private theorem r3_R3_98 : row3R3Cost 157 53 ≤ 1273000000000 * 398 := by decide +kernel
private theorem r3_R3_99 : row3R3Cost 123 63 ≤ 1273000000000 * 468 := by decide +kernel
private theorem r3_R3_100 : row3R3Cost 157 58 ≤ 1273000000000 * 502 := by decide +kernel
private theorem r3_R3_101 : row3R3Cost 140 63 ≤ 1273000000000 * 537 := by decide +kernel
private theorem r3_R3_102 : row3R3Cost 157 61 ≤ 1273000000000 * 554 := by decide +kernel
private theorem r3_R3_103 : row3R3Cost 157 63 ≤ 1273000000000 * 575 := by decide +kernel
private theorem r3_R3_104 : row3R3Cost 92 72 ≤ 1273000000000 * 480 := by decide +kernel
private theorem r3_R3_105 : row3R3Cost 63 80 ≤ 1273000000000 * 548 := by decide +kernel
private theorem r3_R3_106 : row3R3Cost 89 76 ≤ 1273000000000 * 575 := by decide +kernel
private theorem r3_R3_107 : row3R3Cost 122 68 ≤ 1273000000000 * 541 := by decide +kernel
private theorem r3_R3_108 : row3R3Cost 117 72 ≤ 1273000000000 * 576 := by decide +kernel
private theorem r3_R3_109 : row3R3Cost 137 66 ≤ 1273000000000 * 571 := by decide +kernel
private theorem r3_R3_110 : row3R3Cost 131 68 ≤ 1273000000000 * 592 := by decide +kernel
private theorem r3_R3_111 : row3R3Cost 145 66 ≤ 1273000000000 * 586 := by decide +kernel
private theorem r3_R3_112 : row3R3Cost 152 64 ≤ 1273000000000 * 594 := by decide +kernel
private theorem r3_R3_113 : row3R3Cost 191 48 ≤ 1273000000000 * 466 := by decide +kernel
private theorem r3_R3_114 : row3R3Cost 191 53 ≤ 1273000000000 * 501 := by decide +kernel
private theorem r3_R3_115 : row3R3Cost 225 48 ≤ 1273000000000 * 500 := by decide +kernel
private theorem r3_R3_116 : row3R3Cost 208 53 ≤ 1273000000000 * 535 := by decide +kernel
private theorem r3_R3_117 : row3R3Cost 225 51 ≤ 1273000000000 * 552 := by decide +kernel
private theorem r3_R3_118 : row3R3Cost 225 53 ≤ 1273000000000 * 573 := by decide +kernel
private theorem r3_R3_119 : row3R3Cost 174 58 ≤ 1273000000000 * 536 := by decide +kernel
private theorem r3_R3_120 : row3R3Cost 190 56 ≤ 1273000000000 * 553 := by decide +kernel
private theorem r3_R3_121 : row3R3Cost 190 58 ≤ 1273000000000 * 574 := by decide +kernel
private theorem r3_R3_122 : row3R3Cost 165 61 ≤ 1273000000000 * 571 := by decide +kernel
private theorem r3_R3_123 : row3R3Cost 172 61 ≤ 1273000000000 * 579 := by decide +kernel
private theorem r3_R3_124 : row3R3Cost 166 63 ≤ 1273000000000 * 592 := by decide +kernel
private theorem r3_R3_125 : row3R3Cost 180 60 ≤ 1273000000000 * 586 := by decide +kernel
private theorem r3_R3_126 : row3R3Cost 173 61 ≤ 1273000000000 * 600 := by decide +kernel
private theorem r3_R3_127 : row3R3Cost 187 59 ≤ 1273000000000 * 594 := by decide +kernel
private theorem r3_R3_128 : row3R3Cost 198 56 ≤ 1273000000000 * 569 := by decide +kernel
private theorem r3_R3_129 : row3R3Cost 206 56 ≤ 1273000000000 * 577 := by decide +kernel
private theorem r3_R3_130 : row3R3Cost 196 58 ≤ 1273000000000 * 590 := by decide +kernel
private theorem r3_R3_131 : row3R3Cost 201 57 ≤ 1273000000000 * 596 := by decide +kernel
private theorem r3_R3_132 : row3R3Cost 214 55 ≤ 1273000000000 * 585 := by decide +kernel
private theorem r3_R3_133 : row3R3Cost 208 56 ≤ 1273000000000 * 599 := by decide +kernel
private theorem r3_R3_134 : row3R3Cost 222 55 ≤ 1273000000000 * 593 := by decide +kernel
private theorem r3_R3_135 : row3R3Cost 259 48 ≤ 1273000000000 * 534 := by decide +kernel
private theorem r3_R3_136 : row3R3Cost 241 51 ≤ 1273000000000 * 569 := by decide +kernel
private theorem r3_R3_137 : row3R3Cost 236 53 ≤ 1273000000000 * 590 := by decide +kernel
private theorem r3_R3_138 : row3R3Cost 249 51 ≤ 1273000000000 * 585 := by decide +kernel
private theorem r3_R3_139 : row3R3Cost 257 50 ≤ 1273000000000 * 593 := by decide +kernel
private theorem r3_R3_140 : row3R3Cost 276 48 ≤ 1273000000000 * 568 := by decide +kernel
private theorem r3_R3_141 : row3R3Cost 292 46 ≤ 1273000000000 * 585 := by decide +kernel
private theorem r3_R3_142 : row3R3Cost 440 22 ≤ 1273000000000 * 308 := by decide +kernel
private theorem r3_R3_143 : row3R3Cost 366 33 ≤ 1273000000000 * 455 := by decide +kernel
private theorem r3_R3_144 : row3R3Cost 328 43 ≤ 1273000000000 * 532 := by decide +kernel
private theorem r3_R3_145 : row3R3Cost 362 38 ≤ 1273000000000 * 567 := by decide +kernel
private theorem r3_R3_146 : row3R3Cost 439 33 ≤ 1273000000000 * 528 := by decide +kernel
private theorem r3_R3_147 : row3R3Cost 586 22 ≤ 1273000000000 * 455 := by decide +kernel

theorem row3R1_tile {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 1143) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 1143 ∧ j1 ≤ 163 ∧
      row3OneShotCost b1 j1 (10667, 4667, 0) 31 ≤ 124000000000 * (b + 7 * j) := by
  by_cases h_b565 : b ≤ 565
  ·
    by_cases h_j82 : j ≤ 82
    ·
      by_cases h_b283 : b ≤ 283
      ·
        by_cases h_j42 : j ≤ 42
        ·
          by_cases h_b142 : b ≤ 142
          ·
            by_cases h_j22 : j ≤ 22
            ·
              by_cases h_b71 : b ≤ 71
              ·
                exact ⟨71, 22, by omega, by omega, by omega, by omega, r3_R1_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨142, 22, by omega, by omega, by omega, by omega, r3_R1_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨142, 42, by omega, by omega, by omega, by omega, r3_R1_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨283, 42, by omega, by omega, by omega, by omega, r3_R1_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j62 : j ≤ 62
          ·
            exact ⟨283, 62, by omega, by omega, by omega, by omega, r3_R1_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨283, 82, by omega, by omega, by omega, by omega, r3_R1_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j42 : j ≤ 42
        ·
          exact ⟨565, 42, by omega, by omega, by omega, by omega, r3_R1_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b424 : b ≤ 424
          ·
            by_cases h_j62 : j ≤ 62
            ·
              exact ⟨424, 62, by omega, by omega, by omega, by omega, r3_R1_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨424, 82, by omega, by omega, by omega, by omega, r3_R1_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j62 : j ≤ 62
            ·
              exact ⟨565, 62, by omega, by omega, by omega, by omega, r3_R1_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨565, 82, by omega, by omega, by omega, by omega, r3_R1_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_b302 : b ≤ 302
      ·
        by_cases h_j120 : j ≤ 120
        ·
          by_cases h_b172 : b ≤ 172
          ·
            exact ⟨172, 120, by omega, by omega, by omega, by omega, r3_R1_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j101 : j ≤ 101
            ·
              exact ⟨302, 101, by omega, by omega, by omega, by omega, r3_R1_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b237 : b ≤ 237
              ·
                exact ⟨237, 120, by omega, by omega, by omega, by omega, r3_R1_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_j111 : j ≤ 111
                ·
                  exact ⟨302, 111, by omega, by omega, by omega, by omega, r3_R1_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨302, 120, by omega, by omega, by omega, by omega, r3_R1_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b178 : b ≤ 178
          ·
            by_cases h_j137 : j ≤ 137
            ·
              exact ⟨178, 137, by omega, by omega, by omega, by omega, r3_R1_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨177, 153, by omega, by omega, by omega, by omega, r3_R1_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b237 : b ≤ 237
            ·
              by_cases h_j129 : j ≤ 129
              ·
                exact ⟨237, 129, by omega, by omega, by omega, by omega, r3_R1_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨233, 137, by omega, by omega, by omega, by omega, r3_R1_20.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b267 : b ≤ 267
              ·
                exact ⟨267, 129, by omega, by omega, by omega, by omega, r3_R1_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨296, 125, by omega, by omega, by omega, by omega, r3_R1_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b432 : b ≤ 432
        ·
          by_cases h_j101 : j ≤ 101
          ·
            by_cases h_b367 : b ≤ 367
            ·
              exact ⟨367, 101, by omega, by omega, by omega, by omega, r3_R1_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j92 : j ≤ 92
              ·
                exact ⟨432, 92, by omega, by omega, by omega, by omega, r3_R1_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨432, 101, by omega, by omega, by omega, by omega, r3_R1_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b366 : b ≤ 366
            ·
              by_cases h_j111 : j ≤ 111
              ·
                by_cases h_b334 : b ≤ 334
                ·
                  exact ⟨334, 111, by omega, by omega, by omega, by omega, r3_R1_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨366, 111, by omega, by omega, by omega, by omega, r3_R1_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b331 : b ≤ 331
                ·
                  by_cases h_j116 : j ≤ 116
                  · exact ⟨331, 116, by omega, by omega, by omega, by omega, r3_R1_28a.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  · exact ⟨331, 120, by omega, by omega, by omega, by omega, r3_R1_28b.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨359, 115, by omega, by omega, by omega, by omega, r3_R1_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b398 : b ≤ 398
              ·
                by_cases h_j106 : j ≤ 106
                ·
                  exact ⟨398, 106, by omega, by omega, by omega, by omega, r3_R1_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨394, 110, by omega, by omega, by omega, by omega, r3_R1_31.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨429, 106, by omega, by omega, by omega, by omega, r3_R1_32.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b497 : b ≤ 497
          ·
            by_cases h_j92 : j ≤ 92
            ·
              exact ⟨497, 92, by omega, by omega, by omega, by omega, r3_R1_33.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b462 : b ≤ 462
              ·
                exact ⟨462, 101, by omega, by omega, by omega, by omega, r3_R1_34.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨492, 97, by omega, by omega, by omega, by omega, r3_R1_35.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨562, 92, by omega, by omega, by omega, by omega, r3_R1_36.trans (Nat.mul_le_mul_left _ (by omega))⟩
  ·
    by_cases h_b847 : b ≤ 847
    ·
      by_cases h_j42 : j ≤ 42
      ·
        exact ⟨847, 42, by omega, by omega, by omega, by omega, r3_R1_37.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b704 : b ≤ 704
        ·
          by_cases h_j62 : j ≤ 62
          ·
            exact ⟨704, 62, by omega, by omega, by omega, by omega, r3_R1_38.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b634 : b ≤ 634
            ·
              exact ⟨634, 82, by omega, by omega, by omega, by omega, r3_R1_39.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨702, 72, by omega, by omega, by omega, by omega, r3_R1_40.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          exact ⟨842, 62, by omega, by omega, by omega, by omega, r3_R1_41.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      exact ⟨1129, 42, by omega, by omega, by omega, by omega, r3_R1_42.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem row3R2_tile {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 766) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 766 ∧ j1 ≤ 109 ∧
      row3OneShotCost b1 j1 (32160, 13920, 0) 23 ≤ 219000000000 * (b + 7 * j) := by
  by_cases h_b376 : b ≤ 376
  ·
    by_cases h_j55 : j ≤ 55
    ·
      by_cases h_b188 : b ≤ 188
      ·
        by_cases h_j28 : j ≤ 28
        ·
          by_cases h_b94 : b ≤ 94
          ·
            by_cases h_j15 : j ≤ 15
            ·
              exact ⟨94, 15, by omega, by omega, by omega, by omega, r3_R2_43.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨94, 28, by omega, by omega, by omega, by omega, r3_R2_44.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨188, 28, by omega, by omega, by omega, by omega, r3_R2_45.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j42 : j ≤ 42
          ·
            exact ⟨188, 42, by omega, by omega, by omega, by omega, r3_R2_46.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨188, 55, by omega, by omega, by omega, by omega, r3_R2_47.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j28 : j ≤ 28
        ·
          exact ⟨376, 28, by omega, by omega, by omega, by omega, r3_R2_48.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b282 : b ≤ 282
          ·
            by_cases h_j42 : j ≤ 42
            ·
              exact ⟨282, 42, by omega, by omega, by omega, by omega, r3_R2_49.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨282, 55, by omega, by omega, by omega, by omega, r3_R2_50.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j42 : j ≤ 42
            ·
              exact ⟨376, 42, by omega, by omega, by omega, by omega, r3_R2_51.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨376, 55, by omega, by omega, by omega, by omega, r3_R2_52.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_b201 : b ≤ 201
      ·
        by_cases h_j80 : j ≤ 80
        ·
          by_cases h_b114 : b ≤ 114
          ·
            exact ⟨114, 80, by omega, by omega, by omega, by omega, r3_R2_53.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j68 : j ≤ 68
            ·
              exact ⟨201, 68, by omega, by omega, by omega, by omega, r3_R2_54.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b158 : b ≤ 158
              ·
                exact ⟨158, 80, by omega, by omega, by omega, by omega, r3_R2_55.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_j74 : j ≤ 74
                ·
                  exact ⟨201, 74, by omega, by omega, by omega, by omega, r3_R2_56.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨201, 80, by omega, by omega, by omega, by omega, r3_R2_57.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b120 : b ≤ 120
          ·
            by_cases h_j92 : j ≤ 92
            ·
              exact ⟨120, 92, by omega, by omega, by omega, by omega, r3_R2_58.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨115, 102, by omega, by omega, by omega, by omega, r3_R2_59.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b160 : b ≤ 160
            ·
              by_cases h_j86 : j ≤ 86
              ·
                exact ⟨160, 86, by omega, by omega, by omega, by omega, r3_R2_60.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨157, 92, by omega, by omega, by omega, by omega, r3_R2_61.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b180 : b ≤ 180
              ·
                exact ⟨180, 86, by omega, by omega, by omega, by omega, r3_R2_62.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨199, 83, by omega, by omega, by omega, by omega, r3_R2_63.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b288 : b ≤ 288
        ·
          by_cases h_j68 : j ≤ 68
          ·
            by_cases h_b245 : b ≤ 245
            ·
              exact ⟨245, 68, by omega, by omega, by omega, by omega, r3_R2_64.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j62 : j ≤ 62
              ·
                exact ⟨288, 62, by omega, by omega, by omega, by omega, r3_R2_65.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨288, 68, by omega, by omega, by omega, by omega, r3_R2_66.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b242 : b ≤ 242
            ·
              by_cases h_j74 : j ≤ 74
              ·
                by_cases h_b222 : b ≤ 222
                · exact ⟨222, 74, by omega, by omega, by omega, by omega, r3_R2_67a.trans (Nat.mul_le_mul_left _ (by omega))⟩
                · exact ⟨242, 74, by omega, by omega, by omega, by omega, r3_R2_67b.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b221 : b ≤ 221
                ·
                  by_cases h_j77 : j ≤ 77
                  ·
                    exact ⟨221, 77, by omega, by omega, by omega, by omega, r3_R2_68.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨220, 80, by omega, by omega, by omega, by omega, r3_R2_69.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨241, 77, by omega, by omega, by omega, by omega, r3_R2_70.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b263 : b ≤ 263
              ·
                by_cases h_j71 : j ≤ 71
                ·
                  exact ⟨263, 71, by omega, by omega, by omega, by omega, r3_R2_71.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨262, 74, by omega, by omega, by omega, by omega, r3_R2_72.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨283, 71, by omega, by omega, by omega, by omega, r3_R2_73.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b331 : b ≤ 331
          ·
            by_cases h_j62 : j ≤ 62
            ·
              exact ⟨331, 62, by omega, by omega, by omega, by omega, r3_R2_74.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b307 : b ≤ 307
              ·
                by_cases h_j65 : j ≤ 65
                · exact ⟨307, 65, by omega, by omega, by omega, by omega, r3_R2_75a.trans (Nat.mul_le_mul_left _ (by omega))⟩
                · exact ⟨307, 68, by omega, by omega, by omega, by omega, r3_R2_75b.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨325, 65, by omega, by omega, by omega, by omega, r3_R2_76.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b353 : b ≤ 353
            ·
              exact ⟨353, 62, by omega, by omega, by omega, by omega, r3_R2_77.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨374, 58, by omega, by omega, by omega, by omega, r3_R2_78.trans (Nat.mul_le_mul_left _ (by omega))⟩
  ·
    by_cases h_b564 : b ≤ 564
    ·
      by_cases h_j28 : j ≤ 28
      ·
        exact ⟨564, 28, by omega, by omega, by omega, by omega, r3_R2_79.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b470 : b ≤ 470
        ·
          by_cases h_j42 : j ≤ 42
          ·
            exact ⟨470, 42, by omega, by omega, by omega, by omega, r3_R2_80.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b421 : b ≤ 421
            ·
              exact ⟨421, 55, by omega, by omega, by omega, by omega, r3_R2_81.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨465, 49, by omega, by omega, by omega, by omega, r3_R2_82.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          exact ⟨563, 42, by omega, by omega, by omega, by omega, r3_R2_83.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      exact ⟨752, 28, by omega, by omega, by omega, by omega, r3_R2_84.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem row3R3_tile {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 600) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 600 ∧ j1 ≤ 85 ∧
      row3R3Cost b1 j1 ≤ 1273000000000 * (b + 7 * j) := by
  by_cases h_b293 : b ≤ 293
  ·
    by_cases h_j43 : j ≤ 43
    ·
      by_cases h_b147 : b ≤ 147
      ·
        by_cases h_j22 : j ≤ 22
        ·
          by_cases h_b74 : b ≤ 74
          ·
            by_cases h_j12 : j ≤ 12
            ·
              exact ⟨74, 12, by omega, by omega, by omega, by omega, r3_R3_85.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨74, 22, by omega, by omega, by omega, by omega, r3_R3_86.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨147, 22, by omega, by omega, by omega, by omega, r3_R3_87.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j33 : j ≤ 33
          ·
            exact ⟨147, 33, by omega, by omega, by omega, by omega, r3_R3_88.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨147, 43, by omega, by omega, by omega, by omega, r3_R3_89.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j22 : j ≤ 22
        ·
          exact ⟨293, 22, by omega, by omega, by omega, by omega, r3_R3_90.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b220 : b ≤ 220
          ·
            by_cases h_j33 : j ≤ 33
            ·
              exact ⟨220, 33, by omega, by omega, by omega, by omega, r3_R3_91.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨220, 43, by omega, by omega, by omega, by omega, r3_R3_92.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j33 : j ≤ 33
            ·
              exact ⟨293, 33, by omega, by omega, by omega, by omega, r3_R3_93.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b257 : b ≤ 257
              ·
                exact ⟨257, 43, by omega, by omega, by omega, by omega, r3_R3_94.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨293, 43, by omega, by omega, by omega, by omega, r3_R3_95.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_b157 : b ≤ 157
      ·
        by_cases h_j63 : j ≤ 63
        ·
          by_cases h_b89 : b ≤ 89
          ·
            by_cases h_j53 : j ≤ 53
            ·
              exact ⟨89, 53, by omega, by omega, by omega, by omega, r3_R3_96.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨89, 63, by omega, by omega, by omega, by omega, r3_R3_97.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j53 : j ≤ 53
            ·
              exact ⟨157, 53, by omega, by omega, by omega, by omega, r3_R3_98.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b123 : b ≤ 123
              ·
                exact ⟨123, 63, by omega, by omega, by omega, by omega, r3_R3_99.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_j58 : j ≤ 58
                ·
                  exact ⟨157, 58, by omega, by omega, by omega, by omega, r3_R3_100.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b140 : b ≤ 140
                  ·
                    exact ⟨140, 63, by omega, by omega, by omega, by omega, r3_R3_101.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_j61 : j ≤ 61
                    ·
                      exact ⟨157, 61, by omega, by omega, by omega, by omega, r3_R3_102.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨157, 63, by omega, by omega, by omega, by omega, r3_R3_103.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b92 : b ≤ 92
          ·
            by_cases h_j72 : j ≤ 72
            ·
              exact ⟨92, 72, by omega, by omega, by omega, by omega, r3_R3_104.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b63 : b ≤ 63
              ·
                exact ⟨63, 80, by omega, by omega, by omega, by omega, r3_R3_105.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨89, 76, by omega, by omega, by omega, by omega, r3_R3_106.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b122 : b ≤ 122
            ·
              by_cases h_j68 : j ≤ 68
              ·
                exact ⟨122, 68, by omega, by omega, by omega, by omega, r3_R3_107.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨117, 72, by omega, by omega, by omega, by omega, r3_R3_108.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b137 : b ≤ 137
              ·
                by_cases h_j66 : j ≤ 66
                ·
                  exact ⟨137, 66, by omega, by omega, by omega, by omega, r3_R3_109.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨131, 68, by omega, by omega, by omega, by omega, r3_R3_110.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b145 : b ≤ 145
                ·
                  exact ⟨145, 66, by omega, by omega, by omega, by omega, r3_R3_111.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨152, 64, by omega, by omega, by omega, by omega, r3_R3_112.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b225 : b ≤ 225
        ·
          by_cases h_j53 : j ≤ 53
          ·
            by_cases h_b191 : b ≤ 191
            ·
              by_cases h_j48 : j ≤ 48
              ·
                exact ⟨191, 48, by omega, by omega, by omega, by omega, r3_R3_113.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨191, 53, by omega, by omega, by omega, by omega, r3_R3_114.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j48 : j ≤ 48
              ·
                exact ⟨225, 48, by omega, by omega, by omega, by omega, r3_R3_115.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b208 : b ≤ 208
                ·
                  exact ⟨208, 53, by omega, by omega, by omega, by omega, r3_R3_116.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_j51 : j ≤ 51
                  ·
                    exact ⟨225, 51, by omega, by omega, by omega, by omega, r3_R3_117.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨225, 53, by omega, by omega, by omega, by omega, r3_R3_118.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b190 : b ≤ 190
            ·
              by_cases h_j58 : j ≤ 58
              ·
                by_cases h_b174 : b ≤ 174
                ·
                  exact ⟨174, 58, by omega, by omega, by omega, by omega, r3_R3_119.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_j56 : j ≤ 56
                  ·
                    exact ⟨190, 56, by omega, by omega, by omega, by omega, r3_R3_120.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨190, 58, by omega, by omega, by omega, by omega, r3_R3_121.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b172 : b ≤ 172
                ·
                  by_cases h_j61 : j ≤ 61
                  ·
                    by_cases h_b165 : b ≤ 165
                    ·
                      exact ⟨165, 61, by omega, by omega, by omega, by omega, r3_R3_122.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨172, 61, by omega, by omega, by omega, by omega, r3_R3_123.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨166, 63, by omega, by omega, by omega, by omega, r3_R3_124.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b180 : b ≤ 180
                  ·
                    by_cases h_j60 : j ≤ 60
                    ·
                      exact ⟨180, 60, by omega, by omega, by omega, by omega, r3_R3_125.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨173, 61, by omega, by omega, by omega, by omega, r3_R3_126.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨187, 59, by omega, by omega, by omega, by omega, r3_R3_127.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b206 : b ≤ 206
              ·
                by_cases h_j56 : j ≤ 56
                ·
                  by_cases h_b198 : b ≤ 198
                  ·
                    exact ⟨198, 56, by omega, by omega, by omega, by omega, r3_R3_128.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨206, 56, by omega, by omega, by omega, by omega, r3_R3_129.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b196 : b ≤ 196
                  ·
                    exact ⟨196, 58, by omega, by omega, by omega, by omega, r3_R3_130.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨201, 57, by omega, by omega, by omega, by omega, r3_R3_131.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b214 : b ≤ 214
                ·
                  by_cases h_j55 : j ≤ 55
                  ·
                    exact ⟨214, 55, by omega, by omega, by omega, by omega, r3_R3_132.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨208, 56, by omega, by omega, by omega, by omega, r3_R3_133.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨222, 55, by omega, by omega, by omega, by omega, r3_R3_134.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b259 : b ≤ 259
          ·
            by_cases h_j48 : j ≤ 48
            ·
              exact ⟨259, 48, by omega, by omega, by omega, by omega, r3_R3_135.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b241 : b ≤ 241
              ·
                by_cases h_j51 : j ≤ 51
                ·
                  exact ⟨241, 51, by omega, by omega, by omega, by omega, r3_R3_136.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨236, 53, by omega, by omega, by omega, by omega, r3_R3_137.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b249 : b ≤ 249
                ·
                  exact ⟨249, 51, by omega, by omega, by omega, by omega, r3_R3_138.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨257, 50, by omega, by omega, by omega, by omega, r3_R3_139.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b276 : b ≤ 276
            ·
              exact ⟨276, 48, by omega, by omega, by omega, by omega, r3_R3_140.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨292, 46, by omega, by omega, by omega, by omega, r3_R3_141.trans (Nat.mul_le_mul_left _ (by omega))⟩
  ·
    by_cases h_b440 : b ≤ 440
    ·
      by_cases h_j22 : j ≤ 22
      ·
        exact ⟨440, 22, by omega, by omega, by omega, by omega, r3_R3_142.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b366 : b ≤ 366
        ·
          by_cases h_j33 : j ≤ 33
          ·
            exact ⟨366, 33, by omega, by omega, by omega, by omega, r3_R3_143.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b328 : b ≤ 328
            ·
              exact ⟨328, 43, by omega, by omega, by omega, by omega, r3_R3_144.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨362, 38, by omega, by omega, by omega, by omega, r3_R3_145.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          exact ⟨439, 33, by omega, by omega, by omega, by omega, r3_R3_146.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      exact ⟨586, 22, by omega, by omega, by omega, by omega, r3_R3_147.trans (Nat.mul_le_mul_left _ (by omega))⟩


theorem row2_max_le : row2ElimCost 1143 163 ≤ 124000000000 * 8 := by decide +kernel

end Koala6978.Jet4.Subcase2bAncAuxDefs
