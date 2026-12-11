import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_24000_6976
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs
import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets

set_option Elab.async true
-- merged module: Jet4_Subcase2bAncAuxDefs
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bAncillaryDefs
section
set_option autoImplicit false
set_option Elab.async true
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

end

-- merged module: Jet4_Subcase2bBudgetsR3_76
section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bBudgetsR3_76

open Koala6978.Jet4.Case2C (BJHCap bjhLiftedCap)
open Koala6978.Jet4.Subcase2bBoxUb (checkFactorFailBox4Weff)
open Koala6978.Jet4.Subcase2bBudgets (bjhMixFast cdivNat bvpTerm RungNoAncTree rungZeroAncLeafCost)
open Koala6978.Jet4.Subcase2bAncAuxDefs (row3R3Cost)
open Koala6978.Jet4.Row4Bank24000_6976 (layerNeed24000_6976)
open Koala6978.Jet4.Subcase2bPers24BDefs (maxPersistentB24B)

abbrev need24K22_76 : ℕ := 682660395086093179

theorem need24K22_76_eq : layerNeed24000_6976 - 22 * 1911342284634230 = need24K22_76 := by decide

def checkRungR3Leaf76 (tb0 tb1 tj0 tj1 t0 tt1 mode bk M we : ℕ) : Bool :=
  if mode == 0 then
    decide (tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1)
  else if mode == 2 then
    decide (bk = 2 ∧ 1 ≤ M ∧ 1 ≤ we) &&
    checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 t0 1911342284634230 need24K22_76 M we &&
    decide (rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤ 1180000000000 * (tb0 + 7 * tj0))
  else false

def checkRungR3Tree76 (b0 b1 j0 j1 t0 t1 : ℕ) : RungNoAncTree → Bool
  | .empty =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    (tb1 < tb0) || (tj1 < tj0) || (tt1 < t0) || (580 < tb0 + 7 * tj0)
  | .leaf mode bk M we =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Leaf76 tb0 tb1 tj0 tj1 t0 tt1 mode bk M we
  | .splitB mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 mid tj0 tj1 t0 tt1 lo &&
    checkRungR3Tree76 (mid + 1) tb1 tj0 tj1 t0 tt1 hi
  | .splitJ mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 tb1 tj0 mid t0 tt1 lo &&
    checkRungR3Tree76 tb0 tb1 (mid + 1) tj1 t0 tt1 hi
  | .splitT mid lo hi =>
    let tj0 := max j0 (3 * t0); let tb1 := min b1 (580 - 7 * tj0)
    let tj1 := min j1 ((580 - max b0 1) / 7); let tt1 := min t1 (tj1 / 3)
    let tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    checkRungR3Tree76 tb0 tb1 tj0 tj1 t0 mid lo &&
    checkRungR3Tree76 tb0 tb1 tj0 tj1 (mid + 1) tt1 hi

theorem checkRungR3Tree76_sound : ∀ (tree : RungNoAncTree) (b0 b1 j0 j1 t0 t1 b j t : ℕ),
    checkRungR3Tree76 b0 b1 j0 j1 t0 t1 tree = true →
    b0 ≤ b → b ≤ b1 → j0 ≤ j → j ≤ j1 → t0 ≤ t → t ≤ t1 →
    1 ≤ b → 1 ≤ t0 → 3 * t ≤ j → j - t ≤ 2 * b → b + 7 * j ≤ 580 →
    ∃ tb0 tb1 tj0 tj1 tt0 tt1 mode M we : ℕ,
      tb0 ≤ b ∧ b ≤ tb1 ∧ tj0 ≤ j ∧ j ≤ tj1 ∧ tt0 ≤ t ∧ t ≤ tt1 ∧
      tb1 ≤ 580 ∧ tj1 ≤ 82 ∧ 3 * tt1 ≤ tj1 ∧ 1 ≤ tb0 ∧ 3 ≤ tj0 ∧ 1 ≤ tt0 ∧
      ((mode = 0 ∧ tj1 ≤ 10 ∧ tt1 ≤ 3 ∧ tb1 ≤ maxPersistentB24B tj1) ∨
       (mode = 2 ∧ 1 ≤ M ∧ 1 ≤ we ∧
        checkFactorFailBox4Weff 32160 13920 4320 tb0 tj0 tt0 1911342284634230
          (layerNeed24000_6976 - 22 * 1911342284634230) M we = true ∧
        rungZeroAncLeafCost tb1 tj1 tt1 2 2 M we (32160, 13920, 0) 2 ≤
          1180000000000 * (b + 7 * j))) := by
  intro tree; induction tree with
  | empty =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  | leaf mode bk M we =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 checkRungR3Leaf76 at h
    set tj0 := max j0 (3 * t0)
    set tb1 := min b1 (580 - 7 * tj0)
    set tj1 := min j1 ((580 - max b0 1) / 7)
    set tt1 := min t1 (tj1 / 3)
    set tb0 := max b0 (max 1 ((tj0 - tt1 + 1) / 2))
    have htb0 : tb0 ≤ b := by omega
    have htb1 : b ≤ tb1 := by omega
    have htj0 : tj0 ≤ j := by omega
    have htj1 : j ≤ tj1 := by omega
    have htt1 : t ≤ tt1 := by omega
    have hw_le : tb0 + 7 * tj0 ≤ b + 7 * j := by omega
    refine ⟨tb0, tb1, tj0, tj1, t0, tt1, mode, M, we, htb0, htb1, htj0, htj1, ht0, htt1,
      by omega, by omega, by omega, by omega, by omega, ht0p, ?_⟩
    by_cases hm0 : mode = 0
    · subst hm0
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact Or.inl ⟨rfl, h.1, h.2.1, h.2.2⟩
    · by_cases hm2 : mode = 2
      · subst hm2
        simp only [show (2 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at h
        rw [need24K22_76_eq]
        exact Or.inr ⟨rfl, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2.trans (Nat.mul_le_mul_left _ hw_le)⟩
      · simp [beq_false_of_ne hm0, beq_false_of_ne hm2] at h
  | splitB mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.and_eq_true] at h
    by_cases hbm : b ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) hbm (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
  | splitJ mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.and_eq_true] at h
    by_cases hjm : j ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) (by omega) (by omega) hjm ht0 (by omega) h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) ht0 (by omega) h1 ht0p h3t hjt hw
  | splitT mid lo hi ihlo ihhi =>
    intro b0 b1 j0 j1 t0 t1 b j t h hb0 hb1 hj0 hj1 ht0 ht1 h1 ht0p h3t hjt hw
    unfold checkRungR3Tree76 at h; simp only [Bool.and_eq_true] at h
    by_cases htm : t ≤ mid
    · exact ihlo _ _ _ _ _ _ b j t h.1 (by omega) (by omega) (by omega) (by omega) ht0 htm h1 ht0p h3t hjt hw
    · exact ihhi _ _ _ _ _ _ b j t h.2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1 (by omega) h3t hjt hw

private def treeR3_76_c0 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_76_c0_ok :
    checkRungR3Tree76 1 11 3 10 1 3 treeR3_76_c0 = true := by
  decide +kernel

private def treeR3_76_c1 : RungNoAncTree :=
  (.leaf 0 2 1 1)

private theorem treeR3_76_c1_ok :
    checkRungR3Tree76 12 29 3 6 1 2 treeR3_76_c1 = true := by
  decide +kernel

private def treeR3_76_c2 : RungNoAncTree :=
  (.splitJ 4 (.splitB 35 (.leaf 0 2 1 1) (.leaf 2 2 1 35)) (.splitB 38 (.splitB 34 (.splitJ 5 (.leaf 2 2 1 19) (.leaf 2 2 1 38)) (.leaf 2 2 1 56)) (.leaf 2 2 1 80)))

private theorem treeR3_76_c2_ok :
    checkRungR3Tree76 30 46 3 6 1 2 treeR3_76_c2 = true := by
  decide +kernel

private def treeR3_76_n3 : RungNoAncTree :=
  .splitB 29 treeR3_76_c1 treeR3_76_c2

private theorem treeR3_76_n3_ok :
    checkRungR3Tree76 12 46 3 6 1 3 treeR3_76_n3 = true := by
  unfold checkRungR3Tree76 treeR3_76_n3; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 46 (580 - 7 * 3) = 46 by rfl,
      show min 6 ((580 - max 12 1) / 7) = 6 by rfl, show min 3 (6 / 3) = 2 by rfl,
      show max 12 (max 1 ((3 - 2 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_c1_ok, treeR3_76_c2_ok]; rfl

private def treeR3_76_c4 : RungNoAncTree :=
  (.splitB 23 (.leaf 0 2 1 1) (.splitJ 7 (.splitB 26 (.leaf 0 2 1 1) (.leaf 2 2 1 36)) (.leaf 2 2 1 39)))

private theorem treeR3_76_c4_ok :
    checkRungR3Tree76 12 29 7 8 1 3 treeR3_76_c4 = true := by
  decide +kernel

private def treeR3_76_c5 : RungNoAncTree :=
  (.splitB 20 (.splitB 16 (.splitJ 9 (.leaf 0 2 1 1) (.leaf 2 2 1 34)) (.splitJ 9 (.leaf 2 2 1 27) (.leaf 2 2 1 53))) (.leaf 2 2 1 46))

private theorem treeR3_76_c5_ok :
    checkRungR3Tree76 12 29 9 10 1 3 treeR3_76_c5 = true := by
  decide +kernel

private def treeR3_76_n6 : RungNoAncTree :=
  .splitJ 8 treeR3_76_c4 treeR3_76_c5

private theorem treeR3_76_n6_ok :
    checkRungR3Tree76 12 29 7 10 1 3 treeR3_76_n6 = true := by
  unfold checkRungR3Tree76 treeR3_76_n6; dsimp only
  rw [show max 7 (3 * 1) = 7 by rfl, show min 29 (580 - 7 * 7) = 29 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((7 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_c4_ok, treeR3_76_c5_ok]; rfl

private def treeR3_76_c7 : RungNoAncTree :=
  (.leaf 2 2 1 55)

private theorem treeR3_76_c7_ok :
    checkRungR3Tree76 30 46 7 10 1 3 treeR3_76_c7 = true := by
  decide +kernel

private def treeR3_76_n8 : RungNoAncTree :=
  .splitB 29 treeR3_76_n6 treeR3_76_c7

private theorem treeR3_76_n8_ok :
    checkRungR3Tree76 12 46 7 10 1 3 treeR3_76_n8 = true := by
  unfold checkRungR3Tree76 treeR3_76_n8; dsimp only
  rw [show max 7 (3 * 1) = 7 by rfl, show min 46 (580 - 7 * 7) = 46 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((7 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n6_ok, treeR3_76_c7_ok]; rfl

private def treeR3_76_n9 : RungNoAncTree :=
  .splitJ 6 treeR3_76_n3 treeR3_76_n8

private theorem treeR3_76_n9_ok :
    checkRungR3Tree76 12 46 3 10 1 3 treeR3_76_n9 = true := by
  unfold checkRungR3Tree76 treeR3_76_n9; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 46 (580 - 7 * 3) = 46 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n3_ok, treeR3_76_n8_ok]; rfl

private def treeR3_76_c10 : RungNoAncTree :=
  (.splitJ 6 (.leaf 2 2 1 103) (.leaf 2 2 1 135))

private theorem treeR3_76_c10_ok :
    checkRungR3Tree76 47 80 3 10 1 3 treeR3_76_c10 = true := by
  decide +kernel

private def treeR3_76_n11 : RungNoAncTree :=
  .splitB 46 treeR3_76_n9 treeR3_76_c10

private theorem treeR3_76_n11_ok :
    checkRungR3Tree76 12 80 3 10 1 3 treeR3_76_n11 = true := by
  unfold checkRungR3Tree76 treeR3_76_n11; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 80 (580 - 7 * 3) = 80 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n9_ok, treeR3_76_c10_ok]; rfl

private def treeR3_76_c12 : RungNoAncTree :=
  (.leaf 2 2 1 204)

private theorem treeR3_76_c12_ok :
    checkRungR3Tree76 81 148 3 10 1 3 treeR3_76_c12 = true := by
  decide +kernel

private def treeR3_76_n13 : RungNoAncTree :=
  .splitB 80 treeR3_76_n11 treeR3_76_c12

private theorem treeR3_76_n13_ok :
    checkRungR3Tree76 12 148 3 10 1 3 treeR3_76_n13 = true := by
  unfold checkRungR3Tree76 treeR3_76_n13; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 148 (580 - 7 * 3) = 148 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n11_ok, treeR3_76_c12_ok]; rfl

private def treeR3_76_c14 : RungNoAncTree :=
  (.leaf 2 2 3 212)

private theorem treeR3_76_c14_ok :
    checkRungR3Tree76 149 285 3 10 1 3 treeR3_76_c14 = true := by
  decide +kernel

private def treeR3_76_n15 : RungNoAncTree :=
  .splitB 148 treeR3_76_n13 treeR3_76_c14

private theorem treeR3_76_n15_ok :
    checkRungR3Tree76 12 285 3 10 1 3 treeR3_76_n15 = true := by
  unfold checkRungR3Tree76 treeR3_76_n15; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 285 (580 - 7 * 3) = 285 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n13_ok, treeR3_76_c14_ok]; rfl

private def treeR3_76_c16 : RungNoAncTree :=
  (.leaf 2 2 4 309)

private theorem treeR3_76_c16_ok :
    checkRungR3Tree76 286 559 3 10 1 3 treeR3_76_c16 = true := by
  decide +kernel

private def treeR3_76_n17 : RungNoAncTree :=
  .splitB 285 treeR3_76_n15 treeR3_76_c16

private theorem treeR3_76_n17_ok :
    checkRungR3Tree76 12 559 3 10 1 3 treeR3_76_n17 = true := by
  unfold checkRungR3Tree76 treeR3_76_n17; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 559 (580 - 7 * 3) = 559 by rfl,
      show min 10 ((580 - max 12 1) / 7) = 10 by rfl, show min 3 (10 / 3) = 3 by rfl,
      show max 12 (max 1 ((3 - 3 + 1) / 2)) = 12 by rfl]
  rw [treeR3_76_n15_ok, treeR3_76_c16_ok]; rfl

private def treeR3_76_n18 : RungNoAncTree :=
  .splitB 11 treeR3_76_c0 treeR3_76_n17

private theorem treeR3_76_n18_ok :
    checkRungR3Tree76 1 559 3 10 1 27 treeR3_76_n18 = true := by
  unfold checkRungR3Tree76 treeR3_76_n18; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 559 (580 - 7 * 3) = 559 by rfl,
      show min 10 ((580 - max 1 1) / 7) = 10 by rfl, show min 27 (10 / 3) = 3 by rfl,
      show max 1 (max 1 ((3 - 3 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_c0_ok, treeR3_76_n17_ok]; rfl

private def treeR3_76_c19 : RungNoAncTree :=
  (.splitJ 15 (.splitB 18 (.splitJ 13 (.splitJ 12 (.splitB 11 (.leaf 2 2 1 35) (.leaf 2 2 1 60)) (.leaf 2 2 1 85)) (.leaf 2 2 1 104)) (.leaf 2 2 1 82)) (.leaf 2 2 1 135))

private theorem treeR3_76_c19_ok :
    checkRungR3Tree76 3 33 11 19 1 6 treeR3_76_c19 = true := by
  decide +kernel

private def treeR3_76_c20 : RungNoAncTree :=
  (.splitJ 15 (.leaf 2 2 1 129) (.leaf 2 2 1 178))

private theorem treeR3_76_c20_ok :
    checkRungR3Tree76 34 63 11 19 1 6 treeR3_76_c20 = true := by
  decide +kernel

private def treeR3_76_n21 : RungNoAncTree :=
  .splitB 33 treeR3_76_c19 treeR3_76_c20

private theorem treeR3_76_n21_ok :
    checkRungR3Tree76 1 63 11 19 1 9 treeR3_76_n21 = true := by
  unfold checkRungR3Tree76 treeR3_76_n21; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 63 (580 - 7 * 11) = 63 by rfl,
      show min 19 ((580 - max 1 1) / 7) = 19 by rfl, show min 9 (19 / 3) = 6 by rfl,
      show max 1 (max 1 ((11 - 6 + 1) / 2)) = 3 by rfl]
  rw [treeR3_76_c19_ok, treeR3_76_c20_ok]; rfl

private def treeR3_76_c22 : RungNoAncTree :=
  (.splitB 34 (.leaf 2 2 1 179) (.leaf 2 2 1 207))

private theorem treeR3_76_c22_ok :
    checkRungR3Tree76 1 63 20 28 1 9 treeR3_76_c22 = true := by
  decide +kernel

private def treeR3_76_n23 : RungNoAncTree :=
  .splitJ 19 treeR3_76_n21 treeR3_76_c22

private theorem treeR3_76_n23_ok :
    checkRungR3Tree76 1 63 11 28 1 9 treeR3_76_n23 = true := by
  unfold checkRungR3Tree76 treeR3_76_n23; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 63 (580 - 7 * 11) = 63 by rfl,
      show min 28 ((580 - max 1 1) / 7) = 28 by rfl, show min 9 (28 / 3) = 9 by rfl,
      show max 1 (max 1 ((11 - 9 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n21_ok, treeR3_76_c22_ok]; rfl

private def treeR3_76_c24 : RungNoAncTree :=
  (.splitJ 19 (.splitB 95 (.leaf 2 2 1 201) (.leaf 2 2 2 203)) (.splitB 95 (.leaf 2 2 2 178) (.leaf 2 2 2 236)))

private theorem treeR3_76_c24_ok :
    checkRungR3Tree76 64 126 11 28 1 9 treeR3_76_c24 = true := by
  decide +kernel

private def treeR3_76_n25 : RungNoAncTree :=
  .splitB 63 treeR3_76_n23 treeR3_76_c24

private theorem treeR3_76_n25_ok :
    checkRungR3Tree76 1 126 11 28 1 15 treeR3_76_n25 = true := by
  unfold checkRungR3Tree76 treeR3_76_n25; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 126 (580 - 7 * 11) = 126 by rfl,
      show min 28 ((580 - max 1 1) / 7) = 28 by rfl, show min 15 (28 / 3) = 9 by rfl,
      show max 1 (max 1 ((11 - 9 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n23_ok, treeR3_76_c24_ok]; rfl

private def treeR3_76_c26 : RungNoAncTree :=
  (.splitB 67 (.splitB 38 (.leaf 2 2 2 181) (.leaf 2 2 2 212)) (.splitB 97 (.leaf 2 2 2 239) (.leaf 2 2 3 210)))

private theorem treeR3_76_c26_ok :
    checkRungR3Tree76 7 126 29 37 1 15 treeR3_76_c26 = true := by
  decide +kernel

private def treeR3_76_c27 : RungNoAncTree :=
  (.splitB 69 (.leaf 2 2 2 246) (.splitJ 42 (.leaf 2 2 3 226) (.leaf 2 2 3 250)))

private theorem treeR3_76_c27_ok :
    checkRungR3Tree76 7 126 38 46 1 15 treeR3_76_c27 = true := by
  decide +kernel

private def treeR3_76_n28 : RungNoAncTree :=
  .splitJ 37 treeR3_76_c26 treeR3_76_c27

private theorem treeR3_76_n28_ok :
    checkRungR3Tree76 1 126 29 46 1 15 treeR3_76_n28 = true := by
  unfold checkRungR3Tree76 treeR3_76_n28; dsimp only
  rw [show max 29 (3 * 1) = 29 by rfl, show min 126 (580 - 7 * 29) = 126 by rfl,
      show min 46 ((580 - max 1 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 1 (max 1 ((29 - 15 + 1) / 2)) = 7 by rfl]
  rw [treeR3_76_c26_ok, treeR3_76_c27_ok]; rfl

private def treeR3_76_n29 : RungNoAncTree :=
  .splitJ 28 treeR3_76_n25 treeR3_76_n28

private theorem treeR3_76_n29_ok :
    checkRungR3Tree76 1 126 11 46 1 15 treeR3_76_n29 = true := by
  unfold checkRungR3Tree76 treeR3_76_n29; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 126 (580 - 7 * 11) = 126 by rfl,
      show min 46 ((580 - max 1 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 1 (max 1 ((11 - 15 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n25_ok, treeR3_76_n28_ok]; rfl

private def treeR3_76_c30 : RungNoAncTree :=
  (.splitB 189 (.splitJ 19 (.leaf 2 2 3 184) (.leaf 2 2 3 222)) (.splitJ 19 (.leaf 2 2 4 236) (.leaf 2 2 4 255)))

private theorem treeR3_76_c30_ok :
    checkRungR3Tree76 127 252 11 28 1 15 treeR3_76_c30 = true := by
  decide +kernel

private def treeR3_76_c31 : RungNoAncTree :=
  (.splitJ 37 (.splitB 158 (.leaf 2 2 3 250) (.leaf 2 2 4 235)) (.splitB 158 (.splitJ 42 (.leaf 2 2 4 223) (.leaf 2 2 4 242)) (.splitJ 42 (.leaf 2 2 4 258) (.leaf 2 2 4 269))))

private theorem treeR3_76_c31_ok :
    checkRungR3Tree76 127 189 29 46 1 15 treeR3_76_c31 = true := by
  decide +kernel

private def treeR3_76_c32 : RungNoAncTree :=
  (.splitJ 37 (.splitB 221 (.leaf 2 2 4 270) (.leaf 2 2 4 292)) (.splitB 221 (.splitJ 42 (.leaf 2 2 4 282) (.leaf 2 2 4 288)) (.splitJ 42 (.leaf 2 2 4 299) (.leaf 2 2 4 303))))

private theorem treeR3_76_c32_ok :
    checkRungR3Tree76 190 252 29 46 1 15 treeR3_76_c32 = true := by
  decide +kernel

private def treeR3_76_n33 : RungNoAncTree :=
  .splitB 189 treeR3_76_c31 treeR3_76_c32

private theorem treeR3_76_n33_ok :
    checkRungR3Tree76 127 252 29 46 1 15 treeR3_76_n33 = true := by
  unfold checkRungR3Tree76 treeR3_76_n33; dsimp only
  rw [show max 29 (3 * 1) = 29 by rfl, show min 252 (580 - 7 * 29) = 252 by rfl,
      show min 46 ((580 - max 127 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 127 (max 1 ((29 - 15 + 1) / 2)) = 127 by rfl]
  rw [treeR3_76_c31_ok, treeR3_76_c32_ok]; rfl

private def treeR3_76_n34 : RungNoAncTree :=
  .splitJ 28 treeR3_76_c30 treeR3_76_n33

private theorem treeR3_76_n34_ok :
    checkRungR3Tree76 127 252 11 46 1 15 treeR3_76_n34 = true := by
  unfold checkRungR3Tree76 treeR3_76_n34; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 252 (580 - 7 * 11) = 252 by rfl,
      show min 46 ((580 - max 127 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 127 (max 1 ((11 - 15 + 1) / 2)) = 127 by rfl]
  rw [treeR3_76_c30_ok, treeR3_76_n33_ok]; rfl

private def treeR3_76_n35 : RungNoAncTree :=
  .splitB 126 treeR3_76_n29 treeR3_76_n34

private theorem treeR3_76_n35_ok :
    checkRungR3Tree76 1 252 11 46 1 27 treeR3_76_n35 = true := by
  unfold checkRungR3Tree76 treeR3_76_n35; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 252 (580 - 7 * 11) = 252 by rfl,
      show min 46 ((580 - max 1 1) / 7) = 46 by rfl, show min 27 (46 / 3) = 15 by rfl,
      show max 1 (max 1 ((11 - 15 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n29_ok, treeR3_76_n34_ok]; rfl

private def treeR3_76_c36 : RungNoAncTree :=
  (.splitB 73 (.leaf 2 2 3 238) (.splitB 103 (.leaf 2 2 3 266) (.splitJ 51 (.leaf 2 2 4 238) (.leaf 2 2 4 256))))

private theorem treeR3_76_c36_ok :
    checkRungR3Tree76 13 132 47 55 1 21 treeR3_76_c36 = true := by
  decide +kernel

private def treeR3_76_c37 : RungNoAncTree :=
  (.leaf 2 2 3 274)

private theorem treeR3_76_c37_ok :
    checkRungR3Tree76 18 75 56 64 1 21 treeR3_76_c37 = true := by
  decide +kernel

private def treeR3_76_c38 : RungNoAncTree :=
  (.splitB 104 (.leaf 2 2 4 256) (.splitJ 58 (.leaf 2 2 4 269) (.leaf 2 2 4 276)))

private theorem treeR3_76_c38_ok :
    checkRungR3Tree76 76 132 56 60 1 21 treeR3_76_c38 = true := by
  decide +kernel

private def treeR3_76_c39 : RungNoAncTree :=
  (.splitB 104 (.leaf 2 2 4 272) (.splitB 118 (.leaf 2 2 4 281) (.splitJ 62 (.leaf 2 2 4 285) (.splitT 11 (.leaf 2 2 4 289) (.splitB 125 (.leaf 2 2 4 289) (.leaf 2 2 4 291))))))

private theorem treeR3_76_c39_ok :
    checkRungR3Tree76 76 132 61 64 1 21 treeR3_76_c39 = true := by
  decide +kernel

private def treeR3_76_n40 : RungNoAncTree :=
  .splitJ 60 treeR3_76_c38 treeR3_76_c39

private theorem treeR3_76_n40_ok :
    checkRungR3Tree76 76 132 56 64 1 21 treeR3_76_n40 = true := by
  unfold checkRungR3Tree76 treeR3_76_n40; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 132 (580 - 7 * 56) = 132 by rfl,
      show min 64 ((580 - max 76 1) / 7) = 64 by rfl, show min 21 (64 / 3) = 21 by rfl,
      show max 76 (max 1 ((56 - 21 + 1) / 2)) = 76 by rfl]
  rw [treeR3_76_c38_ok, treeR3_76_c39_ok]; rfl

private def treeR3_76_n41 : RungNoAncTree :=
  .splitB 75 treeR3_76_c37 treeR3_76_n40

private theorem treeR3_76_n41_ok :
    checkRungR3Tree76 13 132 56 64 1 21 treeR3_76_n41 = true := by
  unfold checkRungR3Tree76 treeR3_76_n41; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 132 (580 - 7 * 56) = 132 by rfl,
      show min 64 ((580 - max 13 1) / 7) = 64 by rfl, show min 21 (64 / 3) = 21 by rfl,
      show max 13 (max 1 ((56 - 21 + 1) / 2)) = 18 by rfl]
  rw [treeR3_76_c37_ok, treeR3_76_n40_ok]; rfl

private def treeR3_76_n42 : RungNoAncTree :=
  .splitJ 55 treeR3_76_c36 treeR3_76_n41

private theorem treeR3_76_n42_ok :
    checkRungR3Tree76 13 132 47 64 1 21 treeR3_76_n42 = true := by
  unfold checkRungR3Tree76 treeR3_76_n42; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 132 (580 - 7 * 47) = 132 by rfl,
      show min 64 ((580 - max 13 1) / 7) = 64 by rfl, show min 21 (64 / 3) = 21 by rfl,
      show max 13 (max 1 ((47 - 21 + 1) / 2)) = 13 by rfl]
  rw [treeR3_76_c36_ok, treeR3_76_n41_ok]; rfl

private def treeR3_76_c43 : RungNoAncTree :=
  (.splitJ 51 (.leaf 2 2 3 290) (.splitB 147 (.leaf 2 2 4 272) (.leaf 2 2 3 301)))

private theorem treeR3_76_c43_ok :
    checkRungR3Tree76 133 162 47 55 1 18 treeR3_76_c43 = true := by
  decide +kernel

private def treeR3_76_c44 : RungNoAncTree :=
  (.splitB 177 (.leaf 2 2 4 279) (.splitJ 49 (.leaf 2 2 4 287) (.leaf 2 2 4 291)))

private theorem treeR3_76_c44_ok :
    checkRungR3Tree76 163 192 47 51 1 18 treeR3_76_c44 = true := by
  decide +kernel

private def treeR3_76_c45 : RungNoAncTree :=
  (.splitJ 53 (.leaf 2 2 4 287) (.leaf 2 2 4 290))

private theorem treeR3_76_c45_ok :
    checkRungR3Tree76 163 177 52 55 1 18 treeR3_76_c45 = true := by
  decide +kernel

private def treeR3_76_c46 : RungNoAncTree :=
  (.splitJ 53 (.leaf 2 2 4 293) (.splitT 9 (.leaf 2 2 4 296) (.splitB 185 (.leaf 2 2 4 296) (.splitT 14 (.leaf 2 2 4 298) (.splitJ 54 (.leaf 2 2 4 298) (.leaf 2 2 4 299))))))

private theorem treeR3_76_c46_ok :
    checkRungR3Tree76 178 192 52 55 1 18 treeR3_76_c46 = true := by
  decide +kernel

private def treeR3_76_n47 : RungNoAncTree :=
  .splitB 177 treeR3_76_c45 treeR3_76_c46

private theorem treeR3_76_n47_ok :
    checkRungR3Tree76 163 192 52 55 1 18 treeR3_76_n47 = true := by
  unfold checkRungR3Tree76 treeR3_76_n47; dsimp only
  rw [show max 52 (3 * 1) = 52 by rfl, show min 192 (580 - 7 * 52) = 192 by rfl,
      show min 55 ((580 - max 163 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 163 (max 1 ((52 - 18 + 1) / 2)) = 163 by rfl]
  rw [treeR3_76_c45_ok, treeR3_76_c46_ok]; rfl

private def treeR3_76_n48 : RungNoAncTree :=
  .splitJ 51 treeR3_76_c44 treeR3_76_n47

private theorem treeR3_76_n48_ok :
    checkRungR3Tree76 163 192 47 55 1 18 treeR3_76_n48 = true := by
  unfold checkRungR3Tree76 treeR3_76_n48; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 192 (580 - 7 * 47) = 192 by rfl,
      show min 55 ((580 - max 163 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 163 (max 1 ((47 - 18 + 1) / 2)) = 163 by rfl]
  rw [treeR3_76_c44_ok, treeR3_76_n47_ok]; rfl

private def treeR3_76_n49 : RungNoAncTree :=
  .splitB 162 treeR3_76_c43 treeR3_76_n48

private theorem treeR3_76_n49_ok :
    checkRungR3Tree76 133 192 47 55 1 21 treeR3_76_n49 = true := by
  unfold checkRungR3Tree76 treeR3_76_n49; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 192 (580 - 7 * 47) = 192 by rfl,
      show min 55 ((580 - max 133 1) / 7) = 55 by rfl, show min 21 (55 / 3) = 18 by rfl,
      show max 133 (max 1 ((47 - 18 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_c43_ok, treeR3_76_n48_ok]; rfl

private def treeR3_76_c50 : RungNoAncTree :=
  (.splitJ 57 (.leaf 2 2 4 281) (.leaf 2 2 4 284))

private theorem treeR3_76_c50_ok :
    checkRungR3Tree76 133 146 56 59 1 19 treeR3_76_c50 = true := by
  decide +kernel

private def treeR3_76_c51 : RungNoAncTree :=
  (.splitJ 57 (.leaf 2 2 4 286) (.splitT 10 (.leaf 2 2 4 289) (.splitB 153 (.leaf 2 2 4 289) (.splitT 15 (.leaf 2 2 4 292) (.splitJ 58 (.leaf 2 2 4 292) (.leaf 2 2 4 293))))))

private theorem treeR3_76_c51_ok :
    checkRungR3Tree76 147 160 56 59 1 19 treeR3_76_c51 = true := by
  decide +kernel

private def treeR3_76_n52 : RungNoAncTree :=
  .splitB 146 treeR3_76_c50 treeR3_76_c51

private theorem treeR3_76_n52_ok :
    checkRungR3Tree76 133 160 56 59 1 21 treeR3_76_n52 = true := by
  unfold checkRungR3Tree76 treeR3_76_n52; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 160 (580 - 7 * 56) = 160 by rfl,
      show min 59 ((580 - max 133 1) / 7) = 59 by rfl, show min 21 (59 / 3) = 19 by rfl,
      show max 133 (max 1 ((56 - 19 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_c50_ok, treeR3_76_c51_ok]; rfl

private def treeR3_76_c53 : RungNoAncTree :=
  (.splitT 10 (.leaf 2 2 4 288) (.splitB 139 (.leaf 2 2 4 288) (.leaf 2 2 4 290)))

private theorem treeR3_76_c53_ok :
    checkRungR3Tree76 133 146 60 61 1 21 treeR3_76_c53 = true := by
  decide +kernel

private def treeR3_76_c54 : RungNoAncTree :=
  (.splitT 11 (.splitB 139 (.leaf 2 2 4 292) (.leaf 2 2 4 293)) (.splitB 139 (.splitT 16 (.leaf 2 2 4 292) (.splitJ 62 (.leaf 2 2 4 292) (.leaf 2 2 4 293))) (.leaf 2 2 4 293)))

private theorem treeR3_76_c54_ok :
    checkRungR3Tree76 133 146 62 63 1 21 treeR3_76_c54 = true := by
  decide +kernel

private def treeR3_76_n55 : RungNoAncTree :=
  .splitJ 61 treeR3_76_c53 treeR3_76_c54

private theorem treeR3_76_n55_ok :
    checkRungR3Tree76 133 146 60 63 1 21 treeR3_76_n55 = true := by
  unfold checkRungR3Tree76 treeR3_76_n55; dsimp only
  rw [show max 60 (3 * 1) = 60 by rfl, show min 146 (580 - 7 * 60) = 146 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((60 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_c53_ok, treeR3_76_c54_ok]; rfl

private def treeR3_76_c56 : RungNoAncTree :=
  (.splitB 153 (.leaf 2 2 4 292) (.leaf 2 2 4 295))

private theorem treeR3_76_c56_ok :
    checkRungR3Tree76 147 160 60 61 1 10 treeR3_76_c56 = true := by
  decide +kernel

private def treeR3_76_c57 : RungNoAncTree :=
  (.splitT 15 (.splitJ 60 (.leaf 2 2 4 292) (.leaf 2 2 4 294)) (.splitJ 60 (.leaf 2 2 4 292) (.leaf 2 2 4 294)))

private theorem treeR3_76_c57_ok :
    checkRungR3Tree76 147 153 60 61 11 20 treeR3_76_c57 = true := by
  decide +kernel

private def treeR3_76_c58 : RungNoAncTree :=
  (.splitT 15 (.leaf 2 2 4 295) (.splitB 157 (.leaf 2 2 4 295) (.leaf 2 2 4 296)))

private theorem treeR3_76_c58_ok :
    checkRungR3Tree76 154 160 60 61 11 20 treeR3_76_c58 = true := by
  decide +kernel

private def treeR3_76_n59 : RungNoAncTree :=
  .splitB 153 treeR3_76_c57 treeR3_76_c58

private theorem treeR3_76_n59_ok :
    checkRungR3Tree76 147 160 60 61 11 20 treeR3_76_n59 = true := by
  unfold checkRungR3Tree76 treeR3_76_n59; dsimp only
  rw [show max 60 (3 * 11) = 60 by rfl, show min 160 (580 - 7 * 60) = 160 by rfl,
      show min 61 ((580 - max 147 1) / 7) = 61 by rfl, show min 20 (61 / 3) = 20 by rfl,
      show max 147 (max 1 ((60 - 20 + 1) / 2)) = 147 by rfl]
  rw [treeR3_76_c57_ok, treeR3_76_c58_ok]; rfl

private def treeR3_76_n60 : RungNoAncTree :=
  .splitT 10 treeR3_76_c56 treeR3_76_n59

private theorem treeR3_76_n60_ok :
    checkRungR3Tree76 147 160 60 63 1 21 treeR3_76_n60 = true := by
  unfold checkRungR3Tree76 treeR3_76_n60; dsimp only
  rw [show max 60 (3 * 1) = 60 by rfl, show min 160 (580 - 7 * 60) = 160 by rfl,
      show min 63 ((580 - max 147 1) / 7) = 61 by rfl, show min 21 (61 / 3) = 20 by rfl,
      show max 147 (max 1 ((60 - 20 + 1) / 2)) = 147 by rfl]
  rw [treeR3_76_c56_ok, treeR3_76_n59_ok]; rfl

private def treeR3_76_n61 : RungNoAncTree :=
  .splitB 146 treeR3_76_n55 treeR3_76_n60

private theorem treeR3_76_n61_ok :
    checkRungR3Tree76 133 160 60 63 1 21 treeR3_76_n61 = true := by
  unfold checkRungR3Tree76 treeR3_76_n61; dsimp only
  rw [show max 60 (3 * 1) = 60 by rfl, show min 160 (580 - 7 * 60) = 160 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((60 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n55_ok, treeR3_76_n60_ok]; rfl

private def treeR3_76_n62 : RungNoAncTree :=
  .splitJ 59 treeR3_76_n52 treeR3_76_n61

private theorem treeR3_76_n62_ok :
    checkRungR3Tree76 133 160 56 63 1 21 treeR3_76_n62 = true := by
  unfold checkRungR3Tree76 treeR3_76_n62; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 160 (580 - 7 * 56) = 160 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((56 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n52_ok, treeR3_76_n61_ok]; rfl

private def treeR3_76_c63 : RungNoAncTree :=
  (.splitT 10 (.leaf 2 2 4 292) (.splitB 167 (.leaf 2 2 4 292) (.splitT 15 (.leaf 2 2 4 294) (.splitJ 56 (.leaf 2 2 4 294) (.leaf 2 2 4 296)))))

private theorem treeR3_76_c63_ok :
    checkRungR3Tree76 161 174 56 57 1 19 treeR3_76_c63 = true := by
  decide +kernel

private def treeR3_76_c64 : RungNoAncTree :=
  (.splitB 167 (.leaf 2 2 4 294) (.leaf 2 2 4 297))

private theorem treeR3_76_c64_ok :
    checkRungR3Tree76 161 174 58 59 1 10 treeR3_76_c64 = true := by
  decide +kernel

private def treeR3_76_c65 : RungNoAncTree :=
  (.splitT 15 (.splitJ 58 (.leaf 2 2 4 294) (.leaf 2 2 4 296)) (.splitJ 58 (.leaf 2 2 4 294) (.splitB 164 (.leaf 2 2 4 296) (.leaf 2 2 4 297))))

private theorem treeR3_76_c65_ok :
    checkRungR3Tree76 161 167 58 59 11 19 treeR3_76_c65 = true := by
  decide +kernel

private def treeR3_76_c66 : RungNoAncTree :=
  (.splitT 15 (.leaf 2 2 4 297) (.splitB 171 (.leaf 2 2 4 297) (.leaf 2 2 4 298)))

private theorem treeR3_76_c66_ok :
    checkRungR3Tree76 168 174 58 59 11 19 treeR3_76_c66 = true := by
  decide +kernel

private def treeR3_76_n67 : RungNoAncTree :=
  .splitB 167 treeR3_76_c65 treeR3_76_c66

private theorem treeR3_76_n67_ok :
    checkRungR3Tree76 161 174 58 59 11 19 treeR3_76_n67 = true := by
  unfold checkRungR3Tree76 treeR3_76_n67; dsimp only
  rw [show max 58 (3 * 11) = 58 by rfl, show min 174 (580 - 7 * 58) = 174 by rfl,
      show min 59 ((580 - max 161 1) / 7) = 59 by rfl, show min 19 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((58 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_c65_ok, treeR3_76_c66_ok]; rfl

private def treeR3_76_n68 : RungNoAncTree :=
  .splitT 10 treeR3_76_c64 treeR3_76_n67

private theorem treeR3_76_n68_ok :
    checkRungR3Tree76 161 174 58 59 1 19 treeR3_76_n68 = true := by
  unfold checkRungR3Tree76 treeR3_76_n68; dsimp only
  rw [show max 58 (3 * 1) = 58 by rfl, show min 174 (580 - 7 * 58) = 174 by rfl,
      show min 59 ((580 - max 161 1) / 7) = 59 by rfl, show min 19 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((58 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_c64_ok, treeR3_76_n67_ok]; rfl

private def treeR3_76_n69 : RungNoAncTree :=
  .splitJ 57 treeR3_76_c63 treeR3_76_n68

private theorem treeR3_76_n69_ok :
    checkRungR3Tree76 161 174 56 59 1 19 treeR3_76_n69 = true := by
  unfold checkRungR3Tree76 treeR3_76_n69; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 174 (580 - 7 * 56) = 174 by rfl,
      show min 59 ((580 - max 161 1) / 7) = 59 by rfl, show min 19 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((56 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_c63_ok, treeR3_76_n68_ok]; rfl

private def treeR3_76_c70 : RungNoAncTree :=
  (.splitB 181 (.leaf 2 2 4 297) (.leaf 2 2 4 299))

private theorem treeR3_76_c70_ok :
    checkRungR3Tree76 175 188 56 57 1 10 treeR3_76_c70 = true := by
  decide +kernel

private def treeR3_76_c71 : RungNoAncTree :=
  (.splitB 181 (.splitT 15 (.splitJ 56 (.leaf 2 2 4 297) (.leaf 2 2 4 298)) (.splitJ 56 (.leaf 2 2 4 297) (.splitB 178 (.leaf 2 2 4 298) (.leaf 2 2 4 299)))) (.leaf 2 2 4 299))

private theorem treeR3_76_c71_ok :
    checkRungR3Tree76 175 188 56 57 11 19 treeR3_76_c71 = true := by
  decide +kernel

private def treeR3_76_n72 : RungNoAncTree :=
  .splitT 10 treeR3_76_c70 treeR3_76_c71

private theorem treeR3_76_n72_ok :
    checkRungR3Tree76 175 188 56 59 1 19 treeR3_76_n72 = true := by
  unfold checkRungR3Tree76 treeR3_76_n72; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 188 (580 - 7 * 56) = 188 by rfl,
      show min 59 ((580 - max 175 1) / 7) = 57 by rfl, show min 19 (57 / 3) = 19 by rfl,
      show max 175 (max 1 ((56 - 19 + 1) / 2)) = 175 by rfl]
  rw [treeR3_76_c70_ok, treeR3_76_c71_ok]; rfl

private def treeR3_76_n73 : RungNoAncTree :=
  .splitB 174 treeR3_76_n69 treeR3_76_n72

private theorem treeR3_76_n73_ok :
    checkRungR3Tree76 161 188 56 63 1 21 treeR3_76_n73 = true := by
  unfold checkRungR3Tree76 treeR3_76_n73; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 188 (580 - 7 * 56) = 188 by rfl,
      show min 63 ((580 - max 161 1) / 7) = 59 by rfl, show min 21 (59 / 3) = 19 by rfl,
      show max 161 (max 1 ((56 - 19 + 1) / 2)) = 161 by rfl]
  rw [treeR3_76_n69_ok, treeR3_76_n72_ok]; rfl

private def treeR3_76_n74 : RungNoAncTree :=
  .splitB 160 treeR3_76_n62 treeR3_76_n73

private theorem treeR3_76_n74_ok :
    checkRungR3Tree76 133 192 56 63 1 21 treeR3_76_n74 = true := by
  unfold checkRungR3Tree76 treeR3_76_n74; dsimp only
  rw [show max 56 (3 * 1) = 56 by rfl, show min 192 (580 - 7 * 56) = 188 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((56 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n62_ok, treeR3_76_n73_ok]; rfl

private def treeR3_76_n75 : RungNoAncTree :=
  .splitJ 55 treeR3_76_n49 treeR3_76_n74

private theorem treeR3_76_n75_ok :
    checkRungR3Tree76 133 192 47 63 1 21 treeR3_76_n75 = true := by
  unfold checkRungR3Tree76 treeR3_76_n75; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 192 (580 - 7 * 47) = 192 by rfl,
      show min 63 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((47 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n49_ok, treeR3_76_n74_ok]; rfl

private def treeR3_76_c76 : RungNoAncTree :=
  (.splitB 207 (.splitJ 49 (.leaf 2 2 4 294) (.leaf 2 2 4 297)) (.splitJ 49 (.leaf 2 2 4 300) (.leaf 2 2 4 303)))

private theorem treeR3_76_c76_ok :
    checkRungR3Tree76 193 222 47 51 1 18 treeR3_76_c76 = true := by
  decide +kernel

private def treeR3_76_c77 : RungNoAncTree :=
  (.splitJ 53 (.leaf 2 2 4 299) (.splitT 9 (.leaf 2 2 4 301) (.splitB 197 (.splitT 14 (.leaf 2 2 4 301) (.splitJ 54 (.leaf 2 2 4 301) (.leaf 2 2 4 302))) (.leaf 2 2 4 302))))

private theorem treeR3_76_c77_ok :
    checkRungR3Tree76 193 204 52 55 1 18 treeR3_76_c77 = true := by
  decide +kernel

private def treeR3_76_c78 : RungNoAncTree :=
  (.splitT 9 (.leaf 2 2 4 303) (.splitB 210 (.leaf 2 2 4 303) (.leaf 2 2 4 305)))

private theorem treeR3_76_c78_ok :
    checkRungR3Tree76 205 216 52 55 1 18 treeR3_76_c78 = true := by
  decide +kernel

private def treeR3_76_n79 : RungNoAncTree :=
  .splitB 204 treeR3_76_c77 treeR3_76_c78

private theorem treeR3_76_n79_ok :
    checkRungR3Tree76 193 222 52 55 1 18 treeR3_76_n79 = true := by
  unfold checkRungR3Tree76 treeR3_76_n79; dsimp only
  rw [show max 52 (3 * 1) = 52 by rfl, show min 222 (580 - 7 * 52) = 216 by rfl,
      show min 55 ((580 - max 193 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 193 (max 1 ((52 - 18 + 1) / 2)) = 193 by rfl]
  rw [treeR3_76_c77_ok, treeR3_76_c78_ok]; rfl

private def treeR3_76_n80 : RungNoAncTree :=
  .splitJ 51 treeR3_76_c76 treeR3_76_n79

private theorem treeR3_76_n80_ok :
    checkRungR3Tree76 193 222 47 55 1 18 treeR3_76_n80 = true := by
  unfold checkRungR3Tree76 treeR3_76_n80; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 222 (580 - 7 * 47) = 222 by rfl,
      show min 55 ((580 - max 193 1) / 7) = 55 by rfl, show min 18 (55 / 3) = 18 by rfl,
      show max 193 (max 1 ((47 - 18 + 1) / 2)) = 193 by rfl]
  rw [treeR3_76_c76_ok, treeR3_76_n79_ok]; rfl

private def treeR3_76_c81 : RungNoAncTree :=
  (.splitJ 49 (.splitB 237 (.leaf 2 2 4 306) (.leaf 2 2 4 310)) (.leaf 2 2 4 308))

private theorem treeR3_76_c81_ok :
    checkRungR3Tree76 223 251 47 55 1 18 treeR3_76_c81 = true := by
  decide +kernel

private def treeR3_76_n82 : RungNoAncTree :=
  .splitB 222 treeR3_76_n80 treeR3_76_c81

private theorem treeR3_76_n82_ok :
    checkRungR3Tree76 193 251 47 63 1 21 treeR3_76_n82 = true := by
  unfold checkRungR3Tree76 treeR3_76_n82; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 251 (580 - 7 * 47) = 251 by rfl,
      show min 63 ((580 - max 193 1) / 7) = 55 by rfl, show min 21 (55 / 3) = 18 by rfl,
      show max 193 (max 1 ((47 - 18 + 1) / 2)) = 193 by rfl]
  rw [treeR3_76_n80_ok, treeR3_76_c81_ok]; rfl

private def treeR3_76_n83 : RungNoAncTree :=
  .splitB 192 treeR3_76_n75 treeR3_76_n82

private theorem treeR3_76_n83_ok :
    checkRungR3Tree76 133 251 47 64 1 21 treeR3_76_n83 = true := by
  unfold checkRungR3Tree76 treeR3_76_n83; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 251 (580 - 7 * 47) = 251 by rfl,
      show min 64 ((580 - max 133 1) / 7) = 63 by rfl, show min 21 (63 / 3) = 21 by rfl,
      show max 133 (max 1 ((47 - 21 + 1) / 2)) = 133 by rfl]
  rw [treeR3_76_n75_ok, treeR3_76_n82_ok]; rfl

private def treeR3_76_n84 : RungNoAncTree :=
  .splitB 132 treeR3_76_n42 treeR3_76_n83

private theorem treeR3_76_n84_ok :
    checkRungR3Tree76 10 251 47 64 1 27 treeR3_76_n84 = true := by
  unfold checkRungR3Tree76 treeR3_76_n84; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 251 (580 - 7 * 47) = 251 by rfl,
      show min 64 ((580 - max 10 1) / 7) = 64 by rfl, show min 27 (64 / 3) = 21 by rfl,
      show max 10 (max 1 ((47 - 21 + 1) / 2)) = 13 by rfl]
  rw [treeR3_76_n42_ok, treeR3_76_n83_ok]; rfl

private def treeR3_76_c85 : RungNoAncTree :=
  (.splitJ 69 (.leaf 2 2 4 266) (.leaf 2 2 4 280))

private theorem treeR3_76_c85_ok :
    checkRungR3Tree76 21 73 65 73 1 24 treeR3_76_c85 = true := by
  decide +kernel

private def treeR3_76_c86 : RungNoAncTree :=
  (.splitJ 68 (.leaf 2 2 4 281) (.splitT 12 (.leaf 2 2 4 289) (.splitB 85 (.leaf 2 2 4 289) (.leaf 2 2 4 292))))

private theorem treeR3_76_c86_ok :
    checkRungR3Tree76 74 99 65 72 1 24 treeR3_76_c86 = true := by
  decide +kernel

private def treeR3_76_c87 : RungNoAncTree :=
  (.splitB 112 (.splitT 11 (.leaf 2 2 4 288) (.splitJ 66 (.leaf 2 2 4 288) (.leaf 2 2 4 291))) (.splitT 11 (.leaf 2 2 4 291) (.splitB 119 (.leaf 2 2 4 291) (.leaf 2 2 4 293))))

private theorem treeR3_76_c87_ok :
    checkRungR3Tree76 100 125 65 72 1 24 treeR3_76_c87 = true := by
  decide +kernel

private def treeR3_76_n88 : RungNoAncTree :=
  .splitB 99 treeR3_76_c86 treeR3_76_c87

private theorem treeR3_76_n88_ok :
    checkRungR3Tree76 74 125 65 73 1 24 treeR3_76_n88 = true := by
  unfold checkRungR3Tree76 treeR3_76_n88; dsimp only
  rw [show max 65 (3 * 1) = 65 by rfl, show min 125 (580 - 7 * 65) = 125 by rfl,
      show min 73 ((580 - max 74 1) / 7) = 72 by rfl, show min 24 (72 / 3) = 24 by rfl,
      show max 74 (max 1 ((65 - 24 + 1) / 2)) = 74 by rfl]
  rw [treeR3_76_c86_ok, treeR3_76_c87_ok]; rfl

private def treeR3_76_n89 : RungNoAncTree :=
  .splitB 73 treeR3_76_c85 treeR3_76_n88

private theorem treeR3_76_n89_ok :
    checkRungR3Tree76 19 125 65 73 1 27 treeR3_76_n89 = true := by
  unfold checkRungR3Tree76 treeR3_76_n89; dsimp only
  rw [show max 65 (3 * 1) = 65 by rfl, show min 125 (580 - 7 * 65) = 125 by rfl,
      show min 73 ((580 - max 19 1) / 7) = 73 by rfl, show min 27 (73 / 3) = 24 by rfl,
      show max 19 (max 1 ((65 - 24 + 1) / 2)) = 21 by rfl]
  rw [treeR3_76_c85_ok, treeR3_76_n88_ok]; rfl

private def treeR3_76_c90 : RungNoAncTree :=
  (.splitJ 77 (.leaf 2 2 4 289) (.leaf 2 2 4 296))

private theorem treeR3_76_c90_ok :
    checkRungR3Tree76 19 125 74 81 1 27 treeR3_76_c90 = true := by
  decide +kernel

private def treeR3_76_n91 : RungNoAncTree :=
  .splitJ 73 treeR3_76_n89 treeR3_76_c90

private theorem treeR3_76_n91_ok :
    checkRungR3Tree76 10 251 65 82 1 27 treeR3_76_n91 = true := by
  unfold checkRungR3Tree76 treeR3_76_n91; dsimp only
  rw [show max 65 (3 * 1) = 65 by rfl, show min 251 (580 - 7 * 65) = 125 by rfl,
      show min 82 ((580 - max 10 1) / 7) = 81 by rfl, show min 27 (81 / 3) = 27 by rfl,
      show max 10 (max 1 ((65 - 27 + 1) / 2)) = 19 by rfl]
  rw [treeR3_76_n89_ok, treeR3_76_c90_ok]; rfl

private def treeR3_76_n92 : RungNoAncTree :=
  .splitJ 64 treeR3_76_n84 treeR3_76_n91

private theorem treeR3_76_n92_ok :
    checkRungR3Tree76 1 252 47 82 1 27 treeR3_76_n92 = true := by
  unfold checkRungR3Tree76 treeR3_76_n92; dsimp only
  rw [show max 47 (3 * 1) = 47 by rfl, show min 252 (580 - 7 * 47) = 251 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((47 - 27 + 1) / 2)) = 10 by rfl]
  rw [treeR3_76_n84_ok, treeR3_76_n91_ok]; rfl

private def treeR3_76_n93 : RungNoAncTree :=
  .splitJ 46 treeR3_76_n35 treeR3_76_n92

private theorem treeR3_76_n93_ok :
    checkRungR3Tree76 1 252 11 82 1 27 treeR3_76_n93 = true := by
  unfold checkRungR3Tree76 treeR3_76_n93; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 252 (580 - 7 * 11) = 252 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((11 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n35_ok, treeR3_76_n92_ok]; rfl

private def treeR3_76_c94 : RungNoAncTree :=
  (.splitB 315 (.leaf 2 2 4 298) (.leaf 2 2 4 318))

private theorem treeR3_76_c94_ok :
    checkRungR3Tree76 253 378 11 28 1 15 treeR3_76_c94 = true := by
  decide +kernel

private def treeR3_76_c95 : RungNoAncTree :=
  (.splitJ 37 (.splitB 284 (.leaf 2 2 4 306) (.leaf 2 2 4 316)) (.splitB 283 (.splitJ 42 (.leaf 2 2 4 310) (.splitB 266 (.leaf 2 2 4 312) (.leaf 2 2 4 316))) (.leaf 2 2 4 318)))

private theorem treeR3_76_c95_ok :
    checkRungR3Tree76 253 315 29 46 1 15 treeR3_76_c95 = true := by
  decide +kernel

private def treeR3_76_c96 : RungNoAncTree :=
  (.splitB 346 (.leaf 2 2 4 321) (.leaf 2 2 4 325))

private theorem treeR3_76_c96_ok :
    checkRungR3Tree76 316 377 29 46 1 15 treeR3_76_c96 = true := by
  decide +kernel

private def treeR3_76_n97 : RungNoAncTree :=
  .splitB 315 treeR3_76_c95 treeR3_76_c96

private theorem treeR3_76_n97_ok :
    checkRungR3Tree76 253 378 29 46 1 15 treeR3_76_n97 = true := by
  unfold checkRungR3Tree76 treeR3_76_n97; dsimp only
  rw [show max 29 (3 * 1) = 29 by rfl, show min 378 (580 - 7 * 29) = 377 by rfl,
      show min 46 ((580 - max 253 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 253 (max 1 ((29 - 15 + 1) / 2)) = 253 by rfl]
  rw [treeR3_76_c95_ok, treeR3_76_c96_ok]; rfl

private def treeR3_76_n98 : RungNoAncTree :=
  .splitJ 28 treeR3_76_c94 treeR3_76_n97

private theorem treeR3_76_n98_ok :
    checkRungR3Tree76 253 378 11 46 1 15 treeR3_76_n98 = true := by
  unfold checkRungR3Tree76 treeR3_76_n98; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 378 (580 - 7 * 11) = 378 by rfl,
      show min 46 ((580 - max 253 1) / 7) = 46 by rfl, show min 15 (46 / 3) = 15 by rfl,
      show max 253 (max 1 ((11 - 15 + 1) / 2)) = 253 by rfl]
  rw [treeR3_76_c94_ok, treeR3_76_n97_ok]; rfl

private def treeR3_76_c99 : RungNoAncTree :=
  (.splitB 441 (.leaf 2 2 4 325) (.leaf 2 2 4 329))

private theorem treeR3_76_c99_ok :
    checkRungR3Tree76 379 503 11 46 1 15 treeR3_76_c99 = true := by
  decide +kernel

private def treeR3_76_n100 : RungNoAncTree :=
  .splitB 378 treeR3_76_n98 treeR3_76_c99

private theorem treeR3_76_n100_ok :
    checkRungR3Tree76 253 503 11 82 1 27 treeR3_76_n100 = true := by
  unfold checkRungR3Tree76 treeR3_76_n100; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 503 (580 - 7 * 11) = 503 by rfl,
      show min 82 ((580 - max 253 1) / 7) = 46 by rfl, show min 27 (46 / 3) = 15 by rfl,
      show max 253 (max 1 ((11 - 15 + 1) / 2)) = 253 by rfl]
  rw [treeR3_76_n98_ok, treeR3_76_c99_ok]; rfl

private def treeR3_76_n101 : RungNoAncTree :=
  .splitB 252 treeR3_76_n93 treeR3_76_n100

private theorem treeR3_76_n101_ok :
    checkRungR3Tree76 1 559 11 82 1 27 treeR3_76_n101 = true := by
  unfold checkRungR3Tree76 treeR3_76_n101; dsimp only
  rw [show max 11 (3 * 1) = 11 by rfl, show min 559 (580 - 7 * 11) = 503 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((11 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n93_ok, treeR3_76_n100_ok]; rfl

private def treeR3_76_n102 : RungNoAncTree :=
  .splitJ 10 treeR3_76_n18 treeR3_76_n101

private theorem treeR3_76_n102_ok :
    checkRungR3Tree76 1 580 3 82 1 27 treeR3_76_n102 = true := by
  unfold checkRungR3Tree76 treeR3_76_n102; dsimp only
  rw [show max 3 (3 * 1) = 3 by rfl, show min 580 (580 - 7 * 3) = 559 by rfl,
      show min 82 ((580 - max 1 1) / 7) = 82 by rfl, show min 27 (82 / 3) = 27 by rfl,
      show max 1 (max 1 ((3 - 27 + 1) / 2)) = 1 by rfl]
  rw [treeR3_76_n18_ok, treeR3_76_n101_ok]; rfl

def treeR3_zeroAnc_76 : RungNoAncTree := treeR3_76_n102

theorem treeR3_zeroAnc_76_ok :
    checkRungR3Tree76 1 580 3 82 1 27 treeR3_zeroAnc_76 = true :=
  treeR3_76_n102_ok

/-! ### `row3R3_tile_76` (`W ≤ 580`, `1,180 B/W17`) -/

private theorem r3_76_leaf_1 : row3R3Cost 71 12 ≤ 1180000000000 * 15 := by decide +kernel
private theorem r3_76_leaf_2 : row3R3Cost 71 22 ≤ 1180000000000 * 98 := by decide +kernel
private theorem r3_76_leaf_3 : row3R3Cost 142 22 ≤ 1180000000000 * 86 := by decide +kernel
private theorem r3_76_leaf_4 : row3R3Cost 142 32 ≤ 1180000000000 * 173 := by decide +kernel
private theorem r3_76_leaf_5 : row3R3Cost 142 42 ≤ 1180000000000 * 248 := by decide +kernel
private theorem r3_76_leaf_6 : row3R3Cost 283 22 ≤ 1180000000000 * 157 := by decide +kernel
private theorem r3_76_leaf_7 : row3R3Cost 213 32 ≤ 1180000000000 * 304 := by decide +kernel
private theorem r3_76_leaf_8 : row3R3Cost 213 42 ≤ 1180000000000 * 374 := by decide +kernel
private theorem r3_76_leaf_9 : row3R3Cost 283 32 ≤ 1180000000000 * 375 := by decide +kernel
private theorem r3_76_leaf_10 : row3R3Cost 248 42 ≤ 1180000000000 * 445 := by decide +kernel
private theorem r3_76_leaf_11 : row3R3Cost 283 42 ≤ 1180000000000 * 480 := by decide +kernel
private theorem r3_76_leaf_12 : row3R3Cost 86 61 ≤ 1180000000000 * 323 := by decide +kernel
private theorem r3_76_leaf_13 : row3R3Cost 118 52 ≤ 1180000000000 * 388 := by decide +kernel
private theorem r3_76_leaf_14 : row3R3Cost 150 52 ≤ 1180000000000 * 420 := by decide +kernel
private theorem r3_76_leaf_15 : row3R3Cost 118 61 ≤ 1180000000000 * 458 := by decide +kernel
private theorem r3_76_leaf_16 : row3R3Cost 150 57 ≤ 1180000000000 * 490 := by decide +kernel
private theorem r3_76_leaf_17 : row3R3Cost 134 61 ≤ 1180000000000 * 525 := by decide +kernel
private theorem r3_76_leaf_18 : row3R3Cost 150 61 ≤ 1180000000000 * 541 := by decide +kernel
private theorem r3_76_leaf_19 : row3R3Cost 88 70 ≤ 1180000000000 * 465 := by decide +kernel
private theorem r3_76_leaf_20 : row3R3Cost 83 77 ≤ 1180000000000 * 533 := by decide +kernel
private theorem r3_76_leaf_21 : row3R3Cost 117 66 ≤ 1180000000000 * 523 := by decide +kernel
private theorem r3_76_leaf_22 : row3R3Cost 111 70 ≤ 1180000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_23 : row3R3Cost 132 64 ≤ 1180000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_24 : row3R3Cost 125 66 ≤ 1180000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_25 : row3R3Cost 146 63 ≤ 1180000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_26 : row3R3Cost 183 47 ≤ 1180000000000 * 452 := by decide +kernel
private theorem r3_76_leaf_27 : row3R3Cost 183 52 ≤ 1180000000000 * 487 := by decide +kernel
private theorem r3_76_leaf_28 : row3R3Cost 215 47 ≤ 1180000000000 * 485 := by decide +kernel
private theorem r3_76_leaf_29 : row3R3Cost 199 52 ≤ 1180000000000 * 520 := by decide +kernel
private theorem r3_76_leaf_30 : row3R3Cost 215 50 ≤ 1180000000000 * 536 := by decide +kernel
private theorem r3_76_leaf_31 : row3R3Cost 215 52 ≤ 1180000000000 * 557 := by decide +kernel
private theorem r3_76_leaf_32 : row3R3Cost 165 57 ≤ 1180000000000 * 522 := by decide +kernel
private theorem r3_76_leaf_33 : row3R3Cost 180 55 ≤ 1180000000000 * 537 := by decide +kernel
private theorem r3_76_leaf_34 : row3R3Cost 173 57 ≤ 1180000000000 * 558 := by decide +kernel
private theorem r3_76_leaf_35 : row3R3Cost 180 57 ≤ 1180000000000 * 566 := by decide +kernel
private theorem r3_76_leaf_36 : row3R3Cost 162 59 ≤ 1180000000000 * 557 := by decide +kernel
private theorem r3_76_leaf_37 : row3R3Cost 155 61 ≤ 1180000000000 * 571 := by decide +kernel
private theorem r3_76_leaf_38 : row3R3Cost 160 60 ≤ 1180000000000 * 576 := by decide +kernel
private theorem r3_76_leaf_39 : row3R3Cost 168 59 ≤ 1180000000000 * 569 := by decide +kernel
private theorem r3_76_leaf_40 : row3R3Cost 174 58 ≤ 1180000000000 * 575 := by decide +kernel
private theorem r3_76_leaf_41 : row3R3Cost 188 55 ≤ 1180000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_42 : row3R3Cost 195 54 ≤ 1180000000000 * 560 := by decide +kernel
private theorem r3_76_leaf_43 : row3R3Cost 195 55 ≤ 1180000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_44 : row3R3Cost 184 57 ≤ 1180000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_45 : row3R3Cost 188 56 ≤ 1180000000000 * 577 := by decide +kernel
private theorem r3_76_leaf_46 : row3R3Cost 202 54 ≤ 1180000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_47 : row3R3Cost 209 53 ≤ 1180000000000 * 574 := by decide +kernel
private theorem r3_76_leaf_48 : row3R3Cost 247 47 ≤ 1180000000000 * 517 := by decide +kernel
private theorem r3_76_leaf_49 : row3R3Cost 230 50 ≤ 1180000000000 * 552 := by decide +kernel
private theorem r3_76_leaf_50 : row3R3Cost 223 52 ≤ 1180000000000 * 573 := by decide +kernel
private theorem r3_76_leaf_51 : row3R3Cost 244 49 ≤ 1180000000000 * 567 := by decide +kernel
private theorem r3_76_leaf_52 : row3R3Cost 263 47 ≤ 1180000000000 * 549 := by decide +kernel
private theorem r3_76_leaf_53 : row3R3Cost 279 45 ≤ 1180000000000 * 565 := by decide +kernel
private theorem r3_76_leaf_54 : row3R3Cost 425 22 ≤ 1180000000000 * 298 := by decide +kernel
private theorem r3_76_leaf_55 : row3R3Cost 351 32 ≤ 1180000000000 * 445 := by decide +kernel
private theorem r3_76_leaf_56 : row3R3Cost 316 37 ≤ 1180000000000 * 515 := by decide +kernel
private theorem r3_76_leaf_57 : row3R3Cost 314 42 ≤ 1180000000000 * 550 := by decide +kernel
private theorem r3_76_leaf_58 : row3R3Cost 349 37 ≤ 1180000000000 * 548 := by decide +kernel
private theorem r3_76_leaf_59 : row3R3Cost 419 32 ≤ 1180000000000 * 513 := by decide +kernel
private theorem r3_76_leaf_60 : row3R3Cost 566 22 ≤ 1180000000000 * 440 := by decide +kernel

theorem row3R3_tile_76 {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 580) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 580 ∧ j1 ≤ 82 ∧
      row3R3Cost b1 j1 ≤ 1180000000000 * (b + 7 * j) := by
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
            by_cases h_j12 : j ≤ 12
            ·
              exact ⟨71, 12, by omega, by omega, by omega, by omega, r3_76_leaf_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨71, 22, by omega, by omega, by omega, by omega, r3_76_leaf_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨142, 22, by omega, by omega, by omega, by omega, r3_76_leaf_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_j32 : j ≤ 32
          ·
            exact ⟨142, 32, by omega, by omega, by omega, by omega, r3_76_leaf_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            exact ⟨142, 42, by omega, by omega, by omega, by omega, r3_76_leaf_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_j22 : j ≤ 22
        ·
          exact ⟨283, 22, by omega, by omega, by omega, by omega, r3_76_leaf_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b213 : b ≤ 213
          ·
            by_cases h_j32 : j ≤ 32
            ·
              exact ⟨213, 32, by omega, by omega, by omega, by omega, r3_76_leaf_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨213, 42, by omega, by omega, by omega, by omega, r3_76_leaf_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j32 : j ≤ 32
            ·
              exact ⟨283, 32, by omega, by omega, by omega, by omega, r3_76_leaf_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b248 : b ≤ 248
              ·
                exact ⟨248, 42, by omega, by omega, by omega, by omega, r3_76_leaf_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨283, 42, by omega, by omega, by omega, by omega, r3_76_leaf_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      by_cases h_b150 : b ≤ 150
      ·
        by_cases h_j61 : j ≤ 61
        ·
          by_cases h_b86 : b ≤ 86
          ·
            exact ⟨86, 61, by omega, by omega, by omega, by omega, r3_76_leaf_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_j52 : j ≤ 52
            ·
              by_cases h_b118 : b ≤ 118
              ·
                exact ⟨118, 52, by omega, by omega, by omega, by omega, r3_76_leaf_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨150, 52, by omega, by omega, by omega, by omega, r3_76_leaf_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b118 : b ≤ 118
              ·
                exact ⟨118, 61, by omega, by omega, by omega, by omega, r3_76_leaf_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_j57 : j ≤ 57
                ·
                  exact ⟨150, 57, by omega, by omega, by omega, by omega, r3_76_leaf_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b134 : b ≤ 134
                  ·
                    exact ⟨134, 61, by omega, by omega, by omega, by omega, r3_76_leaf_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨150, 61, by omega, by omega, by omega, by omega, r3_76_leaf_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b88 : b ≤ 88
          ·
            by_cases h_j70 : j ≤ 70
            ·
              exact ⟨88, 70, by omega, by omega, by omega, by omega, r3_76_leaf_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨83, 77, by omega, by omega, by omega, by omega, r3_76_leaf_20.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b117 : b ≤ 117
            ·
              by_cases h_j66 : j ≤ 66
              ·
                exact ⟨117, 66, by omega, by omega, by omega, by omega, r3_76_leaf_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨111, 70, by omega, by omega, by omega, by omega, r3_76_leaf_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b132 : b ≤ 132
              ·
                by_cases h_j64 : j ≤ 64
                ·
                  exact ⟨132, 64, by omega, by omega, by omega, by omega, r3_76_leaf_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨125, 66, by omega, by omega, by omega, by omega, r3_76_leaf_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨146, 63, by omega, by omega, by omega, by omega, r3_76_leaf_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b215 : b ≤ 215
        ·
          by_cases h_j52 : j ≤ 52
          ·
            by_cases h_b183 : b ≤ 183
            ·
              by_cases h_j47 : j ≤ 47
              ·
                exact ⟨183, 47, by omega, by omega, by omega, by omega, r3_76_leaf_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨183, 52, by omega, by omega, by omega, by omega, r3_76_leaf_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_j47 : j ≤ 47
              ·
                exact ⟨215, 47, by omega, by omega, by omega, by omega, r3_76_leaf_28.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b199 : b ≤ 199
                ·
                  exact ⟨199, 52, by omega, by omega, by omega, by omega, r3_76_leaf_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_j50 : j ≤ 50
                  ·
                    exact ⟨215, 50, by omega, by omega, by omega, by omega, r3_76_leaf_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨215, 52, by omega, by omega, by omega, by omega, r3_76_leaf_31.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b180 : b ≤ 180
            ·
              by_cases h_j57 : j ≤ 57
              ·
                by_cases h_b165 : b ≤ 165
                ·
                  exact ⟨165, 57, by omega, by omega, by omega, by omega, r3_76_leaf_32.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_j55 : j ≤ 55
                  ·
                    exact ⟨180, 55, by omega, by omega, by omega, by omega, r3_76_leaf_33.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_b173 : b ≤ 173
                    ·
                      exact ⟨173, 57, by omega, by omega, by omega, by omega, r3_76_leaf_34.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨180, 57, by omega, by omega, by omega, by omega, r3_76_leaf_35.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b162 : b ≤ 162
                ·
                  by_cases h_j59 : j ≤ 59
                  ·
                    exact ⟨162, 59, by omega, by omega, by omega, by omega, r3_76_leaf_36.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_b155 : b ≤ 155
                    ·
                      exact ⟨155, 61, by omega, by omega, by omega, by omega, r3_76_leaf_37.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨160, 60, by omega, by omega, by omega, by omega, r3_76_leaf_38.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b168 : b ≤ 168
                  ·
                    exact ⟨168, 59, by omega, by omega, by omega, by omega, r3_76_leaf_39.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨174, 58, by omega, by omega, by omega, by omega, r3_76_leaf_40.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b195 : b ≤ 195
              ·
                by_cases h_j55 : j ≤ 55
                ·
                  by_cases h_b188 : b ≤ 188
                  ·
                    exact ⟨188, 55, by omega, by omega, by omega, by omega, r3_76_leaf_41.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    by_cases h_j54 : j ≤ 54
                    ·
                      exact ⟨195, 54, by omega, by omega, by omega, by omega, r3_76_leaf_42.trans (Nat.mul_le_mul_left _ (by omega))⟩
                    ·
                      exact ⟨195, 55, by omega, by omega, by omega, by omega, r3_76_leaf_43.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  by_cases h_b184 : b ≤ 184
                  ·
                    exact ⟨184, 57, by omega, by omega, by omega, by omega, r3_76_leaf_44.trans (Nat.mul_le_mul_left _ (by omega))⟩
                  ·
                    exact ⟨188, 56, by omega, by omega, by omega, by omega, r3_76_leaf_45.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                by_cases h_b202 : b ≤ 202
                ·
                  exact ⟨202, 54, by omega, by omega, by omega, by omega, r3_76_leaf_46.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨209, 53, by omega, by omega, by omega, by omega, r3_76_leaf_47.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          by_cases h_b247 : b ≤ 247
          ·
            by_cases h_j47 : j ≤ 47
            ·
              exact ⟨247, 47, by omega, by omega, by omega, by omega, r3_76_leaf_48.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              by_cases h_b230 : b ≤ 230
              ·
                by_cases h_j50 : j ≤ 50
                ·
                  exact ⟨230, 50, by omega, by omega, by omega, by omega, r3_76_leaf_49.trans (Nat.mul_le_mul_left _ (by omega))⟩
                ·
                  exact ⟨223, 52, by omega, by omega, by omega, by omega, r3_76_leaf_50.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨244, 49, by omega, by omega, by omega, by omega, r3_76_leaf_51.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b263 : b ≤ 263
            ·
              exact ⟨263, 47, by omega, by omega, by omega, by omega, r3_76_leaf_52.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨279, 45, by omega, by omega, by omega, by omega, r3_76_leaf_53.trans (Nat.mul_le_mul_left _ (by omega))⟩
  ·
    by_cases h_b425 : b ≤ 425
    ·
      by_cases h_j22 : j ≤ 22
      ·
        exact ⟨425, 22, by omega, by omega, by omega, by omega, r3_76_leaf_54.trans (Nat.mul_le_mul_left _ (by omega))⟩
      ·
        by_cases h_b351 : b ≤ 351
        ·
          by_cases h_j32 : j ≤ 32
          ·
            exact ⟨351, 32, by omega, by omega, by omega, by omega, r3_76_leaf_55.trans (Nat.mul_le_mul_left _ (by omega))⟩
          ·
            by_cases h_b316 : b ≤ 316
            ·
              by_cases h_j37 : j ≤ 37
              ·
                exact ⟨316, 37, by omega, by omega, by omega, by omega, r3_76_leaf_56.trans (Nat.mul_le_mul_left _ (by omega))⟩
              ·
                exact ⟨314, 42, by omega, by omega, by omega, by omega, r3_76_leaf_57.trans (Nat.mul_le_mul_left _ (by omega))⟩
            ·
              exact ⟨349, 37, by omega, by omega, by omega, by omega, r3_76_leaf_58.trans (Nat.mul_le_mul_left _ (by omega))⟩
        ·
          exact ⟨419, 32, by omega, by omega, by omega, by omega, r3_76_leaf_59.trans (Nat.mul_le_mul_left _ (by omega))⟩
    ·
      exact ⟨566, 22, by omega, by omega, by omega, by omega, r3_76_leaf_60.trans (Nat.mul_le_mul_left _ (by omega))⟩

/-! ### `b ≥ 500` Single-Factor `z_sep(G | Q_230)` Certificate (`≤ 4.700 T`) -/

theorem b500_we_24K1_76_ok :
    checkFactorFailBox4Weff 32160 13920 4320 500 3 1 1911342284634230
      (layerNeed24000_6976 - 1 * 1911342284634230) 1 353 = true := by
  decide +kernel

end Koala6978.Jet4.Subcase2bBudgetsR3_76

end
