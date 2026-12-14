import ProximityPrize.SubmissionLower.Jet4_Subcase2bBudgets
import ProximityPrize.SubmissionLower.Jet4_Subcase2bAncLeadDefs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

/-!
# Low-RAM `decide +kernel` Certificates for `Jet4_Subcase2bAncAux` (`Jet4_Subcase2bAncAuxDefs`)

Pure cost bounds and coarse tile certificates for the ancillary cases.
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

/-! ### 3. Pure-BVP Cut Cost Formula & Ultra-Compact 24-Tile `G_230 \ T1` Certificates -/

def g230PureBvpCost (b1 j1 t1 : ℕ) (c1 : BJHCap) (l1 : ℕ) (c_out : BJHCap) (lZ : ℕ) : ℕ :=
  let pb := max b1 j1; let pj := j1; let pt := t1
  let bf := max pb (max (pj + 1) 5); let jf := max pj 4
  let c0 : BJHCap := (bf, jf, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c4B : BJHCap := bjhLiftedCap ⟨pb, pj, pt⟩ 133455
  mainSharedCostBvp c0 c1 c2 c_out c4B l1 lZ +
  (if 2 ≤ l1 then cdivNat (bjhMixFast c0 c1 c2 c1 c1) (13824 * max 1 (l1 - 2)) else 0) +
  cdivNat (bjhMixFast c0 c1 c2 c_out c_out) (13824 * l1 * max 1 (lZ - 1)) +
  pureSingCost b1 j1 pt c0 c_out lZ 1

/-! ### 4. Coarse Tile Certificates for `t = 0` (`Row 3`) Factors in `R1`, `R2`, `R3` -/

def row3OneShotCost (b j : ℕ) (c_out : BJHCap) (lZ : ℕ) : ℕ :=
  let pb := max b (j + 1)
  let c0 : BJHCap := (max b (max j 5), max j 4, 0)
  let c1 : BJHCap := (max pb 5, max (j + 1) 4, 0)
  let c2 : BJHCap := (max pb (max (j + 2) 5), max (j + 2) 4, 1)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j + 1, 1⟩ 133455
  bvpTerm c0 c1 c2 c_out c4b lZ + cdivNat (bjhMixFast c0 c1 c2 c_out c0) (13824 * lZ) +
  cdivNat (bjhMixFast c0 c1 c2 c_out c_out) 13824

def row2ElimCost (B J : ℕ) : ℕ :=
  let B2 := max 2 B
  let tot := 1 + 267339 * (B2 - 1)
  let top := min tot (267339 * (max J 1 - 1) + 133671)
  let mb := B2 * top + J * (tot - top)
  cdivNat (82521 * mb + 46172 * (B2 * B2)) 46172

def row3R3Cost (b j : ℕ) : ℕ :=
  let pb := max b (j + 1)
  let bf := max pb (max (j + 2) 5)
  let jf := max (j + 1) 4
  let c0 : BJHCap := (bf, jf, 0)
  let c1 : BJHCap := (max b (max j 4), max j 4, 0)
  let c2 : BJHCap := (max bf (jf + 1), jf + 1, 1)
  let c4b : BJHCap := bjhLiftedCap ⟨pb, j + 1, 1⟩ 133455
  let c4E : BJHCap := bjhLiftedCap ⟨pb, j + 1, 1⟩ 133669
  bvpTerm c0 c1 c2 (308, 129, 0) c4b 1 +
  bvpTerm c0 c1 c2 (10667, 4667, 0) c4b 26 +
  cdivNat (bjhMixFast c0 c1 c2 (10667, 4667, 0) (10667, 4667, 0)) 13824 +
  bvpTerm c0 c1 c2 (4024, 1679, 0) c4b 1 +
  (2 * (1 + 2 * 133672 * (bf - 1)) * (bf * bf) + 2 * 133671 * (bf * bf)) +
  enxTerm c0 c1 c2 (32160, 13920, 0) c4E 2 +
  cdivNat (bjhMixFast c0 c1 c2 (32160, 13920, 0) (32160, 13920, 0)) 13824 +
  row2ElimCost (j * b) (j * j / 2)

private theorem r3_R1_0 : row3OneShotCost 151 23 (10667, 4667, 0) 26 ≤ 180000000000 * 15 := by decide +kernel
private theorem r3_R1_1 : row3OneShotCost 151 45 (10667, 4667, 0) 26 ≤ 180000000000 * 180 := by decide +kernel
private theorem r3_R1_2 : row3OneShotCost 302 45 (10667, 4667, 0) 26 ≤ 180000000000 * 166 := by decide +kernel
private theorem r3_R1_3 : row3OneShotCost 302 67 (10667, 4667, 0) 26 ≤ 180000000000 * 345 := by decide +kernel
private theorem r3_R1_4 : row3OneShotCost 302 88 (10667, 4667, 0) 26 ≤ 180000000000 * 510 := by decide +kernel
private theorem r3_R1_5 : row3OneShotCost 603 45 (10667, 4667, 0) 26 ≤ 180000000000 * 317 := by decide +kernel
private theorem r3_R1_6 : row3OneShotCost 453 67 (10667, 4667, 0) 26 ≤ 180000000000 * 625 := by decide +kernel
private theorem r3_R1_7 : row3OneShotCost 453 88 (10667, 4667, 0) 26 ≤ 180000000000 * 779 := by decide +kernel
private theorem r3_R1_8 : row3OneShotCost 603 67 (10667, 4667, 0) 26 ≤ 180000000000 * 776 := by decide +kernel
private theorem r3_R1_9 : row3OneShotCost 603 88 (10667, 4667, 0) 26 ≤ 180000000000 * 930 := by decide +kernel
private theorem r3_R1_10 : row3OneShotCost 183 128 (10667, 4667, 0) 26 ≤ 180000000000 * 668 := by decide +kernel
private theorem r3_R1_11 : row3OneShotCost 321 108 (10667, 4667, 0) 26 ≤ 180000000000 * 807 := by decide +kernel
private theorem r3_R1_12 : row3OneShotCost 252 128 (10667, 4667, 0) 26 ≤ 180000000000 * 947 := by decide +kernel
private theorem r3_R1_13 : row3OneShotCost 321 128 (10667, 4667, 0) 26 ≤ 180000000000 * 1016 := by decide +kernel
private theorem r3_R1_14 : row3OneShotCost 191 147 (10667, 4667, 0) 26 ≤ 180000000000 * 968 := by decide +kernel
private theorem r3_R1_15 : row3OneShotCost 184 163 (10667, 4667, 0) 26 ≤ 180000000000 * 1110 := by decide +kernel
private theorem r3_R1_16 : row3OneShotCost 254 146 (10667, 4667, 0) 26 ≤ 180000000000 * 1095 := by decide +kernel
private theorem r3_R1_17 : row3OneShotCost 317 137 (10667, 4667, 0) 26 ≤ 180000000000 * 1158 := by decide +kernel
private theorem r3_R1_18 : row3OneShotCost 390 108 (10667, 4667, 0) 26 ≤ 180000000000 * 945 := by decide +kernel
private theorem r3_R1_19 : row3OneShotCost 459 108 (10667, 4667, 0) 26 ≤ 180000000000 * 1014 := by decide +kernel
private theorem r3_R1_20 : row3OneShotCost 389 118 (10667, 4667, 0) 26 ≤ 180000000000 * 1085 := by decide +kernel
private theorem r3_R1_21 : row3OneShotCost 354 128 (10667, 4667, 0) 26 ≤ 180000000000 * 1155 := by decide +kernel
private theorem r3_R1_22 : row3OneShotCost 387 123 (10667, 4667, 0) 26 ≤ 180000000000 * 1188 := by decide +kernel
private theorem r3_R1_23 : row3OneShotCost 423 118 (10667, 4667, 0) 26 ≤ 180000000000 * 1153 := by decide +kernel
private theorem r3_R1_24 : row3OneShotCost 457 113 (10667, 4667, 0) 26 ≤ 180000000000 * 1187 := by decide +kernel
private theorem r3_R1_25 : row3OneShotCost 528 98 (10667, 4667, 0) 26 ≤ 180000000000 * 1083 := by decide +kernel
private theorem r3_R1_26 : row3OneShotCost 527 108 (10667, 4667, 0) 26 ≤ 180000000000 * 1153 := by decide +kernel
private theorem r3_R1_27 : row3OneShotCost 597 98 (10667, 4667, 0) 26 ≤ 180000000000 * 1152 := by decide +kernel
private theorem r3_R1_28 : row3OneShotCost 905 45 (10667, 4667, 0) 26 ≤ 180000000000 * 618 := by decide +kernel
private theorem r3_R1_29 : row3OneShotCost 751 67 (10667, 4667, 0) 26 ≤ 180000000000 * 926 := by decide +kernel
private theorem r3_R1_30 : row3OneShotCost 744 88 (10667, 4667, 0) 26 ≤ 180000000000 * 1080 := by decide +kernel
private theorem r3_R1_31 : row3OneShotCost 898 66 (10667, 4667, 0) 26 ≤ 180000000000 * 1074 := by decide +kernel
private theorem r3_R1_32 : row3OneShotCost 1206 44 (10667, 4667, 0) 26 ≤ 180000000000 * 920 := by decide +kernel

theorem row3R1_tile {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 1220) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 1220 ∧ j1 ≤ 174 ∧
      row3OneShotCost b1 j1 (10667, 4667, 0) 26 ≤ 180000000000 * (b + 7 * j) := by
  by_cases hB603 : b ≤ 603
  · by_cases hJ88 : j ≤ 88
    · by_cases hB302 : b ≤ 302
      · by_cases hJ45 : j ≤ 45
        · by_cases hB151 : b ≤ 151
          · by_cases hJ23 : j ≤ 23
            · exact ⟨151, 23, by omega, by omega, by omega, by omega, r3_R1_0.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨151, 45, by omega, by omega, by omega, by omega, r3_R1_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨302, 45, by omega, by omega, by omega, by omega, r3_R1_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hJ67 : j ≤ 67
          · exact ⟨302, 67, by omega, by omega, by omega, by omega, r3_R1_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨302, 88, by omega, by omega, by omega, by omega, r3_R1_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases hJ45 : j ≤ 45
        · exact ⟨603, 45, by omega, by omega, by omega, by omega, r3_R1_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hB453 : b ≤ 453
          · by_cases hJ67 : j ≤ 67
            · exact ⟨453, 67, by omega, by omega, by omega, by omega, r3_R1_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨453, 88, by omega, by omega, by omega, by omega, r3_R1_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hJ67 : j ≤ 67
            · exact ⟨603, 67, by omega, by omega, by omega, by omega, r3_R1_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨603, 88, by omega, by omega, by omega, by omega, r3_R1_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases hB321 : b ≤ 321
      · by_cases hJ128 : j ≤ 128
        · by_cases hB183 : b ≤ 183
          · exact ⟨183, 128, by omega, by omega, by omega, by omega, r3_R1_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hJ108 : j ≤ 108
            · exact ⟨321, 108, by omega, by omega, by omega, by omega, r3_R1_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · by_cases hB252 : b ≤ 252
              · exact ⟨252, 128, by omega, by omega, by omega, by omega, r3_R1_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
              · exact ⟨321, 128, by omega, by omega, by omega, by omega, r3_R1_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hB191 : b ≤ 191
          · by_cases hJ147 : j ≤ 147
            · exact ⟨191, 147, by omega, by omega, by omega, by omega, r3_R1_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨184, 163, by omega, by omega, by omega, by omega, r3_R1_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hB254 : b ≤ 254
            · exact ⟨254, 146, by omega, by omega, by omega, by omega, r3_R1_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨317, 137, by omega, by omega, by omega, by omega, r3_R1_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases hB459 : b ≤ 459
        · by_cases hJ108 : j ≤ 108
          · by_cases hB390 : b ≤ 390
            · exact ⟨390, 108, by omega, by omega, by omega, by omega, r3_R1_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨459, 108, by omega, by omega, by omega, by omega, r3_R1_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hB389 : b ≤ 389
            · by_cases hJ118 : j ≤ 118
              · exact ⟨389, 118, by omega, by omega, by omega, by omega, r3_R1_20.trans (Nat.mul_le_mul_left _ (by omega))⟩
              · by_cases hB354 : b ≤ 354
                · exact ⟨354, 128, by omega, by omega, by omega, by omega, r3_R1_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
                · exact ⟨387, 123, by omega, by omega, by omega, by omega, r3_R1_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · by_cases hB423 : b ≤ 423
              · exact ⟨423, 118, by omega, by omega, by omega, by omega, r3_R1_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
              · exact ⟨457, 113, by omega, by omega, by omega, by omega, r3_R1_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hB528 : b ≤ 528
          · by_cases hJ98 : j ≤ 98
            · exact ⟨528, 98, by omega, by omega, by omega, by omega, r3_R1_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨527, 108, by omega, by omega, by omega, by omega, r3_R1_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨597, 98, by omega, by omega, by omega, by omega, r3_R1_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases hB905 : b ≤ 905
    · by_cases hJ45 : j ≤ 45
      · exact ⟨905, 45, by omega, by omega, by omega, by omega, r3_R1_28.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases hB751 : b ≤ 751
        · by_cases hJ67 : j ≤ 67
          · exact ⟨751, 67, by omega, by omega, by omega, by omega, r3_R1_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨744, 88, by omega, by omega, by omega, by omega, r3_R1_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨898, 66, by omega, by omega, by omega, by omega, r3_R1_31.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · exact ⟨1206, 44, by omega, by omega, by omega, by omega, r3_R1_32.trans (Nat.mul_le_mul_left _ (by omega))⟩

private theorem r3_R2_0 : row3OneShotCost 99 16 (32160, 13920, 0) 8 ≤ 765000000000 * 15 := by decide +kernel
private theorem r3_R2_1 : row3OneShotCost 99 30 (32160, 13920, 0) 8 ≤ 765000000000 * 128 := by decide +kernel
private theorem r3_R2_2 : row3OneShotCost 197 30 (32160, 13920, 0) 8 ≤ 765000000000 * 114 := by decide +kernel
private theorem r3_R2_3 : row3OneShotCost 197 44 (32160, 13920, 0) 8 ≤ 765000000000 * 233 := by decide +kernel
private theorem r3_R2_4 : row3OneShotCost 197 58 (32160, 13920, 0) 8 ≤ 765000000000 * 338 := by decide +kernel
private theorem r3_R2_5 : row3OneShotCost 393 30 (32160, 13920, 0) 8 ≤ 765000000000 * 212 := by decide +kernel
private theorem r3_R2_6 : row3OneShotCost 295 44 (32160, 13920, 0) 8 ≤ 765000000000 * 415 := by decide +kernel
private theorem r3_R2_7 : row3OneShotCost 295 58 (32160, 13920, 0) 8 ≤ 765000000000 * 513 := by decide +kernel
private theorem r3_R2_8 : row3OneShotCost 393 44 (32160, 13920, 0) 8 ≤ 765000000000 * 513 := by decide +kernel
private theorem r3_R2_9 : row3OneShotCost 393 58 (32160, 13920, 0) 8 ≤ 765000000000 * 611 := by decide +kernel
private theorem r3_R2_10 : row3OneShotCost 119 84 (32160, 13920, 0) 8 ≤ 765000000000 * 443 := by decide +kernel
private theorem r3_R2_11 : row3OneShotCost 208 71 (32160, 13920, 0) 8 ≤ 765000000000 * 533 := by decide +kernel
private theorem r3_R2_12 : row3OneShotCost 164 84 (32160, 13920, 0) 8 ≤ 765000000000 * 624 := by decide +kernel
private theorem r3_R2_13 : row3OneShotCost 208 84 (32160, 13920, 0) 8 ≤ 765000000000 * 669 := by decide +kernel
private theorem r3_R2_14 : row3OneShotCost 124 96 (32160, 13920, 0) 8 ≤ 765000000000 * 638 := by decide +kernel
private theorem r3_R2_15 : row3OneShotCost 121 107 (32160, 13920, 0) 8 ≤ 765000000000 * 728 := by decide +kernel
private theorem r3_R2_16 : row3OneShotCost 165 96 (32160, 13920, 0) 8 ≤ 765000000000 * 720 := by decide +kernel
private theorem r3_R2_17 : row3OneShotCost 205 90 (32160, 13920, 0) 8 ≤ 765000000000 * 761 := by decide +kernel
private theorem r3_R2_18 : row3OneShotCost 253 71 (32160, 13920, 0) 8 ≤ 765000000000 * 622 := by decide +kernel
private theorem r3_R2_19 : row3OneShotCost 298 71 (32160, 13920, 0) 8 ≤ 765000000000 * 667 := by decide +kernel
private theorem r3_R2_20 : row3OneShotCost 252 78 (32160, 13920, 0) 8 ≤ 765000000000 * 713 := by decide +kernel
private theorem r3_R2_21 : row3OneShotCost 247 84 (32160, 13920, 0) 8 ≤ 765000000000 * 762 := by decide +kernel
private theorem r3_R2_22 : row3OneShotCost 274 78 (32160, 13920, 0) 8 ≤ 765000000000 * 757 := by decide +kernel
private theorem r3_R2_23 : row3OneShotCost 296 75 (32160, 13920, 0) 8 ≤ 765000000000 * 779 := by decide +kernel
private theorem r3_R2_24 : row3OneShotCost 343 65 (32160, 13920, 0) 8 ≤ 765000000000 * 712 := by decide +kernel
private theorem r3_R2_25 : row3OneShotCost 338 71 (32160, 13920, 0) 8 ≤ 765000000000 * 761 := by decide +kernel
private theorem r3_R2_26 : row3OneShotCost 387 65 (32160, 13920, 0) 8 ≤ 765000000000 * 757 := by decide +kernel
private theorem r3_R2_27 : row3OneShotCost 590 30 (32160, 13920, 0) 8 ≤ 765000000000 * 408 := by decide +kernel
private theorem r3_R2_28 : row3OneShotCost 488 44 (32160, 13920, 0) 8 ≤ 765000000000 * 611 := by decide +kernel
private theorem r3_R2_29 : row3OneShotCost 485 58 (32160, 13920, 0) 8 ≤ 765000000000 * 709 := by decide +kernel
private theorem r3_R2_30 : row3OneShotCost 583 44 (32160, 13920, 0) 8 ≤ 765000000000 * 706 := by decide +kernel
private theorem r3_R2_31 : row3OneShotCost 786 29 (32160, 13920, 0) 8 ≤ 765000000000 * 605 := by decide +kernel

theorem row3R2_tile {b j : ℕ}
    (hj2 : 2 ≤ j) (hj2b : j ≤ 2 * b) (hw : b + 7 * j ≤ 800) :
    ∃ b1 j1 : ℕ, b ≤ b1 ∧ j ≤ j1 ∧ b1 ≤ 800 ∧ j1 ≤ 114 ∧
      row3OneShotCost b1 j1 (32160, 13920, 0) 8 ≤ 765000000000 * (b + 7 * j) := by
  by_cases hB393 : b ≤ 393
  · by_cases hJ58 : j ≤ 58
    · by_cases hB197 : b ≤ 197
      · by_cases hJ30 : j ≤ 30
        · by_cases hB99 : b ≤ 99
          · by_cases hJ16 : j ≤ 16
            · exact ⟨99, 16, by omega, by omega, by omega, by omega, r3_R2_0.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨99, 30, by omega, by omega, by omega, by omega, r3_R2_1.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨197, 30, by omega, by omega, by omega, by omega, r3_R2_2.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hJ44 : j ≤ 44
          · exact ⟨197, 44, by omega, by omega, by omega, by omega, r3_R2_3.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨197, 58, by omega, by omega, by omega, by omega, r3_R2_4.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases hJ30 : j ≤ 30
        · exact ⟨393, 30, by omega, by omega, by omega, by omega, r3_R2_5.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hB295 : b ≤ 295
          · by_cases hJ44 : j ≤ 44
            · exact ⟨295, 44, by omega, by omega, by omega, by omega, r3_R2_6.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨295, 58, by omega, by omega, by omega, by omega, r3_R2_7.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hJ44 : j ≤ 44
            · exact ⟨393, 44, by omega, by omega, by omega, by omega, r3_R2_8.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨393, 58, by omega, by omega, by omega, by omega, r3_R2_9.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · by_cases hB208 : b ≤ 208
      · by_cases hJ84 : j ≤ 84
        · by_cases hB119 : b ≤ 119
          · exact ⟨119, 84, by omega, by omega, by omega, by omega, r3_R2_10.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hJ71 : j ≤ 71
            · exact ⟨208, 71, by omega, by omega, by omega, by omega, r3_R2_11.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · by_cases hB164 : b ≤ 164
              · exact ⟨164, 84, by omega, by omega, by omega, by omega, r3_R2_12.trans (Nat.mul_le_mul_left _ (by omega))⟩
              · exact ⟨208, 84, by omega, by omega, by omega, by omega, r3_R2_13.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hB124 : b ≤ 124
          · by_cases hJ96 : j ≤ 96
            · exact ⟨124, 96, by omega, by omega, by omega, by omega, r3_R2_14.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨121, 107, by omega, by omega, by omega, by omega, r3_R2_15.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hB165 : b ≤ 165
            · exact ⟨165, 96, by omega, by omega, by omega, by omega, r3_R2_16.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨205, 90, by omega, by omega, by omega, by omega, r3_R2_17.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases hB298 : b ≤ 298
        · by_cases hJ71 : j ≤ 71
          · by_cases hB253 : b ≤ 253
            · exact ⟨253, 71, by omega, by omega, by omega, by omega, r3_R2_18.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨298, 71, by omega, by omega, by omega, by omega, r3_R2_19.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · by_cases hB252 : b ≤ 252
            · by_cases hJ78 : j ≤ 78
              · exact ⟨252, 78, by omega, by omega, by omega, by omega, r3_R2_20.trans (Nat.mul_le_mul_left _ (by omega))⟩
              · exact ⟨247, 84, by omega, by omega, by omega, by omega, r3_R2_21.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · by_cases hB274 : b ≤ 274
              · exact ⟨274, 78, by omega, by omega, by omega, by omega, r3_R2_22.trans (Nat.mul_le_mul_left _ (by omega))⟩
              · exact ⟨296, 75, by omega, by omega, by omega, by omega, r3_R2_23.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · by_cases hB343 : b ≤ 343
          · by_cases hJ65 : j ≤ 65
            · exact ⟨343, 65, by omega, by omega, by omega, by omega, r3_R2_24.trans (Nat.mul_le_mul_left _ (by omega))⟩
            · exact ⟨338, 71, by omega, by omega, by omega, by omega, r3_R2_25.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨387, 65, by omega, by omega, by omega, by omega, r3_R2_26.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · by_cases hB590 : b ≤ 590
    · by_cases hJ30 : j ≤ 30
      · exact ⟨590, 30, by omega, by omega, by omega, by omega, r3_R2_27.trans (Nat.mul_le_mul_left _ (by omega))⟩
      · by_cases hB488 : b ≤ 488
        · by_cases hJ44 : j ≤ 44
          · exact ⟨488, 44, by omega, by omega, by omega, by omega, r3_R2_28.trans (Nat.mul_le_mul_left _ (by omega))⟩
          · exact ⟨485, 58, by omega, by omega, by omega, by omega, r3_R2_29.trans (Nat.mul_le_mul_left _ (by omega))⟩
        · exact ⟨583, 44, by omega, by omega, by omega, by omega, r3_R2_30.trans (Nat.mul_le_mul_left _ (by omega))⟩
    · exact ⟨786, 29, by omega, by omega, by omega, by omega, r3_R2_31.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem row2_max_le : row2ElimCost 1220 174 ≤ 180000000000 * 8 := by decide +kernel

end Koala6978.Jet4.Subcase2bAncAuxDefs
