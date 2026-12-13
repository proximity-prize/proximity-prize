import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407

/-!
# `64.36` Upstream `StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`, and Plane Gates

Two plain `TotalSlots` payers at `A = 1,480,023`, `H ∈ [0, 106 * q]`, `0 ≤ G ≤ 60000`,
requiring ZERO tangent assumptions:

1. **Gate 1 (`base = 3000`, `s = 750`, three depth `4000`, `J = 8468`, `T = 750000000 * q`):**
   - Pays at `1,991,870,732,157,483,970 * q` (`W ≤ 12590712499`, `B = 11470`, `D = 45000000`,
     `Hseed = 750079500 * q`).
   - Failure implies `t + a linear bound depending on the size of the third-order set`, hence:
     - `7 t + 8 p - 8 v ≤ 2097100 < 2097163` (`StrongFourth`),
     - `3 t + 4 p < 1047000` (`HighWeight` / `DerivativeGate`),
     - `WF ≤ 5592400` and `p < 252000`.
2. **Gate 2 (`s = 1892`, `J = 11461`, `rD = 72`, depths `(5280, 4640, 4072, 4000, 4784)`,
   `T = 750000000 * q`):**
   - Pays at `3,310,443,488,102,100,923 * q` (`base = 4960`, `B = 19029`, `W ≤ 20503116071`,
     `D = 75120000`, `Hseed = 750200552 * q`).
   - Failure implies `t + 2 p ≤ 440399`.
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! ### Part 1: Self-Contained `64.36` P64 Allowance Checker (`A = 1480023`) -/

def A6430 : ℕ := 1480023

/-- All 22+ `hybrid_p64_card_le` side conditions specialized to `A = 1,480,023`
and `Ch_light ≤ 300,000,000,000`. -/
def checkSideP64_6430 (d m B W_Phi DeltaMax q₀ : ℕ) (w : CapWitness) : Bool :=
  let M_W : ℕ := (4 * W_Phi) / wY
  let N_eff : ℕ := (A6430 - wY) + DeltaMax
  let tNum : ℕ := N - wY
  let tDen : ℕ := A6430 - wY
  let psi0 : ℕ := 1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2 * B * W_Phi < 2 ^ 64) &&
  ((M_W + B) * (4 * W_Phi) < 2 ^ 64) &&
  (1 ≤ w.h0) && (1 ≤ w.q_aux) && (0 < w.M0) &&
  (B ≤ 2 * m * (w.h0 + 1)) &&
  (A6430 + 4 * DeltaMax + 1 ≤ 4 * (w.h0 + 1) * wY) &&
  (4 * B ≤ w.q_aux) &&
  (M_W * (8 * N) ≤ w.q_aux * w.slack) &&
  (8 * wY * w.slack * (w.h0 + 1) ^ 2 +
    16 * wY * (A6430 - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 ≤
    64 * wY * w.P0 * (w.h0 + 1) ^ 2) &&
  (w.M0 + w.P0 == A6430 - wY) &&
  (2 * N_eff ≤ w.M0 * (w.h0 + 1)) &&
  ((2 * w.h0 - 1) * tDen + tNum * psi0 ≤ w.Cd * tDen) &&
  (208984 ≤ w.Cd) &&
  (2 * N_eff * N * 6 + N * w.M0 ≤ w.Cd * w.M0) &&
  (16 * N_eff * N + N * 10000 ^ 2 ≤ w.Cd * 10000 ^ 2) &&
  (q₀ * (w.q_aux + M_W) ≤ w.Ch) &&
  (300000000000 ≤ w.Ch * (w.h0 + 1)) &&
  (q₀ * (tNum + (N - wY - 1) * tDen) ≤ w.Ch * tDen) &&
  (2 * N_eff * N * (2 * q₀ + 2) ≤ w.Ch * w.M0) &&
  (2 * N_eff * (4 * q₀ + 1) ≤ w.Ch * 10000)

def allowance6430 (m B W D q H cap : ℕ) (c : CapWitness) : Bool :=
  if c.useP64 then
    let mb := max (4 * W / 1048575) (4 * B)
    checkSideP64_6430 1 m B W D q c &&
    decide ((c.Cd + mb + B + 1) * H + (c.Cd + mb + B) * q * B + c.Ch * B ≤ cap)
  else
    let den := A6430 - 1048575
    let num := 2097152 - 1048575
    let psi := 1 + (2 * 1048575 - 1) * (2 * B - 1) + 2 * (B - (2 * 1048575 + 1))
    decide (1 ≤ B ∧ (((2 * B - 1) * den + num * psi) * H + num * q * B +
      q * (2097152 - 1048575 - 1) * B * den ≤ cap * den))

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 259, 3887204688, 220, 453, 430995, 3215386715, 3887255661 * q, 0, 0⟩

def gate2Witness (q : ℕ) : CapWitness :=
  ⟨true, 354, 5964529069, 220, 339, 431109, 4412384211, 5964607282 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 3000 12110 13362463859 54600000 q (750096460 * q)
      (2411983525300720030 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem gate2_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 4960 19029 20503116071 75120000 q (750200552 * q)
      (3310443488102100923 * q) (gate2Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

/-! ### Part 2: Fast Bridge from `affineMoments` to `TotalSlots` `moments` -/

private theorem moments_eq_affineMoments (w s n : ℕ) :
    moments w s n =
      (affineMoments w s n n 0, affineMoments w s n n 1,
        affineMoments w s n n 3, affineMoments w s n n 4) := by
  have hterm : ∀ d ∈ Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0, affineMomentAt w s n d 1,
          affineMomentAt w s n d 3, affineMomentAt w s n d 4) := by
    intro d hd
    have hlt : d < n := Finset.mem_range.mp hd
    have hcut : cut n d = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw : diagonalWidth s n d = gradeCount s d := by
      simp [diagonalWidth, gradeCount, hcut]
    have hch : diagonalChargeSum w s n d = gradeCharge w s d := by
      simp [diagonalChargeSum, diagonalIndexSum, gradeCharge, hcut, hdw, gradeCount,
        Nat.mul_comm]
    simp [momentsAt, affineMomentAt, hdw, hch]
  have h1 : (moments w s n).1 = affineMoments w s n n 0 := by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h2 : (moments w s n).2.1 = affineMoments w s n n 1 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h3 : (moments w s n).2.2.1 = affineMoments w s n n 3 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h4 : (moments w s n).2.2.2 = affineMoments w s n n 4 := by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  ext <;> assumption

private theorem g1_src_early :
    affineMoments 1048575 910 8469 911 =
      ![415416, 252019040, 0, 264260738858480, 180424019455627220, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 910 8469 8469 =
      ![7296975, 32523091860, 0, 34102897791700080, 193216098273843339975, 0, 0, 0] := by
  apply extendPairReceipt 1048575 910 8469 911 3779 0 910 0 911 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 910 8469 =
      (7296975, 32523091860, 34102897791700080, 193216098273843339975) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 909 8464 910 =
      ![414505, 251190030, 0, 263391460112235, 179632975796544270, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 909 8464 8464 =
      ![7284868, 32449148118, 0, 34025362241373498, 192662320463642820723, 0, 0, 0] := by
  apply extendPairReceipt 1048575 909 8464 910 3777 0 909 0 910 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 909 8464 =
      (7284868, 32449148118, 34025362241373498, 192662320463642820723) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g2_src_early :
    affineMoments 1048575 1892 11462 1893 =
      ![1792671, 2261155688, 0, 2370990194966756, 3365027834206568453, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_8607 :
    affineMoments 1048575 1892 11462 11461 =
      ![19900111, 123155481240, 0, 129137740485542580, 994572965018742368325, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1892 11462 1893 4784 0 1892 0 1893 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 1892 11462 11462 =
      ![19902003, 123177165452, 0, 129160478006351594, 994833559744734477779, 0, 0, 0] := by
  rw [show (11462 : ℕ) = 11461 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 1892 11462 =
      (19902003, 123177165452, 129160478006351594, 994833559744734477779) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 1891 11457 1892 =
      ![1790778, 2257574132, 0, 2367234666674834, 3357922374678252029, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_8602 :
    affineMoments 1048575 1891 11457 11456 =
      ![19881084, 122983233614, 0, 128957125958150042, 992747256136172409311, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1891 11457 1892 4782 0 1891 0 1892 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 1891 11457 11457 =
      ![19882975, 123004896910, 0, 128979841546966247, 993007485921650853791, 0, 0, 0] := by
  rw [show (11457 : ℕ) = 11456 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 1891 11457 =
      (19882975, 123004896910, 128979841546966247, 993007485921650853791) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

/-! ### Part 3: Local `rankKerD` & `localMoment` Receipts -/

private theorem g1_loc_3000_910 :
    rankKerD 3000 910 = 7079311515 ∧ localMoment 3000 910 = 16418751762405 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3000_909 :
    rankKerD 3000 909 = 7072624920 ∧ localMoment 3000 909 = 16400623852985 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2999_909 :
    rankKerD 2999 909 = 7067581515 ∧ localMoment 2999 909 = 16384257896390 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2998_909 :
    rankKerD 2998 909 = 7062539929 ∧ localMoment 2998 909 = 16367902850157 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_4000_910 :
    rankKerD 4000 910 = 13039217015 ∧ localMoment 4000 910 = 38878165660405 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3997_909 :
    rankKerD 3997 909 = 13005857662 ∧ localMoment 3997 909 = 38748122403648 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1550 :
    rankKerD 5280 1892 = 44443343626 ∧ localMoment 5280 1892 = 186257549974925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1549 :
    rankKerD 5280 1891 = 44423660820 ∧ localMoment 5280 1891 = 186158281022505 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3596_1550 :
    rankKerD 4640 1892 = 33573126346 ∧ localMoment 4640 1892 = 126578804257805 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3595_1549 :
    rankKerD 4639 1891 = 33542817866 ∧ localMoment 4639 1891 = 126429639541939 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3060_1550 :
    rankKerD 4072 1892 = 25224336030 ∧ localMoment 4072 1892 = 85726582140421 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 4070 1891 = 25186438915 ∧ localMoment 4070 1891 = 85555039847255 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3000_1550 :
    rankKerD 4000 1892 = 24253245066 ∧ localMoment 4000 1892 = 81287176620685 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_2998_1549 :
    rankKerD 3998 1891 = 24216337735 ∧ localMoment 3998 1891 = 81122376333167 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3850_1550 :
    rankKerD 4784 1892 = 35883755314 ∧ localMoment 4784 1892 = 138681496375037 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3847_1549 :
    rankKerD 4781 1891 = 35819210707 ∧ localMoment 4781 1891 = 138347783978831 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

/-! ### Part 4: Gate 1 (`StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`) -/

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (3000 * A6430 + 1000 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + if i ∈ three f then 1000 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 910 : ℤ) * (T + 1) - q * localMoment m 910 -
    ((rankKerD (m - k) 909 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 909)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 3000 2
  2097152 * c + n₀ * (gate1LocalCost q T H 3000 0 - c) +
    n₁ * (gate1LocalCost q T H 3000 1 - c) + n₃ * (gate1LocalCost q T H 4000 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 7296975 - q * 32523091860) -
    (((T : ℤ) + 1) * 34102897791700080 - q * 193216098273843339975)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 7284868 - q * 32449148118) -
    (((T : ℤ) - H + 1) * 34025362241373498 - q * 192662320463642820723)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1631468751686211365332 + 5463618558136750 * t + 15127421078164326 * n₀ +
        7562346299990706 * n₁ - 6721140007756516 * n₃
    else
      -1631362260079591531200 + 5463617785940742 * t + 15127418940146234 * n₀ +
        7562345231174474 * n₁ - 6720855599099912 * n₃
  else
    if upper = false then
      -3262937501197210669702 + 10927237108988632 * t + 30254842136158670 * n₀ +
        15124692589898240 * n₁ - 13442280006551498 * n₃
    else
      -3262724517983971001438 + 10927235564596616 * t + 30254837860122486 * n₀ +
        15124690452265776 * n₁ - 13441711189238290 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (6000 * A6430 - 1 + 2000 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_3000_910.1, g1_loc_3000_910.2, g1_loc_3000_909.1, g1_loc_3000_909.2,
      g1_loc_2999_909.1, g1_loc_2999_909.2, g1_loc_2998_909.1, g1_loc_2998_909.2,
      g1_loc_4000_910.1, g1_loc_4000_910.2, g1_loc_3997_909.1, g1_loc_3997_909.2] <;>
    ring

private theorem gate1_endpoint_positive (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ)
    (hp : 0 < q) (hi : H ≤ 106 * q)
    (p0 : 0 < gate1ExactMargin q W WF 0 n₀ n₁ n₃)
    (p1 : 0 < gate1ExactMargin q W WF (106 * q) n₀ n₁ n₃) :
    0 < gate1ExactMargin q W WF H n₀ n₁ n₃ := by
  have eq : (106 * (q : ℤ)) * gate1ExactMargin q W WF H n₀ n₁ n₃ =
      ((106 * (q : ℤ)) - H) * gate1ExactMargin q W WF 0 n₀ n₁ n₃ +
      (H : ℤ) * gate1ExactMargin q W WF (106 * q) n₀ n₁ n₃ := by
    unfold gate1ExactMargin gate1GroupedCost gate1LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 106 * (q : ℤ) * gate1ExactMargin q W WF H n₀ n₁ n₃ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ) := Int.natCast_nonneg H
  have h2 : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate1Pass (q : ℕ) (t n₀ n₁ n₃ : ℤ) : Prop :=
  0 < gate1EncodedMargin q false t n₀ n₁ n₃ ∧
  0 < gate1EncodedMargin q true t n₀ n₁ n₃

/-- Failure supplies the bounds used in this branch. -/
theorem gate1_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 10000)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000 * (t : ℤ) + 2768 * (n₀ : ℤ) + 1384 * (n₁ : ℤ) - 1231 * (n₃ : ℤ) ≤ 298606000 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1047000 ∧
    t + 5242874 ≤ 5592400 ∧
    n₀ + n₁ < 252000 := by
  have hbase : 1000 * (t : ℤ) + 2768 * (n₀ : ℤ) + 1384 * (n₁ : ℤ) - 1231 * (n₃ : ℤ) ≤ 298606000 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,480,023`, ready for `allowance6430`
at cost `1,991,870,732,157,483,970 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 12110 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750096460 * q) ∧
    weightedSupportDegree Q wY ≤ 13362463859 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 54600000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 3000 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 3000 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 3000 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 4000 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 8468 ≤ W) (r : q * 8468 ≤ T + 1) :
    (linearDimension 1048575 W 910 q T 8468 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 7296975 - q * 32523091860) -
        (((T : ℤ) + 1) * 34102897791700080 - q * 193216098273843339975) := by
  have ss := dimension_eq_moments 1048575 W 910 q T 8468 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8463 ≤ W - WF) (r : q * 8463 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 909 q (T - H) 8463 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 7284868 - q * 32449148118) -
        (((T : ℤ) - H + 1) * 34025362241373498 - q * 192662320463642820723) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 909 q (T - H) 8463 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g1_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem charge_gap_identity {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) :
    (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      G_val f.WF f.k Az := by
  have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
      (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
      (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [B6402ResidualGap.charge]
  have hsum : (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      -((Az.filter fun i => f.k i = 0).card : ℤ) + ((Az.filter fun i => f.k i = 1).card : ℤ) +
      3 * ((Az.filter fun i => f.k i = 2).card : ℤ) + 5 * ((Az.filter fun i => 3 ≤ f.k i).card : ℤ) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold G_val
  rw [hsum]
  push_cast
  rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

private theorem gate1_rooms_aux (wf n₃ : ℕ) (hwf : wf ≤ 5872020) :
    1048575 * 8468 ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 ∧
    1048575 * 8463 ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,480,023` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 10000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2768 * (count f.k 0 : ℤ) +
        1384 * (count f.k 1 : ℤ) - 1231 * (count f.k 3 : ℤ) ≤ 298606000 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1047000 ∧
      f.WF ≤ 5592400 ∧
      count f.k 0 + count f.k 1 < 252000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 6000 * A6430 - 1 + 2000 * ((count f.k 3 : ℕ) : ℤ) := by
      dsimp only [W, gate1Weight, A6430]
      rw [h3eq]
      omega
    have hWFint : ((f.WF - 5242874 : ℕ) : ℤ) + 5242874 = (f.WF : ℤ) := by omega
    have hp0 : 0 < gate1ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) := by
      have he := gate1_exact_endpoint q hq false (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
      rw [ite_eq_right Bool.false_ne_true, zero_mul, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.1
    have hp1 : 0 < gate1ExactMargin q W f.WF (106 * q) (count f.k 0) (count f.k 1) (count f.k 3) := by
      have he := gate1_exact_endpoint q hq true (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
      rw [ite_eq_left rfl, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.2
    have hpos : 0 < gate1ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) :=
      gate1_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
        (by rcases hq with rfl | rfl <;> decide) height hp0 hp1
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    obtain ⟨hsr, hcr, hWle⟩ := gate1_rooms_aux f.WF (three f).card wfHi
    have hrt : q * 8468 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8463 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 910 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 909 q (T - H)) := by
      have hd : gate1Depth f i ≤ 4000 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (910 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (909 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 910 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 909 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 910 q T 8468 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 909 q (T - H) 8463 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 910 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 909 q (T - H) 8463) <
        Fintype.card (TotalSlots wY W 910 q T 8468) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 909 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 909 q (T - H) 8463 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 910 q T 8468 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 909 q (T - H) 8463 2 : ℤ) + _ <
          (linearDimension 1048575 W 910 q T 8468 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 910) (q := q) (T := T) (H := H) (J := 8468)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 3000 0 1000 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 910 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 13362463859 := by
      have : W + 910 * (f.WF - (wY - 1)) ≤ 13362463859 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (3000 * 1480023 + 1000 * (three f).card) - 1 + 910 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750096460 * q := by
      intro j a
      have := zcap j a
      have : T + 910 * H ≤ 750096460 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 54600000 := by
      intro z hz
      have hsite (i : I) :
          (6000 : ℤ) + (if i ∈ three f then (2000 : ℤ) else 0) +
            (910 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 910 ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
          simpa using ord i
        have hk := kcap i
        unfold resultantOrder gate1Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hi : i ∈ three f <;> simp only [hi, ite_true, ite_false, add_zero] at o ⊢ <;>
          interval_cases h : f.k i <;> simp at o ⊢ <;> omega
      have hsumL := Finset.sum_le_sum (fun i (_ : i ∈ Az z) => hsite i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gap z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) ≤
          (6000 * A6430 - 1 + 2000 * ((three f).card : ℤ)) + 910 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap hpass
    have hpart : count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 := by
      have hp : ∀ i : I,
          (if f.k i = 0 then 1 else 0) + (if f.k i = 1 then 1 else 0) +
          (if f.k i = 2 then 1 else 0) + (if f.k i = 3 then 1 else 0) = 1 := by
        intro i; have := kcap i; interval_cases f.k i <;> decide
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ Finset.univ) => hp i)
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, BinaryLargeGap.index_card] at hs
      exact hs
    refine ⟨hb1, ?_, hb3, by omega, hb5⟩
    change 7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * 1048575
    omega

namespace High36

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 214, 3662695034, 220, 542, 430906, 2655390039, 3662743063 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 3000 11488 12590712499 45000000 q (750079500 * q)
      (1991870859386588572 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 750 8487 751 =
      ![282376, 141188000, 0, 148046136506000, 83312963318751500, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 750 8487 8487 =
      ![6088244, 26955591292, 0, 28264956892664900, 160302432216886857200, 0, 0, 0] := by
  apply extendPairReceipt 1048575 750 8487 751 3868 0 750 0 751 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 750 8487 =
      (6088244, 26955591292, 28264956892664900, 160302432216886857200) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 749 8482 750 =
      ![281625, 140624750, 0, 147455526918875, 82870006128407750, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 749 8482 8482 =
      ![6076759, 26888067660, 0, 28194153307442259, 159806107119774451410, 0, 0, 0] := by
  apply extendPairReceipt 1048575 749 8482 750 3866 0 749 0 750 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 749 8482 =
      (6076759, 26888067660, 28194153307442259, 159806107119774451410) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_3000_750 :
    rankKerD 3000 750 = 5982188875 ∧ localMoment 3000 750 = 13522991788125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3000_749 :
    rankKerD 3000 749 = 5975155000 ∧ localMoment 3000 749 = 13504919508625 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2999_749 :
    rankKerD 2999 749 = 5970938875 ∧ localMoment 2999 749 = 13491432724750 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2998_749 :
    rankKerD 2998 749 = 5966724249 ∧ localMoment 2998 749 = 13477954931877 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_4000_750 :
    rankKerD 4000 750 = 10954814375 ∧ localMoment 4000 750 = 32035606246125 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3997_749 :
    rankKerD 3997 749 = 10924388622 ∧ localMoment 3997 749 = 31920967660008 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (3000 * A6430 + 1000 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + if i ∈ three f then 1000 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 750 : ℤ) * (T + 1) - q * localMoment m 750 -
    ((rankKerD (m - k) 749 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 749)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 3000 2
  2097152 * c + n₀ * (gate1LocalCost q T H 3000 0 - c) +
    n₁ * (gate1LocalCost q T H 3000 1 - c) + n₃ * (gate1LocalCost q T H 4000 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 6088244 - q * 26955591292) -
    (((T : ℤ) + 1) * 28264956892664900 - q * 160302432216886857200)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 6076759 - q * 26888067660) -
    (((T : ℤ) - H + 1) * 28194153307442259 - q * 159806107119774451410)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1364205839103324480336 + 4557542368009099 * t + 12646072587708006 * n₀ +
        6321912052843506 * n₁ - 5214186350756516 * n₃
    else
      -1364130558947940335908 + 4557541723872645 * t + 12646070800388794 * n₀ +
        6321911159342794 * n₁ - 5213949102695592 * n₃
  else
    if upper = false then
      -2728411676387781666334 + 9115084729941439 * t + 25292145158554510 * n₀ +
        12643824097257760 * n₁ - 10428372694560778 * n₃
    else
      -2728261116077013377478 + 9115083441668531 * t + 25292141583916086 * n₀ +
        12643822310256336 * n₁ - 10427898198438930 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (6000 * A6430 - 1 + 2000 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_3000_750.1, g1_loc_3000_750.2, g1_loc_3000_749.1, g1_loc_3000_749.2,
      g1_loc_2999_749.1, g1_loc_2999_749.2, g1_loc_2998_749.1, g1_loc_2998_749.2,
      g1_loc_4000_750.1, g1_loc_4000_750.2, g1_loc_3997_749.1, g1_loc_3997_749.2] <;>
    ring

private theorem gate1_endpoint_positive (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ)
    (hp : 0 < q) (hi : H ≤ 106 * q)
    (p0 : 0 < gate1ExactMargin q W WF 0 n₀ n₁ n₃)
    (p1 : 0 < gate1ExactMargin q W WF (106 * q) n₀ n₁ n₃) :
    0 < gate1ExactMargin q W WF H n₀ n₁ n₃ := by
  have eq : (106 * (q : ℤ)) * gate1ExactMargin q W WF H n₀ n₁ n₃ =
      ((106 * (q : ℤ)) - H) * gate1ExactMargin q W WF 0 n₀ n₁ n₃ +
      (H : ℤ) * gate1ExactMargin q W WF (106 * q) n₀ n₁ n₃ := by
    unfold gate1ExactMargin gate1GroupedCost gate1LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 106 * (q : ℤ) * gate1ExactMargin q W WF H n₀ n₁ n₃ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ) := Int.natCast_nonneg H
  have h2 : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate1Pass (q : ℕ) (t n₀ n₁ n₃ : ℤ) : Prop :=
  0 < gate1EncodedMargin q false t n₀ n₁ n₃ ∧
  0 < gate1EncodedMargin q true t n₀ n₁ n₃

/-- Failure supplies the bounds used in this branch. -/
theorem gate1_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 46495)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000 * (t : ℤ) + 2774 * (n₀ : ℤ) + 1387 * (n₁ : ℤ) - 1145 * (n₃ : ℤ) ≤ 299330000 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1065000 ∧
    t + 5242874 ≤ 5600000 ∧
    n₀ + n₁ < 256000 := by
  have hbase : 1000 * (t : ℤ) + 2774 * (n₀ : ℤ) + 1387 * (n₁ : ℤ) - 1145 * (n₃ : ℤ) ≤ 299330000 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,480,023`, ready for `allowance6430`
at cost `1,991,870,732,157,483,970 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 11488 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750079500 * q) ∧
    weightedSupportDegree Q wY ≤ 12590712499 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 45000000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 3000 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 3000 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 3000 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 4000 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 8486 ≤ W) (r : q * 8486 ≤ T + 1) :
    (linearDimension 1048575 W 750 q T 8486 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 6088244 - q * 26955591292) -
        (((T : ℤ) + 1) * 28264956892664900 - q * 160302432216886857200) := by
  have ss := dimension_eq_moments 1048575 W 750 q T 8486 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8481 ≤ W - WF) (r : q * 8481 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 749 q (T - H) 8481 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 6076759 - q * 26888067660) -
        (((T : ℤ) - H + 1) * 28194153307442259 - q * 159806107119774451410) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 749 q (T - H) 8481 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g1_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem charge_gap_identity {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) :
    (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      G_val f.WF f.k Az := by
  have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
      (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
      (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [B6402ResidualGap.charge]
  have hsum : (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      -((Az.filter fun i => f.k i = 0).card : ℤ) + ((Az.filter fun i => f.k i = 1).card : ℤ) +
      3 * ((Az.filter fun i => f.k i = 2).card : ℤ) + 5 * ((Az.filter fun i => 3 ≤ f.k i).card : ℤ) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold G_val
  rw [hsum]
  push_cast
  rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 10000 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 8486 ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 ∧
    1048575 * 8481 ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,480,023` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5600000`, `p < 256000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 46495) (vMin : 10000 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2774 * (count f.k 0 : ℤ) +
        1387 * (count f.k 1 : ℤ) - 1145 * (count f.k 3 : ℤ) ≤ 299330000 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1065000 ∧
      f.WF ≤ 5600000 ∧
      count f.k 0 + count f.k 1 < 256000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 6000 * A6430 - 1 + 2000 * ((count f.k 3 : ℕ) : ℤ) := by
      dsimp only [W, gate1Weight, A6430]
      rw [h3eq]
      omega
    have hWFint : ((f.WF - 5242874 : ℕ) : ℤ) + 5242874 = (f.WF : ℤ) := by omega
    have hp0 : 0 < gate1ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) := by
      have he := gate1_exact_endpoint q hq false (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
      rw [ite_eq_right Bool.false_ne_true, zero_mul, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.1
    have hp1 : 0 < gate1ExactMargin q W f.WF (106 * q) (count f.k 0) (count f.k 1) (count f.k 3) := by
      have he := gate1_exact_endpoint q hq true (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
      rw [ite_eq_left rfl, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.2
    have hpos : 0 < gate1ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) :=
      gate1_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
        (by rcases hq with rfl | rfl <;> decide) height hp0 hp1
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    obtain ⟨hsr, hcr, hWle⟩ := gate1_rooms_aux f.WF (three f).card vMin wfHi
    have hrt : q * 8486 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8481 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 750 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 749 q (T - H)) := by
      have hd : gate1Depth f i ≤ 4000 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (750 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (749 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 750 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 749 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 750 q T 8486 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 749 q (T - H) 8481 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 750 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 749 q (T - H) 8481) <
        Fintype.card (TotalSlots wY W 750 q T 8486) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 749 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 749 q (T - H) 8481 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 750 q T 8486 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 749 q (T - H) 8481 2 : ℤ) + _ <
          (linearDimension 1048575 W 750 q T 8486 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 750) (q := q) (T := T) (H := H) (J := 8486)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 3000 0 1000 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 750 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 12590712499 := by
      have : W + 750 * (f.WF - (wY - 1)) ≤ 12590712499 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (3000 * 1480023 + 1000 * (three f).card) - 1 + 750 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750079500 * q := by
      intro j a
      have := zcap j a
      have : T + 750 * H ≤ 750079500 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 45000000 := by
      intro z hz
      have hsite (i : I) :
          (6000 : ℤ) + (if i ∈ three f then (2000 : ℤ) else 0) +
            (750 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 750 ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
          simpa using ord i
        have hk := kcap i
        unfold resultantOrder gate1Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hi : i ∈ three f <;> simp only [hi, ite_true, ite_false, add_zero] at o ⊢ <;>
          interval_cases h : f.k i <;> simp at o ⊢ <;> omega
      have hsumL := Finset.sum_le_sum (fun i (_ : i ∈ Az z) => hsite i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gap z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) ≤
          (6000 * A6430 - 1 + 2000 * ((three f).card : ℤ)) + 750 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap hpass
    have hpart : count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 = 2097152 := by
      have hp : ∀ i : I,
          (if f.k i = 0 then 1 else 0) + (if f.k i = 1 then 1 else 0) +
          (if f.k i = 2 then 1 else 0) + (if f.k i = 3 then 1 else 0) = 1 := by
        intro i; have := kcap i; interval_cases f.k i <;> decide
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ Finset.univ) => hp i)
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, BinaryLargeGap.index_card] at hs
      exact hs
    refine ⟨hb1, ?_, hb3, by omega, hb5⟩
    change 7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * 1048575
    omega


end High36

namespace Derivative36

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 92, 3048115107, 220, 1217, 430231, 1122337139, 3225806452 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 3000 9718 10478043151 18720000 q (750033072 * q)
      (841869496319460938 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 312 8469 313 =
      ![49141, 10221328, 0, 10717823896936, 2510650247857258, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 312 8469 8469 =
      ![2597891, 11200510242, 0, 11744574624925654, 66334959092652269494, 0, 0, 0] := by
  apply extendPairReceipt 1048575 312 8469 313 4078 0 312 0 313 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 312 8469 =
      (2597891, 11200510242, 11744574624925654, 66334959092652269494) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 311 8464 312 =
      ![48828, 10123672, 0, 10615424305564, 2478701575349194, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 311 8464 8464 =
      ![2588176, 11151515060, 0, 11693199504742868, 66005641733530503326, 0, 0, 0] := by
  apply extendPairReceipt 1048575 311 8464 312 4076 0 311 0 312 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 311 8464 =
      (2588176, 11151515060, 11693199504742868, 66005641733530503326) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_3000_312 :
    rankKerD 3000 312 = 2672015336 ∧ localMoment 3000 312 = 5625538151290 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3000_311 :
    rankKerD 3000 311 = 2663899820 ∧ localMoment 3000 311 = 5607532203970 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2999_311 :
    rankKerD 2999 311 = 2662079336 ∧ localMoment 2999 311 = 5601927024454 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_2998_311 :
    rankKerD 2998 311 = 2660259475 ∧ localMoment 2998 311 = 5596325581692 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_4000_312 :
    rankKerD 4000 312 = 4810999836 ∧ localMoment 4000 312 = 13333920104290 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_3997_311 :
    rankKerD 3997 311 = 4788866737 ∧ localMoment 3997 311 = 13261365456438 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (3000 * A6430 + 1000 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + if i ∈ three f then 1000 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 312 : ℤ) * (T + 1) - q * localMoment m 312 -
    ((rankKerD (m - k) 311 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 311)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 3000 2
  2097152 * c + n₀ * (gate1LocalCost q T H 3000 0 - c) +
    n₁ * (gate1LocalCost q T H 3000 1 - c) + n₃ * (gate1LocalCost q T H 4000 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 2597891 - q * 11200510242) -
    (((T : ℤ) + 1) * 11744574624925654 - q * 66334959092652269494)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 2588176 - q * 11151515060) -
    (((T : ℤ) - H + 1) * 11693199504742868 - q * 66005641733530503326)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -632108901202331606302 + 1941120851073116 * t + 5460495094036134 * n₀ +
        2729780300754198 * n₁ - 993368307531968 * n₃
    else
      -632096323866836427398 + 1941120576726460 * t + 5460494322282994 * n₀ +
        2729779914943666 * n₁ - 993270878959512 * n₃
  else
    if upper = false then
      -1264217801561906953722 + 3882241699558056 * t + 10920990180791578 * n₀ +
        5459560597868674 * n₁ - 1986736613739460 * n₃
    else
      -1264192646890916595914 + 3882241150864744 * t + 10920988637285298 * n₀ +
        5459559826247610 * n₁ - 1986541756594548 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (6000 * A6430 - 1 + 2000 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_3000_312.1, g1_loc_3000_312.2, g1_loc_3000_311.1, g1_loc_3000_311.2,
      g1_loc_2999_311.1, g1_loc_2999_311.2, g1_loc_2998_311.1, g1_loc_2998_311.2,
      g1_loc_4000_312.1, g1_loc_4000_312.2, g1_loc_3997_311.1, g1_loc_3997_311.2] <;>
    ring

private theorem gate1_endpoint_positive (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ)
    (hp : 0 < q) (hi : H ≤ 106 * q)
    (p0 : 0 < gate1ExactMargin q W WF 0 n₀ n₁ n₃)
    (p1 : 0 < gate1ExactMargin q W WF (106 * q) n₀ n₁ n₃) :
    0 < gate1ExactMargin q W WF H n₀ n₁ n₃ := by
  have eq : (106 * (q : ℤ)) * gate1ExactMargin q W WF H n₀ n₁ n₃ =
      ((106 * (q : ℤ)) - H) * gate1ExactMargin q W WF 0 n₀ n₁ n₃ +
      (H : ℤ) * gate1ExactMargin q W WF (106 * q) n₀ n₁ n₃ := by
    unfold gate1ExactMargin gate1GroupedCost gate1LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 106 * (q : ℤ) * gate1ExactMargin q W WF H n₀ n₁ n₃ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ) := Int.natCast_nonneg H
  have h2 : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate1Pass (q : ℕ) (t n₀ n₁ n₃ : ℤ) : Prop :=
  0 < gate1EncodedMargin q false t n₀ n₁ n₃ ∧
  0 < gate1EncodedMargin q true t n₀ n₁ n₃

/-- Failure supplies the bounds used in this branch. -/
theorem gate1_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 46495)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000 * (t : ℤ) + 2813 * (n₀ : ℤ) + 1406 * (n₁ : ℤ) - 512 * (n₃ : ℤ) ≤ 325642000 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2300000 ∧
    3 * t + 4 * (n₀ + n₁) < 1048500 ∧
    t + 5242874 ≤ 5592400 ∧
    n₀ + n₁ < 252000 := by
  have hbase : 1000 * (t : ℤ) + 2813 * (n₀ : ℤ) + 1406 * (n₁ : ℤ) - 512 * (n₃ : ℤ) ≤ 325642000 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,480,023`, ready for `allowance6430`
at cost `1,991,870,732,157,483,970 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 9718 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750033072 * q) ∧
    weightedSupportDegree Q wY ≤ 10478043151 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 18720000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 3000 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 3000 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 3000 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 4000 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 8468 ≤ W) (r : q * 8468 ≤ T + 1) :
    (linearDimension 1048575 W 312 q T 8468 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 2597891 - q * 11200510242) -
        (((T : ℤ) + 1) * 11744574624925654 - q * 66334959092652269494) := by
  have ss := dimension_eq_moments 1048575 W 312 q T 8468 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 8463 ≤ W - WF) (r : q * 8463 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 311 q (T - H) 8463 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 2588176 - q * 11151515060) -
        (((T : ℤ) - H + 1) * 11693199504742868 - q * 66005641733530503326) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 311 q (T - H) 8463 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g1_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem charge_gap_identity {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) :
    (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      G_val f.WF f.k Az := by
  have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
      (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
      (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [B6402ResidualGap.charge]
  have hsum : (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      -((Az.filter fun i => f.k i = 0).card : ℤ) + ((Az.filter fun i => f.k i = 1).card : ℤ) +
      3 * ((Az.filter fun i => f.k i = 2).card : ℤ) + 5 * ((Az.filter fun i => 3 ≤ f.k i).card : ℤ) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold G_val
  rw [hsum]
  push_cast
  rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

private theorem gate1_rooms_aux (wf n₃ : ℕ) (hwf : wf ≤ 5872020) :
    1048575 * 8468 ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 ∧
    1048575 * 8463 ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 - wf ∧
    wf ≤ 2 * (3000 * 1480023 + 1000 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,480,023` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 46495)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2813 * (count f.k 0 : ℤ) +
        1406 * (count f.k 1 : ℤ) - 512 * (count f.k 3 : ℤ) ≤ 325642000 ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1048500 ∧
      f.WF ≤ 5592400 ∧
      count f.k 0 + count f.k 1 < 252000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 6000 * A6430 - 1 + 2000 * ((count f.k 3 : ℕ) : ℤ) := by
      dsimp only [W, gate1Weight, A6430]
      rw [h3eq]
      omega
    have hWFint : ((f.WF - 5242874 : ℕ) : ℤ) + 5242874 = (f.WF : ℤ) := by omega
    have hp0 : 0 < gate1ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) := by
      have he := gate1_exact_endpoint q hq false (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
      rw [ite_eq_right Bool.false_ne_true, zero_mul, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.1
    have hp1 : 0 < gate1ExactMargin q W f.WF (106 * q) (count f.k 0) (count f.k 1) (count f.k 3) := by
      have he := gate1_exact_endpoint q hq true (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
      rw [ite_eq_left rfl, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.2
    have hpos : 0 < gate1ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) :=
      gate1_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3)
        (by rcases hq with rfl | rfl <;> decide) height hp0 hp1
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    obtain ⟨hsr, hcr, hWle⟩ := gate1_rooms_aux f.WF (three f).card wfHi
    have hrt : q * 8468 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 8463 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 312 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 311 q (T - H)) := by
      have hd : gate1Depth f i ≤ 4000 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (312 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (311 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 312 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 311 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 312 q T 8468 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 311 q (T - H) 8463 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 312 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 311 q (T - H) 8463) <
        Fintype.card (TotalSlots wY W 312 q T 8468) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 311 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 311 q (T - H) 8463 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 312 q T 8468 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 311 q (T - H) 8463 2 : ℤ) + _ <
          (linearDimension 1048575 W 312 q T 8468 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 312) (q := q) (T := T) (H := H) (J := 8468)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 3000 0 1000 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 312 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 10478043151 := by
      have : W + 312 * (f.WF - (wY - 1)) ≤ 10478043151 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (3000 * 1480023 + 1000 * (three f).card) - 1 + 312 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750033072 * q := by
      intro j a
      have := zcap j a
      have : T + 312 * H ≤ 750033072 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3000 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 18720000 := by
      intro z hz
      have hsite (i : I) :
          (6000 : ℤ) + (if i ∈ three f then (2000 : ℤ) else 0) +
            (312 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 312 ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
          simpa using ord i
        have hk := kcap i
        unfold resultantOrder gate1Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hi : i ∈ three f <;> simp only [hi, ite_true, ite_false, add_zero] at o ⊢ <;>
          interval_cases h : f.k i <;> simp at o ⊢ <;> omega
      have hsumL := Finset.sum_le_sum (fun i (_ : i ∈ Az z) => hsite i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gap z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) ≤
          (6000 * A6430 - 1 + 2000 * ((three f).card : ℤ)) + 312 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap hpass
    exact ⟨hb1, hb3, by omega, hb5⟩

end Derivative36

/-! ### Part 5: Gate 2 (`t + 2 * p ≤ 440399` Plane Gate Without Tangent) -/

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  8000 * A6430 + 144 * (regular f).card + 640 * 245769 + 2848 * (three f).card -
    640 * (f.WF - 5242874) - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 5280
  else if f.k i = 1 then 4640
  else if f.k i = 2 then (if i ∈ regular f then 4072 else 4000)
  else 4784

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 72 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1892 : ℤ) * (T + 1) - q * localMoment m 1892 -
    ((rankKerD (m - k) 1891 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1891)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 5280 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 4640 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 4000 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 4072 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 4784 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 19902003 - q * 123177165452) -
    (((T : ℤ) + 1) * 129160478006351594 - q * 994833559744734477779)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 19882975 - q * 123004896910) -
    (((T : ℤ) - H + 1) * 128979841546966247 - q * 993007485921650853791)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 4072 1892 72 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -2179070339929002002310 + 5778778504675025 * t + 25836667794437606 * n₀ +
        9898256564713150 * n₁ - 812247475014296 * n₃ + 11322658752 * nₑ
    else
      -2178348593229155832658 + 5777427536055675 * t + 25832438522239474 * n₀ +
        9896334031221266 * n₁ - 808650172231672 * n₃ + 66002954640 * nₑ
  else
    if upper = false then
      -4358140676952867736304 + 11557557001644995 * t + 51673335554426162 * n₀ +
        19796513116228598 * n₁ - 1624494948945784 * n₃ + 22645317504 * nₑ
    else
      -4356697183553175397000 + 11554855064406295 * t + 51664877010029898 * n₀ +
        19792668049244830 * n₁ - 1617300343380536 * n₃ + 132005909280 * nₑ

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (8000 * A6430 - 1 + 144 * (nᵣ : ℤ) + 640 * (245769 - t) + 2848 * (n₃ : ℤ))
      (t + 5242874) ((if upper then 106 else 0) * q) n₀ n₁ n₃ nᵣ nₑ =
    gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ := by
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows, A6430,
      g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
      g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
      g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
      g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
      g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, part] <;>
    ring

private theorem gate2_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (hp : 0 < q) (hi : H ≤ 106 * q)
    (p0 : 0 < gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
    (p1 : 0 < gate2ExactMargin q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ) :
    0 < gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ := by
  have eq : (106 * (q : ℤ)) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ =
      ((106 * (q : ℤ)) - H) * gate2ExactMargin q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
      (H : ℤ) * gate2ExactMargin q W WF (106 * q) n₀ n₁ n₃ nᵣ nₑ := by
    unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 106 * (q : ℤ) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ) := Int.natCast_nonneg H
  have h2 : 0 ≤ 106 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ) ∨ 0 < 106 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate2Pass (q : ℕ) (t n₀ n₁ n₃ nₑ : ℤ) : Prop :=
  0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ∧
  0 < gate2EncodedMargin q true t n₀ n₁ n₃ nₑ

/-- Failure of Gate 2 implies `t + 2 p ≤ 440399`. -/
theorem gate2_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ nₑ : ℕ) (h3 : n₃ ≤ t) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    t + 2 * (n₀ + n₁) ≤ 440399 := by
  have result : t + 2 * (n₀ + n₁) ≤ 440399 := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

/-- Polynomial certificate produced by Gate 2 at `A = 1,480,023`, ready for `allowance6430`
at cost `3,310,443,488,102,100,923 * q`. -/
def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 19029 ∧
    E.card ≤ 2097152 * (106 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750200552 * q) ∧
    weightedSupportDegree Q wY ≤ 20503116071 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (4960 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 75120000)

private theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 11461 ≤ W) (r : q * 11461 ≤ T + 1) :
    (linearDimension 1048575 W 1892 q T 11461 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 19902003 - q * 123177165452) -
        (((T : ℤ) + 1) * 129160478006351594 - q * 994833559744734477779) := by
  have ss := dimension_eq_moments 1048575 W 1892 q T 11461 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 11456 ≤ W - WF) (r : q * 11456 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1891 q (T - H) 11456 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 19882975 - q * 123004896910) -
        (((T : ℤ) - H + 1) * 128979841546966247 - q * 993007485921650853791) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1891 q (T - H) 11456 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

private theorem generic_regular_capture_cleared_6430
    {K' : Type} [Field K'] [CharP K' 2]
    {I' R' : Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
    {w W WF s q T H J : ℕ} (hw : 1 < w) (hs : 1 ≤ s) (hH : H ≤ T)
    (x : I' ↪ K') (y : I' → K'[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (k m b : I' → ℕ) (reg : R' → I') (br : R' → ℕ)
    (R₀ : Finset I') (extra : ℕ)
    (cover : ∀ i ∈ R₀, ∃ r, reg r = i ∧ br r = extra)
    (marks : ∀ i, b i ≠ 0 → ∃ r, reg r = i ∧ br r = b i)
    (fc : KerDIdx w WF 1 → K'[X]) (F : ContactPoly (Polynomial K'))
    (heq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1) (height : mixed q F ≤ H)
    (hirr : Irreducible F) (slope : F.natDegree = 1) (inv : contactDeriv F = 0)
    (fweight : wdeg w F ≤ WF) (hwf : w - 1 ≤ WF)
    (hirrK : Irreducible (liftCRat F)) (total : totalDegree F = 5)
    (quartic : (F.coeff 1).natDegree = 4) (fdeg : ∀ j, (F.coeff j).natDegree ≤ 5)
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i, ∃ a b, a + b = k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (kreg : ∀ r, k (reg r) = 2) (regF : ∀ r, evalXAt (F.coeff 1) (x (reg r)) ≠ 0)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
      Fintype.card (TotalSlots w W s q T J) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H)))) :
    ∃ (Q : BiPoly (Polynomial K')) (E : Finset K'), Q ≠ 0 ∧ Q.natDegree ≤ J + 4 * s ∧
      E.card ≤ Fintype.card R' * H ∧ (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q w + 2 * extra * R₀.card ≤ W + s * (WF - (w - 1)) ∧
      (∀ i, resultantOrder (m i) (k i) s ≤ lineOrd Q (x i) (y i) + (if i ∈ R₀ then 2 * extra else 0)) ∧
      ∀ z ∉ E, ∀ (P : K'[X]) (Az : Finset I'), P.natDegree ≤ w → evalContact (evalZContact F z) P = 0 →
        (∀ i, i ∈ Az ↔ P.eval (x i) = (y i).eval z) →
        W < (∑ i, if i ∈ Az then 2 * m i else 2 * b i) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  let JB := W / (w - 1)
  have exRows : Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) = 0 := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.sum_empty]
  have exCols : Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) = 0 := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.sum_empty]
  have hae :
      (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
        Fintype.card (TotalSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 5)) <
      Fintype.card (TotalSlots w W s q T J) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim) := by
    rw [exRows, exCols, add_zero, add_zero]
    exact surplus
  obtain ⟨u, v, n, td, pr, re, _⟩ := interpolate hw hs hH (le_refl JB) x y hy k m reg
    (Empty.elim : Empty → I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
    Empty.elim Empty.elim Empty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) hae
  have deg := B6407MixedTotal.resultant_ordinate_cap F (source q T u) s J (fdeg 0) quartic.le td
  exact cleared_from_solution hw hs x y reg (Empty.elim : Empty → I')
    R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi => Or.inl (marks i hi))
    fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
    u v n deg pr re Empty.elim (fun x => x.elim) (fun x => x.elim)

private theorem gate2_local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
    (∑ i : I, gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
      gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card := by
  dsimp only
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      gate2LocalCost q T H (gate2Depth f i) (f.k i) =
      (if i ∈ s0 then gate2LocalCost q T H 5280 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 4640 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 4000 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 4072 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 4784 3 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    interval_cases hki : f.k i
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth]
    · by_cases hr : i ∈ regular f <;> simp [s0, s1, s2e, s2r, s3, hki, hr, gate2Depth]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem gate2_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5592400)
    (Az : Finset I) (many : A6430 ≤ Az.card) (forced : three f ⊆ Az)
    (gapLo : 0 ≤ G_val f.WF f.k Az) :
    gate2Weight f < ∑ i : I, if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (144 : ℤ) else 0) +
        (if i ∈ three f then (1568 : ℤ) else 0) +
        (if i ∈ Az then (8000 : ℤ) + (if f.k i = 0 then 2560 else 0) + (if f.k i = 1 then 1280 else 0) else 0) := by
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hA : i ∈ Az
    · interval_cases hki : f.k i
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth]
      · by_cases hr : i ∈ regular f <;> simp [hA, hr, three, hki, gate2Depth]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth]
    · have n3 : i ∉ three f := fun h3 => hA (forced h3)
      by_cases hr : i ∈ regular f <;> simp [hA, hr, n3, gate2Miss]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * gate2Depth f i else 2 * gate2Miss f i : ℕ) : ℤ) =
      144 * ((regular f).card : ℤ) + 1568 * ((three f).card : ℤ) + 8000 * (Az.card : ℤ) +
      2560 * ((Az.filter fun i => f.k i = 0).card : ℤ) +
      1280 * ((Az.filter fun i => f.k i = 1).card : ℤ) := by
    rw [Nat.cast_sum]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have ha3 : (Az.filter fun i => 3 ≤ f.k i).card = (three f).card := by
    have heq : (Az.filter fun i => 3 ≤ f.k i) = three f := by
      ext i
      simp only [Finset.mem_filter, three, Finset.mem_univ, true_and]
      have hk := kcap i
      constructor
      · intro h; omega
      · intro h; exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), by omega⟩
    rw [heq]
  have hapart : (Az.filter fun i => f.k i = 0).card + (Az.filter fun i => f.k i = 1).card +
      (Az.filter fun i => f.k i = 2).card + (Az.filter fun i => 3 ≤ f.k i).card = Az.card := by
    have hp : ∀ i ∈ Az,
        (if f.k i = 0 then 1 else 0) + (if f.k i = 1 then 1 else 0) +
        (if f.k i = 2 then 1 else 0) + (if 3 ≤ f.k i then 1 else 0) = 1 := by
      intro i _; have := kcap i; interval_cases f.k i <;> decide
    have hs := Finset.sum_congr (s₁ := Az) rfl hp
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one] at hs
    exact hs
  have hG : G_val f.WF f.k Az =
      (f.WF : ℤ) - 1048574 + ((Az.filter fun i => f.k i = 0).card : ℤ) -
        ((Az.filter fun i => f.k i = 1).card : ℤ) - 3 * ((Az.filter fun i => f.k i = 2).card : ℤ) -
        5 * ((three f).card : ℤ) := by
    unfold G_val
    rw [ha3, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
    push_cast
    ring
  have hW : (gate2Weight f : ℤ) =
      8000 * A6430 - 1 + 144 * ((regular f).card : ℤ) +
        640 * (245769 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * ((three f).card : ℤ) := by
    unfold gate2Weight A6430
    omega
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  rw [hG] at gapLo
  change (A6430 : ℕ) ≤ Az.card at many
  have hA : (1480023 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  have hpartZ : ((Az.filter fun i => f.k i = 0).card : ℤ) +
      ((Az.filter fun i => f.k i = 1).card : ℤ) + ((Az.filter fun i => f.k i = 2).card : ℤ) +
      ((three f).card : ℤ) = (Az.card : ℤ) := by
    rw [← ha3]; exact_mod_cast hapart
  have hA6430 : (A6430 : ℤ) = 1480023 := rfl
  rw [hA6430]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ]
  linarith only [gapLo, hA, hpartZ]

private theorem gate2_rooms_aux (wf nr n₃ : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5592400)
    (hnr : 2097152 - 252000 - 139487 ≤ nr) :
    let W := 8000 * 1480023 + 144 * nr + 640 * 245769 + 2848 * n₃ - 640 * (wf - 5242874) - 1
    1048575 * 11461 ≤ W ∧ 1048575 * 11456 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

private theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5592400)
    (hn₃ : n₃ ≤ 46495)
    (hwt : Wq + 144 * nr ≤
      (8000 * 1480023 + 144 * nr + 640 * 245769 + 2848 * n₃ - 640 * (wf - 5242874) - 1) +
        1892 * (wf - 1048574)) :
    Wq ≤ 20503116071 := by
  omega

/-- Gate 2 dichotomy at `A = 1,480,023` (ZERO tangent assumptions):
either Gate 2 produces a priced `(Q, E)` certificate (`2.4024e18 * q`) or
`t + 2 p ≤ 440399`. -/
theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5592400)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 252000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 139487)
    (vCap : (three f).card ≤ 46495)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      ((f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 440399) := by
  let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  have h3eq : (three f).card = count f.k 3 := rfl
  have hpart : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exc2.card = 2097152 := by
    have hp : ∀ i : I,
        (if f.k i = 0 then 1 else 0) + (if f.k i = 1 then 1 else 0) +
        (if f.k i = 3 then 1 else 0) + (if i ∈ regular f then 1 else 0) +
        (if f.k i = 2 ∧ i ∉ regular f then 1 else 0) = 1 := by
      intro i
      have hk := kcap i
      have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
      interval_cases hki : f.k i
      · simp [notreg (by decide)]
      · simp [notreg (by decide)]
      · by_cases hr : i ∈ regular f <;> simp [hr]
      · simp [notreg (by decide)]
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ Finset.univ) => hp i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, BinaryLargeGap.index_card] at hs
    have hreg : (Finset.univ.filter fun i : I => i ∈ regular f) = regular f := by ext i; simp
    rw [hreg] at hs
    exact hs
  by_cases hpass : Gate2Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate2Weight f
    have hWint : (W : ℤ) =
        8000 * A6430 - 1 + 144 * ((regular f).card : ℤ) +
        640 * (245769 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * (count f.k 3 : ℤ) := by
      dsimp only [W, gate2Weight, A6430]
      rw [h3eq]
      omega
    have hWFint : ((f.WF - 5242874 : ℕ) : ℤ) + 5242874 = (f.WF : ℤ) := by omega
    have hp0 : 0 < gate2ExactMargin q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card := by
      have he := gate2_exact_endpoint q hq false (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
      rw [ite_eq_right Bool.false_ne_true, zero_mul, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.1
    have hp1 : 0 < gate2ExactMargin q W f.WF (106 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card := by
      have he := gate2_exact_endpoint q hq true (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
      rw [ite_eq_left rfl, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.2
    have hpos : 0 < gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card :=
      gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
        (by rcases hq with rfl | rfl <;> decide) height hp0 hp1
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 139487 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 252000 - 139487 ≤ (regular f).card := by omega
    obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux f.WF (regular f).card (three f).card wfLo wfHi hRegLo
    have hrt : q * 11461 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 11456 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f i) 1892 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f i - f.k i) 1891 q (T - H)) := by
      have hd : gate2Depth f i ≤ 5280 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (1892 + 2 * gate2Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1891 + 2 * (gate2Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f i) 1892 q T hr1
      have b := seeds_exact (gate2Depth f i - f.k i) 1891 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1892 q T 11461 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1891 q (T - H) 11456 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 4072 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 72 11461 (T + 1892 * H))) =
          (regular f).card * (feeRows 4072 1892 72 11461 * (T + 1892 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 72 11461 (T + 1892 * H)) =
            feeRows 4072 1892 72 11461 * (T + 1892 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 4072 1892 72 11461 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 1892 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 72 11461 (T + 1892 * H))) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1891 q (T - H) 11456) <
        Fintype.card (TotalSlots wY W 1892 q T 11461) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 1891 q (T - H)) := by
      rw [f.fw, hTestsSum]
      have hlin : (linearDimension wY (W - f.WF) 1891 q (T - H) 11456 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 4072 1892 72 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1)) <
          (linearDimension wY W 1892 q T 11461 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1891 q (T - H) 11456 2 : ℤ) + _ <
          (linearDimension 1048575 W 1892 q T 11461 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 4072 1892 72 11461 * (T + 1892 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 4072 1892 72 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1) := by
        push_cast; ring
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := W) (WF := f.WF) (s := 1892) (q := q) (T := T) (H := H) (J := 11461)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 72) (regular f) 72
      (fun i hi => ⟨⟨i, hi⟩, rfl, rfl⟩)
      (fun i hi => by
        by_cases hr : i ∈ regular f
        · exact ⟨⟨i, hr⟩, rfl, by simp [gate2Miss, hr]⟩
        · exact (hi (by simp [gate2Miss, hr])).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => (Finset.mem_filter.mp r.property).2.1)
      (fun r => (Finset.mem_filter.mp r.property).2.2) hsurp
    have hEcard : E.card ≤ 2097152 * (106 * q) := by
      have hRle : Fintype.card R ≤ 2097152 := by
        rw [hRcard]; exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
      exact exc.trans (Nat.mul_le_mul hRle height)
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750200552 * q := by
      intro j a
      have : T + 1892 * H ≤ 750200552 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 20503116071 := by
      have h1 : weightedSupportDegree Q wY + 144 * (regular f).card ≤
          W + 1892 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap h1
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (4960 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 75120000 := by
      intro z hz
      have hsite (i : I) :
          (9920 : ℤ) + 1252 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (2848 : ℤ) else 0) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o := ord i
        have hk := kcap i
        have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
        unfold resultantOrder gate2Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        interval_cases h : f.k i
        · have nr := notreg (by decide); simp [h, nr, three] at o ⊢; omega
        · have nr := notreg (by decide); simp [h, nr, three] at o ⊢; omega
        · by_cases hr : i ∈ regular f <;> simp [h, hr, three] at o ⊢ <;> omega
        · have nr := notreg (by decide); simp [h, nr, three] at o ⊢; omega
      have hsumL := Finset.sum_le_sum (fun i (_ : i ∈ Az z) => hsite i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gapHi z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) + 144 * ((regular f).card : ℤ) ≤
          (8000 * A6430 - 1 + 144 * ((regular f).card : ℤ) +
            640 * (245769 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * ((three f).card : ℤ)) +
          1892 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr wt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        linarith only [this]
      push_cast at hsumL ⊢
      change _ ≤ (75120000 : ℤ)
      dsimp only [A6430] at hintW ⊢
      omega
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 hpass

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
