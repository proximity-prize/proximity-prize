import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407

/-!
# `64.37` Upstream `StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`, and Plane Gates

Two plain `TotalSlots` payers at `A = 1,479,943`, `H ∈ [0, 106 * q]`, `0 ≤ G ≤ 60000`,
requiring ZERO tangent assumptions:

1. **Gate 1 (`base = 3000`, `s = 750`, three depth `4000`, `J = 8468`, `T = 750000000 * q`):**
   - Pays at `1,992,236,801,550,736,610 * q` (`W ≤ 12592712499`, `B = 11470`, `D = 45000000`,
     `Hseed = 750079500 * q`).
   - Failure implies `t + a linear bound depending on the size of the third-order set`, hence:
     - `7 t + 8 p - 8 v ≤ 2097100 < 2097163` (`StrongFourth`),
     - `3 t + 4 p < 1047000` (`HighWeight` / `DerivativeGate`),
     - `WF ≤ 5592400` and `p < 252000`.
2. **Gate 2 (`s = 1892`, `J = 11461`, `rD = 73`, depths `(5280, 4640, 4073, 4000, 4784)`,
   `T = 750000000 * q`):**
   - Pays at `3,311,054,104,830,343,351 * q` (`base = 4960`, `B = 19029`, `W ≤ 20505853991`,
     `D = 75120000`, `Hseed = 750200552 * q`).
   - Failure implies `t + 2 p ≤ 442799`.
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

/-! ### Part 1: Self-Contained `64.37` P64 Allowance Checker (`A = 1479943`) -/

def A6430 : ℕ := 1479943

/-- All 22+ `hybrid_p64_card_le` side conditions specialized to `A = 1,479,943`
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

def gate2Witness (q : ℕ) : CapWitness :=
  ⟨true, 354, 5965291669, 220, 339, 431029, 4413198099, 5965369892 * q, 0, 0⟩

theorem gate2_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 4960 19029 20505853991 75120000 q (750200552 * q)
      (3311054104830343351 * q) (gate2Witness q) = true := by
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
    rankKerD 4073 1892 = 25237961557 ∧ localMoment 4073 1892 = 85789359125159 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 4071 1891 = 25200050622 ∧ localMoment 4071 1891 = 85617722049651 :=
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

namespace Interval0

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 480, 6967272765, 220, 257, 431111, 6016486193, 6967364127 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5300 21802 23950132803 102600000 q (750181260 * q)
      (4513823163671509248 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 1710 14961 1711 =
      ![1464616, 1669662240, 0, 1750765248476880, 2245794122483717820, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 1710 14961 14961 =
      ![24128741, 190586479490, 0, 199844197524233130, 2001141037053652365945, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1710 14961 1711 6625 0 1710 0 1711 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 1710 14961 =
      (24128741, 190586479490, 199844197524233130, 2001141037053652365945) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 1709 14956 1710 =
      ![1462905, 1666736430, 0, 1747697318719035, 2240547962597802870, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 1709 14956 14956 =
      ![24106942, 190348178044, 0, 199594320615448822, 1997967100598383525819, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1709 14956 1710 6623 0 1709 0 1710 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 1709 14956 =
      (24106942, 190348178044, 199594320615448822, 1997967100598383525819) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5300_1710 :
    rankKerD 5300 1710 = 41136982365 ∧ localMoment 5300 1710 = 170133001247205 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5300_1709 :
    rankKerD 5300 1709 = 41116488870 ∧ localMoment 5300 1709 = 170032908947385 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5299_1709 :
    rankKerD 5299 1709 = 41099829365 ∧ localMoment 5299 1709 = 169936885896890 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5298_1709 :
    rankKerD 5298 1709 = 41083173279 ∧ localMoment 5298 1709 = 169840899080957 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6626_1710 :
    rankKerD 6626 1710 = 66249073356 ∧ localMoment 6626 1710 = 332096576816585 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6623_1709 :
    rankKerD 6623 1709 = 66151463079 ∧ localMoment 6623 1709 = 331451672950182 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5300 * A6430 + 1326 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5300 + if i ∈ three f then 1326 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1710 : ℤ) * (T + 1) - q * localMoment m 1710 -
    ((rankKerD (m - k) 1709 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1709)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5300 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5300 0 - c) +
    n₁ * (gate1LocalCost q T H 5300 1 - c) + n₃ * (gate1LocalCost q T H 6626 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 24128741 - q * 190586479490) -
    (((T : ℤ) + 1) * 199844197524233130 - q * 2001141037053652365945)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 24106942 - q * 190348178044) -
    (((T : ℤ) - H + 1) * 199594320615448822 - q * 1997967100598383525819)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -5407385002310705977580 + 18080016175928898 * t + 49973002546898326 * n₀ +
        24983937059680306 * n₁ - 22343501901825916 * n₃
    else
      -5406734256394814812404 + 18080013620593046 * t + 49972995483993034 * n₀ +
        24983933528590074 * n₁ - 22342039628584012 * n₃
  else
    if upper = false then
      -10814769997412014893274 + 36160032327750854 * t + 99946005027165470 * n₀ +
        49967874086048440 * n₁ - 44687003773860398 * n₃
    else
      -10813468505580232562922 + 36160027217079150 * t + 99945990901354886 * n₀ +
        49967867023867976 * n₁ - 44684079227376590 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10600 * A6430 - 1 + 2652 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5300_1710.1, g1_loc_5300_1710.2, g1_loc_5300_1709.1, g1_loc_5300_1709.2,
      g1_loc_5299_1709.1, g1_loc_5299_1709.2, g1_loc_5298_1709.1, g1_loc_5298_1709.2,
      g1_loc_6626_1710.1, g1_loc_6626_1710.2, g1_loc_6623_1709.1, g1_loc_6623_1709.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 5522) (vMin : 0 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2763991 * (n₀ : ℤ) + 1381853 * (n₁ : ℤ) - 1235813 * (n₃ : ℤ) ≤ 299080761306 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1150000 ∧
    t + 5242874 ≤ 5650000 ∧
    n₀ + n₁ < 280000 := by
  have hbase : 1000000 * (t : ℤ) + 2763991 * (n₀ : ℤ) + 1381853 * (n₁ : ℤ) - 1235813 * (n₃ : ℤ) ≤ 299080761306 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 21802 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750181260 * q) ∧
    weightedSupportDegree Q wY ≤ 23950132803 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 102600000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5300 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5300 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5300 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 6626 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 14960 ≤ W) (r : q * 14960 ≤ T + 1) :
    (linearDimension 1048575 W 1710 q T 14960 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 24128741 - q * 190586479490) -
        (((T : ℤ) + 1) * 199844197524233130 - q * 2001141037053652365945) := by
  have ss := dimension_eq_moments 1048575 W 1710 q T 14960 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14955 ≤ W - WF) (r : q * 14955 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1709 q (T - H) 14955 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 24106942 - q * 190348178044) -
        (((T : ℤ) - H + 1) * 199594320615448822 - q * 1997967100598383525819) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1709 q (T - H) 14955 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 0 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 14960 ≤ 2 * (5300 * 1479943 + 1326 * n₃) - 1 ∧
    1048575 * 14955 ≤ 2 * (5300 * 1479943 + 1326 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5300 * 1479943 + 1326 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5650000`, `p < 280000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 5522) (vMin : 0 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2763991 * (count f.k 0 : ℤ) +
        1381853 * (count f.k 1 : ℤ) - 1235813 * (count f.k 3 : ℤ) ≤ 299080761306 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1150000 ∧
      f.WF ≤ 5650000 ∧
      count f.k 0 + count f.k 1 < 280000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10600 * A6430 - 1 + 2652 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 14960 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14955 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 1710 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 1709 q (T - H)) := by
      have hd : gate1Depth f i ≤ 6626 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (1710 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1709 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 1710 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 1709 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1710 q T 14960 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1709 q (T - H) 14955 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 1710 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1709 q (T - H) 14955) <
        Fintype.card (TotalSlots wY W 1710 q T 14960) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 1709 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 1709 q (T - H) 14955 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 1710 q T 14960 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1709 q (T - H) 14955 2 : ℤ) + _ <
          (linearDimension 1048575 W 1710 q T 14960 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1710) (q := q) (T := T) (H := H) (J := 14960)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5300 0 1326 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 1710 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 23950132803 := by
      have : W + 1710 * (f.WF - (wY - 1)) ≤ 23950132803 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5300 * 1479943 + 1326 * (three f).card) - 1 + 1710 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750181260 * q := by
      intro j a
      have := zcap j a
      have : T + 1710 * H ≤ 750181260 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 102600000 := by
      intro z hz
      have hsite (i : I) :
          (10600 : ℤ) + (if i ∈ three f then (2652 : ℤ) else 0) +
            (1710 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 1710 ≤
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
          (10600 * A6430 - 1 + 2652 * ((three f).card : ℤ)) + 1710 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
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


end Interval0

namespace Interval1

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 462, 6878734821, 220, 266, 431102, 5785444505, 6878825022 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5300 21554 23645792703 98640000 q (750174264 * q)
      (4340448378000419132 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 1644 14977 1645 =
      ![1353835, 1483803160, 0, 1555878156595420, 1918786736621301715, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 1644 14977 14977 =
      ![23278309, 183687147670, 0, 192609732109730494, 1930188276970573875115, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1644 14977 1645 6666 0 1644 0 1645 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 1644 14977 =
      (23278309, 183687147670, 192609732109730494, 1930188276970573875115) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 1643 14972 1644 =
      ![1352190, 1481098780, 0, 1553042412689110, 1914124773639328075, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 1643 14972 14972 =
      ![23256758, 183453300772, 0, 192364526127322374, 1927083681727938080179, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1643 14972 1644 6664 0 1643 0 1644 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 1643 14972 =
      (23256758, 183453300772, 192364526127322374, 1927083681727938080179) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5300_1644 :
    rankKerD 5300 1644 = 39776663240 ∧ localMoment 5300 1644 = 163529973987695 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5300_1643 :
    rankKerD 5300 1643 = 39755930594 ∧ localMoment 5300 1643 = 163429974745851 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5299_1643 :
    rankKerD 5299 1643 = 39739860040 ∧ localMoment 5299 1643 = 163337658986405 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5298_1643 :
    rankKerD 5298 1643 = 39723792773 ∧ localMoment 5298 1643 = 163245378062585 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6815_1644 :
    rankKerD 6815 1644 = 67914109820 ∧ localMoment 6815 1644 = 347321772164725 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6812_1643 :
    rankKerD 6812 1643 = 67814370878 ∧ localMoment 6812 1643 = 346652221198467 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5300 * A6430 + 1515 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5300 + if i ∈ three f then 1515 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1644 : ℤ) * (T + 1) - q * localMoment m 1644 -
    ((rankKerD (m - k) 1643 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1643)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5300 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5300 0 - c) +
    n₁ * (gate1LocalCost q T H 5300 1 - c) + n₃ * (gate1LocalCost q T H 6815 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 23278309 - q * 183687147670) -
    (((T : ℤ) + 1) * 192609732109730494 - q * 1930188276970573875115)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 23256758 - q * 183453300772) -
    (((T : ℤ) - H + 1) * 192364526127322374 - q * 1927083681727938080179)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -5212455618498196414534 + 17442385069955986 * t + 48206362370909110 * n₀ +
        24100715970286894 * n₁ - 21328003674456064 * n₃
    else
      -5211847406770050424734 + 17442382604739638 * t + 48206355557691058 * n₀ +
        24100712564026290 * n₁ - 21326489271479884 * n₃
  else
    if upper = false then
      -10424911230046894672514 + 34884770116655214 * t + 96412724677542578 * n₀ +
        48201431908439254 * n₁ - 42656007320474708 * n₃
    else
      -10423694806590602692914 + 34884765186222518 * t + 96412711051106474 * n₀ +
        48201425095918046 * n₁ - 42652978514522348 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10600 * A6430 - 1 + 3030 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5300_1644.1, g1_loc_5300_1644.2, g1_loc_5300_1643.1, g1_loc_5300_1643.2,
      g1_loc_5299_1643.1, g1_loc_5299_1643.2, g1_loc_5298_1643.1, g1_loc_5298_1643.2,
      g1_loc_6815_1644.1, g1_loc_6815_1644.2, g1_loc_6812_1643.1, g1_loc_6812_1643.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 9456) (vMin : 5523 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2763748 * (n₀ : ℤ) + 1381732 * (n₁ : ℤ) - 1222769 * (n₃ : ℤ) ≤ 298838467194 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1150000 ∧
    t + 5242874 ≤ 5650000 ∧
    n₀ + n₁ < 280000 := by
  have hbase : 1000000 * (t : ℤ) + 2763748 * (n₀ : ℤ) + 1381732 * (n₁ : ℤ) - 1222769 * (n₃ : ℤ) ≤ 298838467194 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 21554 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750174264 * q) ∧
    weightedSupportDegree Q wY ≤ 23645792703 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 98640000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5300 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5300 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5300 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 6815 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 14976 ≤ W) (r : q * 14976 ≤ T + 1) :
    (linearDimension 1048575 W 1644 q T 14976 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 23278309 - q * 183687147670) -
        (((T : ℤ) + 1) * 192609732109730494 - q * 1930188276970573875115) := by
  have ss := dimension_eq_moments 1048575 W 1644 q T 14976 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14971 ≤ W - WF) (r : q * 14971 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1643 q (T - H) 14971 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 23256758 - q * 183453300772) -
        (((T : ℤ) - H + 1) * 192364526127322374 - q * 1927083681727938080179) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1643 q (T - H) 14971 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 5523 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 14976 ≤ 2 * (5300 * 1479943 + 1515 * n₃) - 1 ∧
    1048575 * 14971 ≤ 2 * (5300 * 1479943 + 1515 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5300 * 1479943 + 1515 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5650000`, `p < 280000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 9456) (vMin : 5523 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2763748 * (count f.k 0 : ℤ) +
        1381732 * (count f.k 1 : ℤ) - 1222769 * (count f.k 3 : ℤ) ≤ 298838467194 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1150000 ∧
      f.WF ≤ 5650000 ∧
      count f.k 0 + count f.k 1 < 280000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10600 * A6430 - 1 + 3030 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 14976 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14971 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 1644 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 1643 q (T - H)) := by
      have hd : gate1Depth f i ≤ 6815 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (1644 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1643 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 1644 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 1643 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1644 q T 14976 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1643 q (T - H) 14971 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 1644 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1643 q (T - H) 14971) <
        Fintype.card (TotalSlots wY W 1644 q T 14976) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 1643 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 1643 q (T - H) 14971 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 1644 q T 14976 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1643 q (T - H) 14971 2 : ℤ) + _ <
          (linearDimension 1048575 W 1644 q T 14976 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1644) (q := q) (T := T) (H := H) (J := 14976)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5300 0 1515 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 1644 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 23645792703 := by
      have : W + 1644 * (f.WF - (wY - 1)) ≤ 23645792703 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5300 * 1479943 + 1515 * (three f).card) - 1 + 1644 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750174264 * q := by
      intro j a
      have := zcap j a
      have : T + 1644 * H ≤ 750174264 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 98640000 := by
      intro z hz
      have hsite (i : I) :
          (10600 : ℤ) + (if i ∈ three f then (3030 : ℤ) else 0) +
            (1644 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 1644 ≤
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
          (10600 * A6430 - 1 + 3030 * ((three f).card : ℤ)) + 1644 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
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


end Interval1

namespace Interval2

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 444, 6789586796, 220, 276, 431092, 5554406051, 6789675828 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5300 21302 23339274687 94680000 q (750167268 * q)
      (4167079338329374774 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 1578 14989 1579 =
      ![1247410, 1312275320, 0, 1376018437531340, 1628861825427723725, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 1578 14989 14989 =
      ![22415095, 176654797370, 0, 185235786800096870, 1857251903466176411360, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1578 14989 1579 6705 0 1578 0 1579 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 1578 14989 =
      (22415095, 176654797370, 185235786800096870, 1857251903466176411360) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 1577 14984 1578 =
      ![1245831, 1309783658, 0, 1373405744295521, 1624738995501601343, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 1577 14984 14984 =
      ![22393796, 176425511192, 0, 184995363073374484, 1854218917810789628174, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1577 14984 1578 6703 0 1577 0 1578 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 1577 14984 =
      (22393796, 176425511192, 184995363073374484, 1854218917810789628174) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5300_1578 :
    rankKerD 5300 1578 = 38400418579 ∧ localMoment 5300 1578 = 156932854374226 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5300_1577 :
    rankKerD 5300 1577 = 38379442426 ∧ localMoment 5300 1577 = 156832941033450 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5299_1577 :
    rankKerD 5299 1577 = 38363965179 ∧ localMoment 5299 1577 = 156744332560697 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5298_1577 :
    rankKerD 5298 1577 = 38348491087 ∧ localMoment 5298 1577 = 156655757524634 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6851_1578 :
    rankKerD 6851 1578 = 66219311230 ∧ localMoment 6851 1578 = 338654770526607 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6848_1577 :
    rankKerD 6848 1577 = 66120832312 ∧ localMoment 6848 1577 = 337995672431034 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5300 * A6430 + 1551 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5300 + if i ∈ three f then 1551 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1578 : ℤ) * (T + 1) - q * localMoment m 1578 -
    ((rankKerD (m - k) 1577 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1577)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5300 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5300 0 - c) +
    n₁ * (gate1LocalCost q T H 5300 1 - c) + n₃ * (gate1LocalCost q T H 6851 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 22415095 - q * 176654797370) -
    (((T : ℤ) + 1) * 185235786800096870 - q * 1857251903466176411360)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 22393796 - q * 176425511192) -
    (((T : ℤ) - H + 1) * 184995363073374484 - q * 1854218917810789628174)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -5017633598069119647708 + 16795170596882604 * t + 46426654194885046 * n₀ +
        23210960880876058 * n₁ - 20274962770265548 * n₃
    else
      -5017067309938542863948 + 16795168223140228 * t + 46426647633201178 * n₀ +
        23210957600368554 * n₁ - 20273487157754896 * n₃
  else
    if upper = false then
      -10035267189448496727570 + 33590341171371412 * t + 92853308327867414 * n₀ +
        46421921730803932 * n₁ - 40549925513497742 * n₃
    else
      -10034134613187343160050 + 33590336423886660 * t + 92853295204499678 * n₀ +
        46421915169788924 * n₁ - 40546974288476438 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10600 * A6430 - 1 + 3102 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5300_1578.1, g1_loc_5300_1578.2, g1_loc_5300_1577.1, g1_loc_5300_1577.2,
      g1_loc_5299_1577.1, g1_loc_5299_1577.2, g1_loc_5298_1577.1, g1_loc_5298_1577.2,
      g1_loc_6851_1578.1, g1_loc_6851_1578.2, g1_loc_6848_1577.1, g1_loc_6848_1577.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 13050) (vMin : 9457 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2764285 * (n₀ : ℤ) + 1382002 * (n₁ : ℤ) - 1207191 * (n₃ : ℤ) ≤ 298754547870 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1150000 ∧
    t + 5242874 ≤ 5650000 ∧
    n₀ + n₁ < 280000 := by
  have hbase : 1000000 * (t : ℤ) + 2764285 * (n₀ : ℤ) + 1382002 * (n₁ : ℤ) - 1207191 * (n₃ : ℤ) ≤ 298754547870 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 21302 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750167268 * q) ∧
    weightedSupportDegree Q wY ≤ 23339274687 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 94680000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5300 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5300 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5300 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 6851 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 14988 ≤ W) (r : q * 14988 ≤ T + 1) :
    (linearDimension 1048575 W 1578 q T 14988 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 22415095 - q * 176654797370) -
        (((T : ℤ) + 1) * 185235786800096870 - q * 1857251903466176411360) := by
  have ss := dimension_eq_moments 1048575 W 1578 q T 14988 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14983 ≤ W - WF) (r : q * 14983 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1577 q (T - H) 14983 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 22393796 - q * 176425511192) -
        (((T : ℤ) - H + 1) * 184995363073374484 - q * 1854218917810789628174) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1577 q (T - H) 14983 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 9457 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 14988 ≤ 2 * (5300 * 1479943 + 1551 * n₃) - 1 ∧
    1048575 * 14983 ≤ 2 * (5300 * 1479943 + 1551 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5300 * 1479943 + 1551 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5650000`, `p < 280000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 13050) (vMin : 9457 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2764285 * (count f.k 0 : ℤ) +
        1382002 * (count f.k 1 : ℤ) - 1207191 * (count f.k 3 : ℤ) ≤ 298754547870 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1150000 ∧
      f.WF ≤ 5650000 ∧
      count f.k 0 + count f.k 1 < 280000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10600 * A6430 - 1 + 3102 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 14988 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14983 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 1578 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 1577 q (T - H)) := by
      have hd : gate1Depth f i ≤ 6851 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (1578 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1577 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 1578 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 1577 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1578 q T 14988 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1577 q (T - H) 14983 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 1578 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1577 q (T - H) 14983) <
        Fintype.card (TotalSlots wY W 1578 q T 14988) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 1577 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 1577 q (T - H) 14983 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 1578 q T 14988 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1577 q (T - H) 14983 2 : ℤ) + _ <
          (linearDimension 1048575 W 1578 q T 14988 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1578) (q := q) (T := T) (H := H) (J := 14988)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5300 0 1551 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 1578 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 23339274687 := by
      have : W + 1578 * (f.WF - (wY - 1)) ≤ 23339274687 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5300 * 1479943 + 1551 * (three f).card) - 1 + 1578 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750167268 * q := by
      intro j a
      have := zcap j a
      have : T + 1578 * H ≤ 750167268 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 94680000 := by
      intro z hz
      have hsite (i : I) :
          (10600 : ℤ) + (if i ∈ three f then (3102 : ℤ) else 0) +
            (1578 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 1578 ≤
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
          (10600 * A6430 - 1 + 3102 * ((three f).card : ℤ)) + 1578 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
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


end Interval2

namespace Interval3

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 420, 6676493108, 220, 290, 431078, 5260357130, 6676580657 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5300 20978 22950428283 89640000 q (750158364 * q)
      (3946432727241038604 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 1494 15001 1495 =
      ![1118260, 1113786960, 0, 1167888604688520, 1308911153704658790, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 1494 15001 15001 =
      ![21302977, 167587243794, 0, 175727778531460962, 1762723741796351675319, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1494 15001 1495 6753 0 1494 0 1495 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 1494 15001 =
      (21302977, 167587243794, 175727778531460962, 1762723741796351675319) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 1493 14996 1494 =
      ![1116765, 1111553430, 0, 1165546582085535, 1305412171935799200, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 1493 14996 14996 =
      ![21282002, 167363853252, 0, 175493536819629386, 1759783807532152157073, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1493 14996 1494 6751 0 1493 0 1494 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 1493 14996 =
      (21282002, 167363853252, 175493536819629386, 1759783807532152157073) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5300_1494 :
    rankKerD 5300 1494 = 36625348065 ∧ localMoment 5300 1494 = 148544335955295 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5300_1493 :
    rankKerD 5300 1493 = 36604055694 ∧ localMoment 5300 1493 = 148444522045851 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5299_1493 :
    rankKerD 5299 1493 = 36589339865 ∧ localMoment 5299 1493 = 148360631931680 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5298_1493 :
    rankKerD 5298 1493 = 36574627023 ∧ localMoment 5298 1493 = 148276773473735 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6905_1494 :
    rankKerD 6905 1494 = 64111136775 ∧ localMoment 6905 1494 = 328231523274380 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6902_1493 :
    rankKerD 6902 1493 = 64014130713 ∧ localMoment 6902 1493 = 327584406370767 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5300 * A6430 + 1605 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5300 + if i ∈ three f then 1605 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1494 : ℤ) * (T + 1) - q * localMoment m 1494 -
    ((rankKerD (m - k) 1493 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1493)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5300 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5300 0 - c) +
    n₁ * (gate1LocalCost q T H 5300 1 - c) + n₃ * (gate1LocalCost q T H 6905 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 21302977 - q * 167587243794) -
    (((T : ℤ) + 1) * 175727778531460962 - q * 1762723741796351675319)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 21282002 - q * 167363853252) -
    (((T : ℤ) - H + 1) * 175493536819629386 - q * 1759783807532152157073)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -4769735166684585443708 + 15961334157428750 * t + 44142671061713110 * n₀ +
        22069095312509794 * n₁ - 18930175500036004 * n₃
    else
      -4769221176000688015252 + 15961331901536538 * t + 44142664822834858 * n₀ +
        22069092193387290 * n₁ - 18928751260817764 * n₃
  else
    if upper = false then
      -9539470327009950287818 + 31922668293575498 * t + 88285342064568878 * n₀ +
        44138190595593904 * n₁ - 37860350974831718 * n₃
    else
      -9538442345642155430906 + 31922663781791074 * t + 88285329586812374 * n₀ +
        44138184357348896 * n₁ - 37857502496395238 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10600 * A6430 - 1 + 3210 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5300_1494.1, g1_loc_5300_1494.2, g1_loc_5300_1493.1, g1_loc_5300_1493.2,
      g1_loc_5299_1493.1, g1_loc_5299_1493.2, g1_loc_5298_1493.1, g1_loc_5298_1493.2,
      g1_loc_6905_1494.1, g1_loc_6905_1494.2, g1_loc_6902_1493.1, g1_loc_6902_1493.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 17696) (vMin : 13051 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2765600 * (n₀ : ℤ) + 1382659 * (n₁ : ℤ) - 1186003 * (n₃ : ℤ) ≤ 298830606492 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1150000 ∧
    t + 5242874 ≤ 5650000 ∧
    n₀ + n₁ < 280000 := by
  have hbase : 1000000 * (t : ℤ) + 2765600 * (n₀ : ℤ) + 1382659 * (n₁ : ℤ) - 1186003 * (n₃ : ℤ) ≤ 298830606492 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 20978 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750158364 * q) ∧
    weightedSupportDegree Q wY ≤ 22950428283 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 89640000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5300 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5300 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5300 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 6905 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 15000 ≤ W) (r : q * 15000 ≤ T + 1) :
    (linearDimension 1048575 W 1494 q T 15000 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 21302977 - q * 167587243794) -
        (((T : ℤ) + 1) * 175727778531460962 - q * 1762723741796351675319) := by
  have ss := dimension_eq_moments 1048575 W 1494 q T 15000 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14995 ≤ W - WF) (r : q * 14995 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1493 q (T - H) 14995 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 21282002 - q * 167363853252) -
        (((T : ℤ) - H + 1) * 175493536819629386 - q * 1759783807532152157073) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1493 q (T - H) 14995 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 13051 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 15000 ≤ 2 * (5300 * 1479943 + 1605 * n₃) - 1 ∧
    1048575 * 14995 ≤ 2 * (5300 * 1479943 + 1605 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5300 * 1479943 + 1605 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5650000`, `p < 280000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 17696) (vMin : 13051 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2765600 * (count f.k 0 : ℤ) +
        1382659 * (count f.k 1 : ℤ) - 1186003 * (count f.k 3 : ℤ) ≤ 298830606492 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1150000 ∧
      f.WF ≤ 5650000 ∧
      count f.k 0 + count f.k 1 < 280000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10600 * A6430 - 1 + 3210 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 15000 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14995 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 1494 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 1493 q (T - H)) := by
      have hd : gate1Depth f i ≤ 6905 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (1494 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1493 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 1494 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 1493 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1494 q T 15000 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1493 q (T - H) 14995 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 1494 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1493 q (T - H) 14995) <
        Fintype.card (TotalSlots wY W 1494 q T 15000) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 1493 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 1493 q (T - H) 14995 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 1494 q T 15000 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1493 q (T - H) 14995 2 : ℤ) + _ <
          (linearDimension 1048575 W 1494 q T 15000 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1494) (q := q) (T := T) (H := H) (J := 15000)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5300 0 1605 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 1494 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 22950428283 := by
      have : W + 1494 * (f.WF - (wY - 1)) ≤ 22950428283 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5300 * 1479943 + 1605 * (three f).card) - 1 + 1494 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750158364 * q := by
      intro j a
      have := zcap j a
      have : T + 1494 * H ≤ 750158364 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 89640000 := by
      intro z hz
      have hsite (i : I) :
          (10600 : ℤ) + (if i ∈ three f then (3210 : ℤ) else 0) +
            (1494 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 1494 ≤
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
          (10600 * A6430 - 1 + 3210 * ((three f).card : ℤ)) + 1494 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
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


end Interval3

namespace Interval4

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 381, 6503916563, 220, 317, 431051, 4756261915, 6504001849 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5300 20418 22357432629 81000000 q (750143100 * q)
      (3568186265430219624 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 1350 15017 1351 =
      ![913276, 821948400, 0, 861874132555800, 872863027745886450, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 1350 15017 15017 =
      ![19369209, 151856079522, 0, 159232475720664450, 1598086310839859848875, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1350 15017 1351 6833 0 1350 0 1351 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 1350 15017 =
      (19369209, 151856079522, 159232475720664450, 1598086310839859848875) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 1349 15012 1350 =
      ![911925, 820124550, 0, 859961689953975, 870281230233422700, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 1349 15012 15012 =
      ![19348794, 151642934820, 0, 159008977537758594, 1595308718612321703045, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1349 15012 1350 6831 0 1349 0 1350 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 1349 15012 =
      (19348794, 151642934820, 159008977537758594, 1595308718612321703045) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5300_1350 :
    rankKerD 5300 1350 = 33519562425 ∧ localMoment 5300 1350 = 134181945084075 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5300_1349 :
    rankKerD 5300 1349 = 33497711550 ∧ localMoment 5300 1349 = 134082277447575 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5299_1349 :
    rankKerD 5299 1349 = 33484317425 ∧ localMoment 5299 1349 = 134006475931700 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5298_1349 :
    rankKerD 5298 1349 = 33470925999 ∧ localMoment 5298 1349 = 133930703019827 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6959_1350 :
    rankKerD 6959 1350 = 59474957520 ∧ localMoment 6959 1350 = 303564275755790 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_6956_1349 :
    rankKerD 6956 1349 = 59381399754 ∧ localMoment 6956 1349 = 302947232414055 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5300 * A6430 + 1659 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5300 + if i ∈ three f then 1659 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1350 : ℤ) * (T + 1) - q * localMoment m 1350 -
    ((rankKerD (m - k) 1349 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1349)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5300 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5300 0 - c) +
    n₁ * (gate1LocalCost q T H 5300 1 - c) + n₃ * (gate1LocalCost q T H 6959 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 19369209 - q * 151856079522) -
    (((T : ℤ) + 1) * 159232475720664450 - q * 1598086310839859848875)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 19348794 - q * 151642934820) -
    (((T : ℤ) - H + 1) * 159008977537758594 - q * 1595308718612321703045)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -4344820448820157921436 + 14511443876413974 * t + 40178023404715606 * n₀ +
        20086987480959106 * n₁ - 16579258133671972 * n₃
    else
      -4344392788627231036148 + 14511441825441810 * t + 40178017726178794 * n₀ +
        20086984641976794 * n₁ - 16577946028467880 * n₃
  else
    if upper = false then
      -8689640891847631721674 + 29022887733479154 * t + 80356046755860110 * n₀ +
        40173974935135360 * n₁ - 33158516245238234 * n₃
    else
      -8688785571461777951098 + 29022883631534826 * t + 80356035398786486 * n₀ +
        40173969257170736 * n₁ - 33155892034830050 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10600 * A6430 - 1 + 3318 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5300_1350.1, g1_loc_5300_1350.2, g1_loc_5300_1349.1, g1_loc_5300_1349.2,
      g1_loc_5299_1349.1, g1_loc_5299_1349.2, g1_loc_5298_1349.1, g1_loc_5298_1349.2,
      g1_loc_6959_1350.1, g1_loc_6959_1350.2, g1_loc_6956_1349.1, g1_loc_6956_1349.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 47735) (vMin : 17697 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2768713 * (n₀ : ℤ) + 1384217 * (n₁ : ℤ) - 1142496 * (n₃ : ℤ) ≤ 299406488137 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2097162 ∧
    3 * t + 4 * (n₀ + n₁) < 1150000 ∧
    t + 5242874 ≤ 5650000 ∧
    n₀ + n₁ < 280000 := by
  have hbase : 1000000 * (t : ℤ) + 2768713 * (n₀ : ℤ) + 1384217 * (n₁ : ℤ) - 1142496 * (n₃ : ℤ) ≤ 299406488137 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 20418 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750143100 * q) ∧
    weightedSupportDegree Q wY ≤ 22357432629 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 81000000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5300 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5300 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5300 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 6959 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 15016 ≤ W) (r : q * 15016 ≤ T + 1) :
    (linearDimension 1048575 W 1350 q T 15016 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 19369209 - q * 151856079522) -
        (((T : ℤ) + 1) * 159232475720664450 - q * 1598086310839859848875) := by
  have ss := dimension_eq_moments 1048575 W 1350 q T 15016 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 15011 ≤ W - WF) (r : q * 15011 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1349 q (T - H) 15011 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 19348794 - q * 151642934820) -
        (((T : ℤ) - H + 1) * 159008977537758594 - q * 1595308718612321703045) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 1349 q (T - H) 15011 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 17697 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 15016 ≤ 2 * (5300 * 1479943 + 1659 * n₃) - 1 ∧
    1048575 * 15011 ≤ 2 * (5300 * 1479943 + 1659 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5300 * 1479943 + 1659 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5650000`, `p < 280000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 47735) (vMin : 17697 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2768713 * (count f.k 0 : ℤ) +
        1384217 * (count f.k 1 : ℤ) - 1142496 * (count f.k 3 : ℤ) ≤ 299406488137 ∧
      7 * f.WF + 2097152 + 8 < 8 * (count f.k 2 + 2 * count f.k 3) + 23 * wY ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1150000 ∧
      f.WF ≤ 5650000 ∧
      count f.k 0 + count f.k 1 < 280000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10600 * A6430 - 1 + 3318 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 15016 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 15011 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 1350 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 1349 q (T - H)) := by
      have hd : gate1Depth f i ≤ 6959 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (1350 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (1349 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 1350 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 1349 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 1350 q T 15016 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 1349 q (T - H) 15011 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 1350 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1349 q (T - H) 15011) <
        Fintype.card (TotalSlots wY W 1350 q T 15016) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 1349 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 1349 q (T - H) 15011 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 1350 q T 15016 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1349 q (T - H) 15011 2 : ℤ) + _ <
          (linearDimension 1048575 W 1350 q T 15016 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 1350) (q := q) (T := T) (H := H) (J := 15016)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5300 0 1659 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 1350 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 22357432629 := by
      have : W + 1350 * (f.WF - (wY - 1)) ≤ 22357432629 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5300 * 1479943 + 1659 * (three f).card) - 1 + 1350 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750143100 * q := by
      intro j a
      have := zcap j a
      have : T + 1350 * H ≤ 750143100 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 81000000 := by
      intro z hz
      have hsite (i : I) :
          (10600 : ℤ) + (if i ∈ three f then (3318 : ℤ) else 0) +
            (1350 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 1350 ≤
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
          (10600 * A6430 - 1 + 3318 * ((three f).card : ℤ)) + 1350 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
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


end Interval4

namespace Interval5

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 189, 5534803559, 220, 609, 430759, 2333801105, 5534876137 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5300 17594 19026057475 39480000 q (750069748 * q)
      (1750719685842739860 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 658 14961 659 =
      ![217470, 95396840, 0, 100030693804580, 49390155066011375, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 658 14961 14961 =
      ![9635337, 73644232752, 0, 77221498214104416, 770660616123788066988, 0, 0, 0] := by
  apply extendPairReceipt 1048575 658 14961 659 7151 0 658 0 659 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 658 14961 =
      (9635337, 73644232752, 77221498214104416, 770660616123788066988) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 657 14956 658 =
      ![216811, 94963218, 0, 99576008832741, 49090972354541313, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 657 14956 14956 =
      ![9617746, 73483365870, 0, 77052817233794940, 768719082666223914960, 0, 0, 0] := by
  apply extendPairReceipt 1048575 657 14956 658 7149 0 657 0 658 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 657 14956 =
      (9617746, 73483365870, 77052817233794940, 768719082666223914960) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5300_658 :
    rankKerD 5300 658 = 17399138359 ∧ localMoment 5300 658 = 65365936755476 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5300_657 :
    rankKerD 5300 657 = 17374314306 ∧ localMoment 5300 657 = 65266634672820 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5299_657 :
    rankKerD 5299 657 = 17367560959 ∧ localMoment 5299 657 = 65229703076167 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5298_657 :
    rankKerD 5298 657 = 17360808927 ∧ localMoment 5298 657 = 65192785415884 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_7148_658 :
    rankKerD 7148 658 = 32147759323 ∧ localMoment 7148 658 = 160340573733620 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_7145_657 :
    rankKerD 7145 657 = 32073599046 ∧ localMoment 7145 657 = 159895560772005 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5300 * A6430 + 1848 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5300 + if i ∈ three f then 1848 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 658 : ℤ) * (T + 1) - q * localMoment m 658 -
    ((rankKerD (m - k) 657 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 657)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5300 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5300 0 - c) +
    n₁ * (gate1LocalCost q T H 5300 1 - c) + n₃ * (gate1LocalCost q T H 7148 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 9635337 - q * 73644232752) -
    (((T : ℤ) + 1) * 77221498214104416 - q * 770660616123788066988)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 9617746 - q * 73483365870) -
    (((T : ℤ) - H + 1) * 77052817233794940 - q * 768719082666223914960)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -2298743508714264526860 + 7213236026251876 * t + 20257920828496886 * n₀ +
        10127974178183498 * n₁ - 4984066347397180 * n₃
    else
      -2298641999295561972696 + 7213235006770800 * t + 20257917965356538 * n₀ +
        10127972746752714 * n₁ - 4983417456845512 * n₃
  else
    if upper = false then
      -4597487014363859130974 + 14426472042886006 * t + 40515841629983014 * n₀ +
        20255948342862932 * n₁ - 9968132688149006 * n₃
    else
      -4597283995526454022646 + 14426470003923854 * t + 40515835903702318 * n₀ +
        20255945480001364 * n₁ - 9966834907045670 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10600 * A6430 - 1 + 3696 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5300_658.1, g1_loc_5300_658.2, g1_loc_5300_657.1, g1_loc_5300_657.2,
      g1_loc_5299_657.1, g1_loc_5299_657.2, g1_loc_5298_657.1, g1_loc_5298_657.2,
      g1_loc_7148_658.1, g1_loc_7148_658.2, g1_loc_7145_657.1, g1_loc_7145_657.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 44598) (vMin : 0 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2808437 * (n₀ : ℤ) + 1404081 * (n₁ : ℤ) - 690962 * (n₃ : ℤ) ≤ 318684083032 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2400000 ∧
    3 * t + 4 * (n₀ + n₁) < 1048500 ∧
    t + 5242874 ≤ 5592400 ∧
    n₀ + n₁ < 252000 := by
  have hbase : 1000000 * (t : ℤ) + 2808437 * (n₀ : ℤ) + 1404081 * (n₁ : ℤ) - 690962 * (n₃ : ℤ) ≤ 318684083032 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 17594 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750069748 * q) ∧
    weightedSupportDegree Q wY ≤ 19026057475 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 39480000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5300 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5300 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5300 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 7148 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 14960 ≤ W) (r : q * 14960 ≤ T + 1) :
    (linearDimension 1048575 W 658 q T 14960 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 9635337 - q * 73644232752) -
        (((T : ℤ) + 1) * 77221498214104416 - q * 770660616123788066988) := by
  have ss := dimension_eq_moments 1048575 W 658 q T 14960 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14955 ≤ W - WF) (r : q * 14955 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 657 q (T - H) 14955 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 9617746 - q * 73483365870) -
        (((T : ℤ) - H + 1) * 77052817233794940 - q * 768719082666223914960) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 657 q (T - H) 14955 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 0 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 14960 ≤ 2 * (5300 * 1479943 + 1848 * n₃) - 1 ∧
    1048575 * 14955 ≤ 2 * (5300 * 1479943 + 1848 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5300 * 1479943 + 1848 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 44598) (vMin : 0 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2808437 * (count f.k 0 : ℤ) +
        1404081 * (count f.k 1 : ℤ) - 690962 * (count f.k 3 : ℤ) ≤ 318684083032 ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1048500 ∧
      f.WF ≤ 5592400 ∧
      count f.k 0 + count f.k 1 < 252000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10600 * A6430 - 1 + 3696 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 14960 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14955 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 658 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 657 q (T - H)) := by
      have hd : gate1Depth f i ≤ 7148 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (658 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (657 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 658 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 657 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 658 q T 14960 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 657 q (T - H) 14955 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 658 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 657 q (T - H) 14955) <
        Fintype.card (TotalSlots wY W 658 q T 14960) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 657 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 657 q (T - H) 14955 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 658 q T 14960 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 657 q (T - H) 14955 2 : ℤ) + _ <
          (linearDimension 1048575 W 658 q T 14960 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 658) (q := q) (T := T) (H := H) (J := 14960)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5300 0 1848 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 658 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 19026057475 := by
      have : W + 658 * (f.WF - (wY - 1)) ≤ 19026057475 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5300 * 1479943 + 1848 * (three f).card) - 1 + 658 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750069748 * q := by
      intro j a
      have := zcap j a
      have : T + 658 * H ≤ 750069748 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5300 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 39480000 := by
      intro z hz
      have hsite (i : I) :
          (10600 : ℤ) + (if i ∈ three f then (3696 : ℤ) else 0) +
            (658 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 658 ≤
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
          (10600 * A6430 - 1 + 3696 * ((three f).card : ℤ)) + 658 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
    exact ⟨hb1, hb3, by omega, hb5⟩

end Interval5

namespace Interval6

def gate1Witness (q : ℕ) : CapWitness :=
  ⟨true, 117, 4753734914, 235, 966, 430402, 1437628135, 4753801500 * q, 0, 0⟩

theorem gate1_allowance_receipt (q : ℕ) (hq : q = 1 ∨ q = 2) :
    allowance6430 5175 16394 17455203881 24120000 q (750042612 * q)
      (1078446104403885302 * q) (gate1Witness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem g1_src_early :
    affineMoments 1048575 402 14785 403 =
      ![81406, 21816808, 0, 22876548540196, 6902998522004143, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_src_full :
    affineMoments 1048575 402 14785 14785 =
      ![5870161, 43978731496, 0, 46114997205415432, 454634020063638467668, 0, 0, 0] := by
  apply extendPairReceipt 1048575 402 14785 403 7191 0 402 0 403 0 0 (by decide) _ _ g1_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_src_moments :
    moments 1048575 402 14785 =
      (5870161, 43978731496, 46114997205415432, 454634020063638467668) := by
  rw [moments_eq_affineMoments, g1_src_full]; rfl

private theorem g1_cof_early :
    affineMoments 1048575 401 14780 402 =
      ![81003, 21654802, 0, 22706673179749, 6834708627104449, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g1_cof_full :
    affineMoments 1048575 401 14780 14780 =
      ![5853770, 43839846310, 0, 45969365677682460, 453044550106040729200, 0, 0, 0] := by
  apply extendPairReceipt 1048575 401 14780 402 7189 0 401 0 402 0 0 (by decide) _ _ g1_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g1_cof_moments :
    moments 1048575 401 14780 =
      (5853770, 43839846310, 45969365677682460, 453044550106040729200) := by
  rw [moments_eq_affineMoments, g1_cof_full]; rfl

private theorem g1_loc_5175_402 :
    rankKerD 5175 402 = 10372921376 ∧ localMoment 5175 402 = 37189745932625 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5175_401 :
    rankKerD 5175 401 = 10348135325 ∧ localMoment 5175 401 = 37097339952675 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5174_401 :
    rankKerD 5174 401 = 10344060401 ∧ localMoment 5174 401 = 37075839185724 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_5173_401 :
    rankKerD 5173 401 = 10339986280 ∧ localMoment 5173 401 = 37054346728217 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_7257_402 :
    rankKerD 7257 402 = 20623189295 ∧ localMoment 7257 402 = 102554107929031 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g1_loc_7254_401 :
    rankKerD 7254 401 = 20556116801 ∧ localMoment 7254 401 = 102172490104764 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

def gate1Weight (n₃ : ℕ) : ℕ := 2 * (5175 * A6430 + 2082 * n₃) - 1

noncomputable def gate1Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  5175 + if i ∈ three f then 2082 else 0

def gate1LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 402 : ℤ) * (T + 1) - q * localMoment m 402 -
    ((rankKerD (m - k) 401 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 401)

def gate1GroupedCost (q T H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let c := gate1LocalCost q T H 5175 2
  2097152 * c + n₀ * (gate1LocalCost q T H 5175 0 - c) +
    n₁ * (gate1LocalCost q T H 5175 1 - c) + n₃ * (gate1LocalCost q T H 7257 3 - c)

def gate1ExactMargin (q : ℕ) (W WF : ℤ) (H : ℕ) (n₀ n₁ n₃ : ℤ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 5870161 - q * 43978731496) -
    (((T : ℤ) + 1) * 46114997205415432 - q * 454634020063638467668)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 5853770 - q * 43839846310) -
    (((T : ℤ) - H + 1) * 45969365677682460 - q * 453044550106040729200)) -
  2 * gate1GroupedCost q T H n₀ n₁ n₃

def gate1EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1510018696268224152826 + 4390283666007460 * t + 12223481529849174 * n₀ +
        6111138523233228 * n₁ - 17089880697458 * n₃
    else
      -1509987373971653327566 + 4390283045507840 * t + 12223479802251634 * n₀ +
        6111137659519576 * n₁ - 16671939950230 * n₃
  else
    if upper = false then
      -3020037390523356490256 + 8780567326161150 * t + 24446963043400258 * n₀ +
        12222277038318214 * n₁ - 34179761372244 * n₃
    else
      -3019974745930214839736 + 8780566085161910 * t + 24446959588205178 * n₀ +
        12222275310890910 * n₁ - 33343879877788 * n₃

theorem gate1_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ n₃ : ℤ) :
    gate1ExactMargin q (10350 * A6430 - 1 + 4164 * n₃) (t + 5242874)
      ((if upper then 106 else 0) * q) n₀ n₁ n₃ =
    gate1EncodedMargin q upper t n₀ n₁ n₃ := by
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate1ExactMargin, gate1EncodedMargin, gate1GroupedCost, gate1LocalCost, A6430,
      g1_loc_5175_402.1, g1_loc_5175_402.2, g1_loc_5175_401.1, g1_loc_5175_401.2,
      g1_loc_5174_401.1, g1_loc_5174_401.2, g1_loc_5173_401.1, g1_loc_5173_401.2,
      g1_loc_7257_402.1, g1_loc_7257_402.2, g1_loc_7254_401.1, g1_loc_7254_401.2] <;>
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
    (t n₀ n₁ n₃ : ℕ) (hv : n₃ ≤ 47735) (vMin : 44599 ≤ n₃)
    (hfail : ¬Gate1Pass q t n₀ n₁ n₃) :
    1000000 * (t : ℤ) + 2784212 * (n₀ : ℤ) + 1391968 * (n₁ : ℤ) - 3893 * (n₃ : ℤ) ≤ 343945587836 ∧
    7 * (t : ℤ) + 8 * ((n₀ : ℤ) + n₁) - 8 * (n₃ : ℤ) ≤ 2400000 ∧
    3 * t + 4 * (n₀ + n₁) < 1048500 ∧
    t + 5242874 ≤ 5592400 ∧
    n₀ + n₁ < 252000 := by
  have hbase : 1000000 * (t : ℤ) + 2784212 * (n₀ : ℤ) + 1391968 * (n₁ : ℤ) - 3893 * (n₃ : ℤ) ≤ 343945587836 := by
    unfold Gate1Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate1EncodedMargin q false t n₀ n₁ n₃
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
    · have h1 : gate1EncodedMargin q false t n₀ n₁ n₃ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate1EncodedMargin at h1 <;> omega
  refine ⟨hbase, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Polynomial certificate produced by Gate 1 at `A = 1,479,943`, ready for `allowance6430`
at cost `1,992,236,801,550,736,610 * q`. -/
def Gate1Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ Q : BiPoly (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ 16394 ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750042612 * q) ∧
    weightedSupportDegree Q wY ≤ 17455203881 ∧
    (∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5175 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 24120000)

private theorem gate1_cost_grouped {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, gate1LocalCost q T H (gate1Depth f i) (f.k i)) =
      gate1GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) := by
  let c := gate1LocalCost q T H 5175 2
  have term (i : I) :
      gate1LocalCost q T H (gate1Depth f i) (f.k i) =
      c + (if f.k i = 0 then gate1LocalCost q T H 5175 0 - c else 0) +
        (if f.k i = 1 then gate1LocalCost q T H 5175 1 - c else 0) +
        (if f.k i = 3 then gate1LocalCost q T H 7257 3 - c else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate1Depth, three, h, c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    BinaryLargeGap.index_card, count, gate1GroupedCost, c]
  rfl

private theorem gate1_src_linear_eq (W q T : ℕ) (h : 1048575 * 14784 ≤ W) (r : q * 14784 ≤ T + 1) :
    (linearDimension 1048575 W 402 q T 14784 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 5870161 - q * 43978731496) -
        (((T : ℤ) + 1) * 46114997205415432 - q * 454634020063638467668) := by
  have ss := dimension_eq_moments 1048575 W 402 q T 14784 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g1_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem gate1_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 14779 ≤ W - WF) (r : q * 14779 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 401 q (T - H) 14779 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 5853770 - q * 43839846310) -
        (((T : ℤ) - H + 1) * 45969365677682460 - q * 453044550106040729200) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 401 q (T - H) 14779 2 (by decide) (by decide) h r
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

private theorem gate1_rooms_aux (wf n₃ : ℕ) (vMin : 44599 ≤ n₃) (hwf : wf ≤ 5872020) :
    1048575 * 14784 ≤ 2 * (5175 * 1479943 + 2082 * n₃) - 1 ∧
    1048575 * 14779 ≤ 2 * (5175 * 1479943 + 2082 * n₃) - 1 - wf ∧
    wf ≤ 2 * (5175 * 1479943 + 2082 * n₃) - 1 := by
  omega

/-- Gate 1 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 1 produces a priced `Q` certificate (`2.4021e18 * q`) or ALL 4 upstream gates
(`StrongFourth`, `HighWeight`, `WF ≤ 5592400`, `p < 252000`) hold. -/
theorem gate1_either_cert_or_bounds {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5872020)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (vCap : (three f).card ≤ 47735) (vMin : 44599 ≤ (three f).card)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate1Certificate u₀ u₁ q S P Az ∨
      (1000000 * ((f.WF - 5242874 : ℕ) : ℤ) + 2784212 * (count f.k 0 : ℤ) +
        1391968 * (count f.k 1 : ℤ) - 3893 * (count f.k 3 : ℤ) ≤ 343945587836 ∧
      3 * (f.WF - 5242874) + 4 * (count f.k 0 + count f.k 1) < 1048500 ∧
      f.WF ≤ 5592400 ∧
      count f.k 0 + count f.k 1 < 252000) := by
  have h3eq : (three f).card = count f.k 3 := rfl
  by_cases hpass : Gate1Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3)
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate1Weight (three f).card
    have hWint : (W : ℤ) = 10350 * A6430 - 1 + 4164 * ((count f.k 3 : ℕ) : ℤ) := by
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
    have hrt : q * 14784 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 14779 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate1LocalCost q T H (gate1Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate1Depth f i) 402 q T) : ℤ) -
            Fintype.card (Seeds (gate1Depth f i - f.k i) 401 q (T - H)) := by
      have hd : gate1Depth f i ≤ 7257 := by unfold gate1Depth; split_ifs <;> omega
      have hr1 : q * (402 + 2 * gate1Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (401 + 2 * (gate1Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate1Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate1Depth f i) 402 q T hr1
      have b := seeds_exact (gate1Depth f i - f.k i) 401 q (T - H) hr2
      unfold gate1LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 402 q T 14784 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 401 q (T - H) 14779 (by decide) hcr).2
    have hse := gate1_src_linear_eq W q T hsr hrt
    have hce := gate1_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate1Depth f i) 402 q T)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 401 q (T - H) 14779) <
        Fintype.card (TotalSlots wY W 402 q T 14784) +
          ∑ i, Fintype.card (Seeds (gate1Depth f i - f.k i) 401 q (T - H)) := by
      rw [f.fw]
      have hlin : (linearDimension wY (W - f.WF) 401 q (T - H) 14779 2 : ℤ) +
          2 * (∑ i, gate1LocalCost q T H (gate1Depth f i) (f.k i)) <
          (linearDimension wY W 402 q T 14784 1 : ℤ) := by
        rw [gate1_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 401 q (T - H) 14779 2 : ℤ) + _ <
          (linearDimension 1048575 W 402 q T 14784 1 : ℤ)
        rw [hse, hce]
        unfold gate1ExactMargin at hpos
        dsimp only [T, H, W] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := regular_capture_cleared
      (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 402) (q := q) (T := T) (H := H) (J := 14784)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate1Depth f) (fun _ => 0)
      Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 5175 0 2082 A6430
      (by decide) (by decide) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun i => by simp [gate1Depth]) (fun i => by simp) (by simp [W, gate1Weight])
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => r.elim0) (fun r => r.elim0)
      (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hsurp)
    simp only [Fintype.card_fin, zero_mul] at exc
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
    have hwt : weightedSupportDegree Q wY ≤ W + 402 * (f.WF - (wY - 1)) := by simpa using wt
    have hWmax : weightedSupportDegree Q wY ≤ 17455203881 := by
      have : W + 402 * (f.WF - (wY - 1)) ≤ 17455203881 := by
        dsimp only [W, gate1Weight, A6430]
        change 2 * (5175 * 1479943 + 2082 * (three f).card) - 1 + 402 * (f.WF - 1048574) ≤ _
        omega
      exact hwt.trans this
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750042612 * q := by
      intro j a
      have := zcap j a
      have : T + 402 * H ≤ 750042612 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hRoot : ∀ z ∈ S, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := fun z hz =>
      roots z (by simp [hemp]) (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i) (many z hz) (forced z hz)
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5175 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 24120000 := by
      intro z hz
      have hsite (i : I) :
          (10350 : ℤ) + (if i ∈ three f then (4164 : ℤ) else 0) +
            (402 : ℤ) * B6402ResidualGap.charge (f.k i) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o : resultantOrder (gate1Depth f i) (f.k i) 402 ≤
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
          (10350 * A6430 - 1 + 4164 * ((three f).card : ℤ)) + 402 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr hwt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        exact this
      push_cast at hsumL ⊢
      linarith only [hsumL, hintW, hgg]
    exact ⟨Q, qn, qd.trans (by decide), hSeed, hWmax, hRoot, hDef⟩
  · right
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ :=
      gate1_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) vCap vMin hpass
    exact ⟨hb1, hb3, by omega, hb5⟩

end Interval6

/-! ### Part 5: Gate 2 (`t + 2 * p ≤ 442799` Plane Gate Without Tangent) -/

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  8000 * A6430 + 146 * (regular f).card + 640 * 245529 + 2848 * (three f).card -
    640 * (f.WF - 5242874) - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 5280
  else if f.k i = 1 then 4640
  else if f.k i = 2 then (if i ∈ regular f then 4073 else 4000)
  else 4784

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 73 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 1892 : ℤ) * (T + 1) - q * localMoment m 1892 -
    ((rankKerD (m - k) 1891 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 1891)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 5280 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 4640 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 4000 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 4073 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 4784 3

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ : ℕ) : ℤ :=
  let T := 750000000 * q
  ((W + 1) * (((T : ℤ) + 1) * 19902003 - q * 123177165452) -
    (((T : ℤ) + 1) * 129160478006351594 - q * 994833559744734477779)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 19882975 - q * 123004896910) -
    (((T : ℤ) - H + 1) * 128979841546966247 - q * 993007485921650853791)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ +
    (nᵣ : ℤ) * (feeRows 4073 1892 73 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -2190395993832466296710 + 5778778504675025 * t + 25836667949410006 * n₀ +
        9898256719685550 * n₁ - 812247320041896 * n₃ + 11477631152 * nₑ
    else
      -2189677512383116043090 + 5777427536055675 * t + 25832439436652690 * n₀ +
        9896334945634482 * n₁ - 808649257818456 * n₃ + 66917367856 * nₑ
  else
    if upper = false then
      -4380791984744695704304 + 11557557001644995 * t + 51673335864370962 * n₀ +
        19796513426173398 * n₁ - 1624494639000984 * n₃ + 22955262304 * nₑ
    else
      -4379355021845995197064 + 11554855064406295 * t + 51664878838856330 * n₀ +
        19792669878071262 * n₁ - 1617298514554104 * n₃ + 133834735712 * nₑ

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (8000 * A6430 - 1 + 146 * (nᵣ : ℤ) + 640 * (245529 - t) + 2848 * (n₃ : ℤ))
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

/-- Failure of Gate 2 implies `t + 2 p ≤ 442799`. -/
theorem gate2_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ nₑ : ℕ) (h3 : n₃ ≤ t) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ) :
    t + 2 * (n₀ + n₁) ≤ 442799 := by
  have result : t + 2 * (n₀ + n₁) ≤ 442799 := by
    unfold Gate2Pass at hfail
    push Not at hfail
    by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ
    · have h1 := hfail h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
    · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ ≤ 0 := le_of_not_gt h0
      rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  exact result

/-- Polynomial certificate produced by Gate 2 at `A = 1,479,943`, ready for `allowance6430`
at cost `3,311,054,104,830,343,351 * q`. -/
def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 19029 ∧
    E.card ≤ 2097152 * (106 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750200552 * q) ∧
    weightedSupportDegree Q wY ≤ 20505853991 ∧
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
      (if i ∈ s2r then gate2LocalCost q T H 4073 2 else 0) +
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
        (if i ∈ regular f then (146 : ℤ) else 0) +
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
      146 * ((regular f).card : ℤ) + 1568 * ((three f).card : ℤ) + 8000 * (Az.card : ℤ) +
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
      8000 * A6430 - 1 + 146 * ((regular f).card : ℤ) +
        640 * (245529 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * ((three f).card : ℤ) := by
    unfold gate2Weight A6430
    omega
  apply Int.ofNat_lt.mp
  rw [hsum, hW]
  rw [hG] at gapLo
  change (A6430 : ℕ) ≤ Az.card at many
  have hA : (1479943 : ℤ) ≤ (Az.card : ℤ) := by exact_mod_cast many
  have hpartZ : ((Az.filter fun i => f.k i = 0).card : ℤ) +
      ((Az.filter fun i => f.k i = 1).card : ℤ) + ((Az.filter fun i => f.k i = 2).card : ℤ) +
      ((three f).card : ℤ) = (Az.card : ℤ) := by
    rw [← ha3]; exact_mod_cast hapart
  have hA6430 : (A6430 : ℤ) = 1479943 := rfl
  rw [hA6430]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ]
  linarith only [gapLo, hA, hpartZ]

private theorem gate2_rooms_aux (wf nr n₃ : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5592400)
    (hnr : 2097152 - 252000 - 143207 ≤ nr) :
    let W := 8000 * 1479943 + 146 * nr + 640 * 245529 + 2848 * n₃ - 640 * (wf - 5242874) - 1
    1048575 * 11461 ≤ W ∧ 1048575 * 11456 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

private theorem gate2_wmax_aux (wf nr n₃ Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5592400)
    (hn₃ : n₃ ≤ 47735)
    (hwt : Wq + 146 * nr ≤
      (8000 * 1479943 + 146 * nr + 640 * 245529 + 2848 * n₃ - 640 * (wf - 5242874) - 1) +
        1892 * (wf - 1048574)) :
    Wq ≤ 20505853991 := by
  omega

/-- Gate 2 dichotomy at `A = 1,479,943` (ZERO tangent assumptions):
either Gate 2 produces a priced `(Q, E)` certificate (`2.4024e18 * q`) or
`t + 2 p ≤ 442799`. -/
theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5592400)
    (height : mixed q f.F ≤ 106 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 252000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 143207)
    (vCap : (three f).card ≤ 47735)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      ((f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 442799) := by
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
        8000 * A6430 - 1 + 146 * ((regular f).card : ℤ) +
        640 * (245529 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * (count f.k 3 : ℤ) := by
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
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 143207 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 252000 - 143207 ≤ (regular f).card := by omega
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
    have hRdepth (r : R) : gate2Depth f r.val = 4073 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 73 11461 (T + 1892 * H))) =
          (regular f).card * (feeRows 4073 1892 73 11461 * (T + 1892 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 73 11461 (T + 1892 * H)) =
            feeRows 4073 1892 73 11461 * (T + 1892 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 4073 1892 73 11461 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 1892 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 1892 73 11461 (T + 1892 * H))) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1891 q (T - H) 11456) <
        Fintype.card (TotalSlots wY W 1892 q T 11461) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 1891 q (T - H)) := by
      rw [f.fw, hTestsSum]
      have hlin : (linearDimension wY (W - f.WF) 1891 q (T - H) 11456 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 4073 1892 73 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1)) <
          (linearDimension wY W 1892 q T 11461 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 1891 q (T - H) 11456 2 : ℤ) + _ <
          (linearDimension 1048575 W 1892 q T 11461 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 4073 1892 73 11461 * (T + 1892 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 4073 1892 73 11461 : ℤ) * ((T : ℤ) + 1892 * H + 1) := by
        push_cast; ring
      omega
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := W) (WF := f.WF) (s := 1892) (q := q) (T := T) (H := H) (J := 11461)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 73) (regular f) 73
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
    have hWmax : weightedSupportDegree Q wY ≤ 20505853991 := by
      have h1 : weightedSupportDegree Q wY + 146 * (regular f).card ≤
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
      have hcg := Interval0.charge_gap_identity f kcap (Az z)
      have hgg := gapHi z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) + 146 * ((regular f).card : ℤ) ≤
          (8000 * A6430 - 1 + 146 * ((regular f).card : ℤ) +
            640 * (245529 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2848 * ((three f).card : ℤ)) +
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
