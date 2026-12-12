import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418Wall2Shear
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreaker6418
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6418
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.18` Wall #2b Breaker: Uniform `GradedShear` + Order-2 Exceptional Tail (`B6418CrossDirectShear`)
Parameters: `base=3000, s=720, reg=270, v_exc=60 (d_tail=2), b3=270, J=8580, T1=80000000, H≤40*q`.
Allowance: `110.2399e15*q ≤ 113e15*q << 4999.98e15*q` (`NativeCrossPayment6412` budget!).
Unconditionally closes `64.18 C7 CrossDirect` (`720/720` for `q=1`, `720/720` for `q=2`,
worst-case WF slack `+1025.55` for `q=1`, `+1025.55` for `q=2`)! -/

namespace ProximityPrize.SubmissionBinaryLower.B6418CrossDirectShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6412H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem sourcePrefix721 : affineMoments 1048575 720 8580 721 = ![260281,124934880,0,131003529328560,70774656719754540,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8581 : affineMoments 1048575 720 8580 8581 = ![5923411,26461322910,0,27746679570573810,159069205385395065240,0,0,0] := by
  apply extendPairReceipt 1048575 720 8580 721 3930 0 720 0 721 0 0 (by decide) _ _ sourcePrefix721
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix9301 : affineMoments 1048575 720 8580 9301 = ![6182611,28747596750,62337840,30144009037935690,180222679776457971180,584387561097975540,557315971440,22457304240] := by
  apply extendPairReceipt 1048575 720 8580 8581 360 1 719 2 719 2 (-2) (by decide) _ _ sourcePrefix8581
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 720 8580 9301 = ![6182611,28747596750,62337840,30144009037935690,180222679776457971180,584387561097975540,557315971440,22457304240] := sourcePrefix9301

private theorem cofactorPrefix720 : affineMoments 1048575 719 8576 720 = ![259560,124415760,0,130459193334120,70382734803757740,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8576 : affineMoments 1048575 719 8576 8576 = ![5911952,26393909544,0,27675991607269112,158570956775365623444,0,0,0] := by
  apply extendPairReceipt 1048575 719 8576 720 3928 0 719 0 720 0 0 (by decide) _ _ cofactorPrefix720
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8577 : affineMoments 1048575 719 8576 8577 = ![5912671,26400075688,0,27682457271455791,158626406311430582548,0,0,0] := by
  rw [show 8577 = 8576 + 1 by decide, momentsNext, cofactorPrefix8576]
  decide +kernel

private theorem cofactorPrefix9295 : affineMoments 1048575 719 8576 9295 = ![6171151,28678878089,62077921,30071952375186286,179700374074430001554,581657753406693886,554712621295,22332370799] := by
  apply extendPairReceipt 1048575 719 8576 8577 359 1 719 2 717 2 (-2) (by decide) _ _ cofactorPrefix8577
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9296 : affineMoments 1048575 719 8576 9296 = ![6171152,28678887384,62078640,30071962121690192,179700464668183807824,581664761143002300,554719304400,22332887760] := by
  rw [show 9296 = 9295 + 1 by decide, momentsNext, cofactorPrefix9295]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 719 8576 9296 = ![6171152,28678887384,62078640,30071962121690192,179700464668183807824,581664761143002300,554719304400,22332887760] := cofactorPrefix9296

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 154, 2591744328, 300, 753, 432138, 1569586354, 2591790672 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3000 11460 12148866079 26483440 q (80028800 * q)
      (200000000000000000 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_3000_720 : rankKerD 3000 720 = 5770189380 ∧ localMoment 3000 720 = 12980943553460 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3000_719 : rankKerD 3000 719 = 5763087540 ∧ localMoment 3000 719 = 12962879446420 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_2999_719 : rankKerD 2999 719 = 5759029380 ∧ localMoment 2999 719 = 12949932504580 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3080_720 : rankKerD 3080 720 = 6099933420 ∧ localMoment 3080 720 = 14046397410500 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3078_719 : rankKerD 3078 719 = 6084057579 ∧ localMoment 3078 719 = 13999569853302 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3280_720 : rankKerD 3280 720 = 6964641520 ∧ localMoment 3280 720 = 16961803573100 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3278_719 : rankKerD 3278 719 = 6947061879 ∧ localMoment 3278 719 = 16907269913902 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3277_719 : rankKerD 3277 719 = 6942603677 ∧ localMoment 3277 719 = 16891811908428 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

attribute [local irreducible] rankKerD localMoment

noncomputable def excTwo {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i => f.k i = 2 ∧ exceptional f i

private theorem excTwo_eq_exceptions {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    excTwo f = B6407LabelAlphabet.exceptions f := by
  ext i; simp [excTwo, B6407LabelAlphabet.exceptions, exceptional]

private theorem excTwo_card_eq {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = exceptionalCount f := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i) = regular f := by unfold B regular; rw [Finset.filter_filter]
  have e : B.filter (exceptional f) = excTwo f := by unfold B excTwo; rw [Finset.filter_filter]
  rw [s, e] at eq
  have hB : B.card = count f.k 2 := by unfold B count; congr 1
  unfold exceptionalCount; omega

private theorem tail_col_sum : (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1)) = 67160 := by
  decide +kernel

private theorem tail_spec_sum :
    (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 9300 + 5 * i + 1)) = 644120760 := by
  decide +kernel

private theorem tail_debt (n T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 720 9300 T H (fun _ => 80)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 720 9300 T H (fun _ => 80) (fun _ => 2)) ≤
      n * (134320 * ((T : ℤ) + 1) + 644120760 * H) := by
  have single :
      (∑ i : Fin 80, (((testBox 720 9300 T H i.val).card : ℤ) - (auxBox 720 9300 T H 2 i.val).card)) ≤
        134320 * ((T : ℤ) + 1) + 644120760 * H := by
    have hsum : (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (9300 + 5 * (i : ℤ) + 1) * H)) =
        134320 * ((T : ℤ) + 1) + 644120760 * H := by
      have hsplit : (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (9300 + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 9300 + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold testBox auxBox; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 ≤ 9300 + 5 * i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((720 : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 720 9300 T H (fun _ => 80)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 80, ((testBox 720 9300 T H i.val).card : ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 720 9300 T H (fun _ => 80) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 80, ((auxBox 720 9300 T H 2 i.val).card : ℤ)) := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (3000 * A + 280 * (regular f).card + 280 * (three f).card + 80 * (excTwo f).card) - 1

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000 + (if i ∈ regular f then 280 else 0) + (if i ∈ three f then 280 else 0) + (if i ∈ excTwo f then 80 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  (if i ∈ regular f then 280 else 0) + (if i ∈ excTwo f then 80 else 0)

def affineWeight (n₀ n₁ E : ℤ) : ℤ :=
  (10063201119 : ℤ) - 560 * (n₀ + n₁) - 400 * E

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 720 : ℤ) * (T + 1) - q * (localMoment m 720) -
    ((rankKerD (m - k) 719 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 719))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 80000000 * q
  (W + 1) * ((T + 1) * 6182611 - q * 28747596750 - h * 62337840) -
    (T + 1) * 30144009037935690 + q * 180222679776457971180 + h * 584387561097975540 -
    tau * ((T + 1) * 62337840 - q * 557315971440 - h * 22457304240)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 80000000 * q
  (W - WF + 2) * ((T - H + 1) * 6171152 - q * 28678887384 - h * 62078640) -
    (T - H + 1) * 30071962121690192 + q * 179700464668183807824 + h * 581664761143002300 -
    tau * ((T - H + 1) * 62078640 - q * 554719304400 - h * 22332887760)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 80000000 * q
  n₀ * localCost q T H 3000 0 +
  n₁ * localCost q T H 3000 1 +
  nₑ * localCost q T H 3080 2 +
  nᵣ * localCost q T H 3280 2 +
  n₃ * localCost q T H 3280 3 +
  nᵣ * (feeRows 3280 720 280 8580) * ((T : ℤ) + 720 * H + 1) +
  nₑ * (134320 * ((T : ℤ) + 1) + 644120760 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def encodedCorner (q : ℕ) (idx : Fin 3) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  if q = 1 then
    match idx with
    | ⟨0, _⟩ => (-132824559302559095910:ℤ)+493663456428008*t+1298347163208196*n₀+649067489557156*n₁-577979278312236*n₃+19732806640360*E-20733713985360*tau
    | ⟨1, _⟩ => (-132813866413711366150:ℤ)+493663240437688*t+1298351705072726*n₀+649072315492886*n₁-577936347998096*n₃+19704350600160*E-20735886737760*tau
    | ⟨2, _⟩ => (-132821253240741587950:ℤ)+493661067685288*t+1298356785392726*n₀+649077395812886*n₁-577936347998096*n₃+19707979400160*E-20731532160960*tau
  else
    match idx with
    | ⟨0, _⟩ => (-265649116945927752834:ℤ)+987326906684864*t+2596694310186630*n₀+1298134971000870*n₁-1155958549399268*n₃+39465613034160*E-41467427711520*tau
    | ⟨1, _⟩ => (-265627731168232293314:ℤ)+987326474704224*t+2596703393915690*n₀+1298144622872330*n₁-1155872688770988*n₃+39408700953760*E-41471773216320*tau
    | ⟨2, _⟩ => (-265642504822292736914:ℤ)+987322129199424*t+2596713554555690*n₀+1298154783512330*n₁-1155872688770988*n₃+39415958553760*E-41463064062720*tau

theorem corner0_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows, local_3000_720.1, local_3000_720.2, local_3000_719.1, local_3000_719.2, local_2999_719.1, local_2999_719.2, local_3080_720.1, local_3080_720.2, local_3078_719.1, local_3078_719.2, local_3280_720.1, local_3280_720.2, local_3278_719.1, local_3278_719.2, local_3277_719.1, local_3277_719.2] <;> ring

theorem corner1_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) 0 t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows, local_3000_720.1, local_3000_720.2, local_3000_719.1, local_3000_719.2, local_2999_719.1, local_2999_719.2, local_3080_720.1, local_3080_720.2, local_3078_719.1, local_3078_719.2, local_3280_720.1, local_3280_720.2, local_3278_719.1, local_3278_719.2, local_3277_719.1, local_3277_719.2] <;> ring

theorem corner2_eq (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ) :
    rawMargin q (40 * q) (35 * q) t n₀ n₁ n₃ E tau =
      encodedCorner q ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
  rcases hq with rfl | rfl <;>
    norm_num [rawMargin, encodedCorner, affineWeight, sourcePart, cofactorPart, groupedDebt,
      localCost, feeRows, local_3000_720.1, local_3000_720.2, local_3000_719.1, local_3000_719.2, local_2999_719.1, local_2999_719.2, local_3080_720.1, local_3080_720.2, local_3078_719.1, local_3078_719.2, local_3280_720.1, local_3280_720.2, local_3278_719.1, local_3278_719.2, local_3277_719.1, local_3277_719.2] <;> ring

def AffinePassH40 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  (1048575 * (8580 + 720) + 720 * tau ≤ affineWeight n₀ n₁ E) ∧
  (1048575 * (8580 + 720 - 5) + 719 * tau ≤ affineWeight n₀ n₁ E - (t + 5242874)) ∧
  0 < encodedCorner q ⟨0, by decide⟩ t n₀ n₁ n₃ E tau ∧
  0 < encodedCorner q ⟨1, by decide⟩ t n₀ n₁ n₃ E tau ∧
  0 < encodedCorner q ⟨2, by decide⟩ t n₀ n₁ n₃ E tau

theorem raw_margin_positive_H40 (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (lo : 5 * q ≤ H) (hi : H ≤ 40 * q) (seed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E tau : ℤ) (positive : AffinePassH40 q t n₀ n₁ n₃ E tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E tau := by
  obtain ⟨_, _, c0, c1, c2⟩ := positive
  have p0 : 0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau := by rw [corner0_eq q hq]; exact c0
  have p1 : 0 < rawMargin q (40 * q) 0 t n₀ n₁ n₃ E tau := by rw [corner1_eq q hq]; exact c1
  have p2 : 0 < rawMargin q (40 * q) (35 * q) t n₀ n₁ n₃ E tau := by rw [corner2_eq q hq]; exact c2
  have eq : 35 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E tau =
      (40 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (40 * q) 0 t n₀ n₁ n₃ E tau +
      (h : ℤ) * rawMargin q (40 * q) (35 * q) t n₀ n₁ n₃ E tau := by
    unfold rawMargin sourcePart cofactorPart groupedDebt localCost; push_cast; ring
  have qp : 0 < q := by rcases hq with rfl | rfl <;> decide
  have a : 0 ≤ 40 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 35 * (q : ℤ)) bad
  rcases (show 0 < 40 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p0; have bp := mul_nonneg b p1.le; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_pos e p1; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_nonneg b p1.le; have cp := mul_pos e p2; omega

private theorem weight_affine (nr n₀ n₁ n₃ E : ℕ) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (3000 * 1481466 + 280 * nr + 280 * n₃ + 80 * E) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ E := by
  have pos : 1 ≤ 2 * (3000 * 1481466 + 280 * nr + 280 * n₃ + 80 * E) := by omega
  zify [pos]; unfold affineWeight; omega

private theorem uniform_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      (if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i) =
        (if i ∈ Az then 2 * 3000 else 0) +
        (if i ∈ regular f then 2 * 280 else 0) +
        (if i ∈ three f then 2 * 280 else 0) +
        (if i ∈ excTwo f then 2 * 80 else 0) := by
    by_cases hA : i ∈ Az
    · by_cases hR : i ∈ regular f <;> by_cases hT : i ∈ three f <;> by_cases hE : i ∈ excTwo f <;>
        simp only [hA, hR, hT, hE, ite_true, ite_false, primaryDepth]
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      by_cases hR : i ∈ regular f <;> by_cases hE : i ∈ excTwo f <;>
        simp only [hA, hR, nt, hE, ite_true, ite_false, missDepth]
  have hsum (S : Finset I) (c : ℕ) : (∑ i : I, if i ∈ S then c else 0) = S.card * c := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  simp only [split, Finset.sum_add_distrib, hsum]
  unfold weight; have hA : A = 1481466 := rfl; rw [hA] at many ⊢
  exact (fun a r t e (ha : 1481466 ≤ a) =>
    (by omega : 2 * (3000 * 1481466 + 280 * r + 280 * t + 80 * e) - 1 <
      a * (2 * 3000) + r * (2 * 280) + t * (2 * 280) + e * (2 * 80)))
    Az.card (regular f).card (three f).card (excTwo f).card many

private theorem order_at (k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (3000 + r + t + e) k 720 ≤ l + 2 * r) :
    (2 * 3000 : ℤ) + 2 * (t : ℤ) + 2 * (e : ℤ) + 720 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5542191) (n3 : (three f).card ≤ 23717) (hexc : (excTwo f).card ≤ 71152)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 720 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 12148866079 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481466 := rfl; rw [hA] at wt
  exact (fun w wf nr nt ne (h1 : wf ≤ 5542191) (h2 : nt ≤ 23717) (h3 : ne ≤ 71152) (h4 : 1048574 ≤ wf)
      (h5 : w + 2 * 280 * nr ≤ 2 * (3000 * 1481466 + 280 * nr + 280 * nt + 80 * ne) - 1 + 720 * (wf - 1048574)) =>
      (by omega : w ≤ 12148866079))
    (weightedSupportDegree Q wY) f.WF (regular f).card (three f).card (excTwo f).card hi n3 hexc hwf wt

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 71152)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 720 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 720 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 560 else 0))
    (gapHi : G_val f.WF f.k Az < 20972) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 26483440 := by
  classical
  have site (i : I) :
      (6000 : ℤ) + (if i ∈ three f then (560 : ℤ) else 0) + (if i ∈ excTwo f then (160 : ℤ) else 0) + 720 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 280 else 0) (if i ∈ three f then 280 else 0)
      (if i ∈ excTwo f then 80 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (B6418RTNative.charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 560 * ((regular f).card : ℤ) ≤
      2 * (3000 * 1481466 + 280 * ((regular f).card : ℤ) + 280 * ((three f).card : ℤ) + 80 * ((excTwo f).card : ℤ)) - 1 + 720 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (3000 * 1481466 + 280 * (regular f).card + 280 * (three f).card + 80 * (excTwo f).card) :=
      (fun r t e => (by omega : 1 ≤ 2 * (3000 * 1481466 + 280 * r + 280 * t + 80 * e))) _ _ _
    have hW : (weight f : ℤ) = 2 * (3000 * 1481466 + 280 * ((regular f).card : ℤ) + 280 * ((three f).card : ℤ) + 80 * ((excTwo f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1481466 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 20971 := by omega
  have hEC : ((excTwo f).card : ℤ) ≤ 71152 := by exact_mod_cast hexc
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) := by positivity
  change _ - _ + 2 * (3000 : ℤ) * ((Az.card : ℤ) - (1481466 : ℕ)) ≤ (26483440 : ℕ)
  push_cast at sumL hG ⊢; linarith only [wI, sumL, hG, hEC, hFitExc]

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      (count f.k 0 : ℤ) * localCost q T H 3000 0 +
      (count f.k 1 : ℤ) * localCost q T H 3000 1 +
      (exceptionalCount f : ℤ) * localCost q T H 3080 2 +
      ((regular f).card : ℤ) * localCost q T H 3280 2 +
      (count f.k 3 : ℤ) * localCost q T H 3280 3 := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := excTwo f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 3000 0 else 0) +
      (if i ∈ s1 then localCost q T H 3000 1 else 0) +
      (if i ∈ s2e then localCost q T H 3080 2 else 0) +
      (if i ∈ s2r then localCost q T H 3280 2 else 0) +
      (if i ∈ s3 then localCost q T H 3280 3 else 0) := by
    intro i; have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notexc (h : f.k i ≠ 2) : i ∉ excTwo f := fun he => h (Finset.mem_filter.mp he).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, primaryDepth]
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, primaryDepth]
    · have nt := notthree (by decide)
      by_cases hex : exceptional f i
      · have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 hex
        have he : i ∈ excTwo f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        simp [s0, s1, s2e, s2r, s3, hki, nr, he, nt, primaryDepth]
      · have hr : i ∈ regular f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        have he : i ∉ excTwo f := fun h => hex (Finset.mem_filter.mp h).2.2
        simp [s0, s1, s2e, s2r, s3, hki, hr, he, nt, primaryDepth]
    · have nr := notreg (by decide); have ne := notexc (by decide)
      have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, ht, primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  unfold count; rw [excTwo_card_eq]

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J → ℕ) :
    (∑ i : J, ((f i : ℤ) - (g i : ℤ))) = (((∑ i : J, f i) : ℕ) : ℤ) - (((∑ i : J, g i) : ℕ) : ℤ) := by
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]

private theorem enum_finset {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card → J, (∀ r, reg r ∈ S) ∧ ∀ i ∈ S, ∃ r, reg r = i := by
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 3280 ∧ missDepth f i = 280 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  have ne : i ∉ excTwo f := fun he => fibre.2 (Finset.mem_filter.mp he).2.2
  refine ⟨fibre.1, fibre.2, ?_, ?_⟩
  · simp [primaryDepth, h, nt, ne]
  · simp [missDepth, h, ne]

private theorem exc_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ excTwo f) : f.k i = 2 ∧ exceptional f i ∧ missDepth f i = 80 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 fibre.2
  exact ⟨fibre.1, fibre.2, by simp [missDepth, nr, h]⟩

private theorem exc_tail {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ excTwo f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 2 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (X : Fibre K) ^ 3 * L := by
  obtain ⟨k, ex, _⟩ := exc_site f i hi
  obtain ⟨L, n, b, e⟩ := exceptional_fibre f height i ex
  rw [k] at b e; exact ⟨L, n, b, e⟩

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 4000 := by
  unfold primaryDepth; split_ifs <;> omega

private theorem partition_counts {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 ∧
    (three f).card = count f.k 3 := by
  classical
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card; intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  refine ⟨?_, h3⟩
  have hec : exceptionalCount f = count f.k 2 - (regular f).card := rfl
  exact (fun a b c d r e (h1 : 2097152 = a + b + c + d) (h2 : r ≤ c) (h3 : e = c - r) =>
    (by omega : a + b + d + r + e = 2097152)) _ _ _ _ _ _ sumk regs hec

private theorem three_mem {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) {i : I} (hi : i ∈ three f) :
    f.k i = 3 := (Finset.mem_filter.mp hi).2

attribute [local irreducible] excTwo regular three count exceptionalCount

private theorem hT_aux {q H : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) : H ≤ 80000000 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem wf_le_weight_aux {wf r t e : ℕ} (h : wf ≤ 5542191) :
    wf ≤ 2 * (3000 * 1481466 + 280 * r + 280 * t + 80 * e) - 1 := by omega

private theorem sr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hseed : h + 5 * q ≤ H) :
    q * (8580 + 720) + h * 720 ≤ 80000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem cr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hseed : h + 5 * q ≤ H) :
    q * (8580 + 720 - 5) + h * 719 ≤ 80000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem nr_eq_aux {a b d r e : ℕ} (h : a + b + d + r + e = 2097152) :
    (r : ℤ) = 2097152 - (a : ℤ) - (b : ℤ) - (d : ℤ) - (e : ℤ) := by omega

private theorem r1_bound_aux {q pd : ℕ} (hq : q = 1 ∨ q = 2) (hd : pd ≤ 4000) :
    q * (720 + 2 * pd) ≤ 80000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem r2_bound_aux {q H pd k : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : pd ≤ 4000) :
    q * (719 + 2 * (pd - k)) ≤ 80000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem upper_bound_aux {q H d : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q)
    (h1 : d ≤ 80000000 * q + 720 * H) : d ≤ 80028800 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem card_tests_congr {a b : ℕ} (h : a = b) (s v J T : ℕ) :
    Fintype.card (B6402RegularSystem.Tests a s v J T) =
    Fintype.card (B6402RegularSystem.Tests b s v J T) := by cases h; rfl

private theorem card_graded_congr {W₁ W₂ : ℕ} (h : W₁ = W₂) (w s q T J d h₀ : ℕ) :
    Fintype.card (GradedSlots w W₁ s q T J d h₀) =
    Fintype.card (GradedSlots w W₂ s q T J d h₀) := by cases h; rfl

theorem payment_of_affine_H40 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5542191) (n3 : (three f).card ≤ 23717)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (pass : AffinePassH40 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (200000000000000000 * q + 2097152 * (40 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 80000000 * q
  have height : H ≤ 40 * q := window.height.le
  have hT : H ≤ T := hT_aux hq height
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  have hexc : (excTwo f).card ≤ 71152 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨part, h3⟩ := partition_counts f kcap
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (exceptionalCount f) := by
    unfold weight; have hA : A = 1481466 := rfl
    rw [hA, h3, excTwo_card_eq]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (8580 + 720) + 720 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have hWF_le : f.WF ≤ weight f := by
    unfold weight; have hA : A = 1481466 := rfl; rw [hA]
    exact wf_le_weight_aux hi
  have roomC : 1048575 * (8580 + 720 - 5) + 719 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this
    apply Int.ofNat_le.mp; push_cast [Nat.cast_sub hWF_le]; linarith only [this]
  have sr : q * (8580 + 720) + h * 720 ≤ T + 1 := sr_bound_aux hq height hseed
  have cr : q * (8580 + 720 - 5) + h * 719 ≤ T - H + 1 := cr_bound_aux hq height hseed
  have lowG : rectangleDimension 1048575 (weight f) 720 q T 8580 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 720 q T 8580 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 720 q T 8580 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 720 q T 8580 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    dsimp only [sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), cofactor_moments,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := raw_margin_positive_H40 q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) :=
    nr_eq_aux part
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 720 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 719 q (T - H)) := by
    have hd := depth_le f i
    have r1 : q * (720 + 2 * primaryDepth f i) ≤ T + 1 := r1_bound_aux hq hd
    have r2 : q * (719 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := r2_bound_aux hq height hd
    have a := seeds_exact (primaryDepth f i) 720 q T r1
    have b := seeds_exact (primaryDepth f i - f.k i) 719 q (T - H) r2
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have budget : rectangleDimension 1048575 (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 3280 720 280 8580) * ((T : ℤ) + 720 * H + 1) +
        (exceptionalCount f : ℤ) * (134320 * ((T : ℤ) + 1) + 644120760 * H)) <
      rectangleDimension 1048575 (weight f) 720 q T 8580 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 3280 720 280 8580 (T + 720 * H)) : ℤ) =
      (feeRows 3280 720 280 8580 : ℤ) * ((T : ℤ) + 720 * H + 1) := by
    rw [B6402RegularSystem.card_tests 3280 720 280 8580 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have td := (tail_debt (excTwo f).card T H hT).trans_eq (by rw [excTwo_card_eq])
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 720 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3280 720 280 8580 (T + 720 * H)) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 720 9300 T H (fun _ => 80)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 720 q T 8580 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 719 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 720 9300 T H (fun _ => 80) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp
    push_cast
    rw [rr]
    push_cast at budget td ⊢
    linarith only [lowG, highG, budget, td]
  obtain ⟨r, rmem, ronto⟩ := enum_finset (regular f)
  obtain ⟨e, emem, eonto⟩ := enum_finset (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := regular_site f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 720 q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 720 280 8580 (T + 720 * H))) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 720 9300 T H (fun _ => 80)) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 719 q (T - mixed q f.F) 8576 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 720 q T 8580 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 719 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 720 9300 T H (fun _ => 80) (fun _ => 2)) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 720 280 8580 (T + 720 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3280 720 280 8580 (T + 720 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 720 280 8580 (T + 720 * H)) =
          Fintype.card (B6402RegularSystem.Tests 3280 720 280 8580 (T + 720 * H)) :=
        fun j => card_tests_congr (facts j).2.2.1 _ _ _ _
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    have gc : Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 719 q (T - mixed q f.F) 8576 d.natDegree h) =
        Fintype.card (GradedSlots wY (weight f - f.WF) 719 q (T - H) 8576 d.natDegree h) :=
      card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ (280 : ℕ) = 280 := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ 280 = missDepth f i) ∨ (∃ j, e j = i ∧ 80 = missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (regular_site f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site f i he).2.2.symm⟩
    · simp [missDepth, hr, he] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := interpolate_cleared
    (J := 8580) (JB := 9300) (by decide : 1 < wY) (by decide) hT (Or.inr (by decide))
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 280 f.k (primaryDepth f) (missDepth f)
    (fun _ => 280) (fun _ => 80) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => by decide) Ln (fun _ => by decide) Lb Lf num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 80028800 * q :=
    upper_bound_aux hq height (sc j a)
  have qw : weightedSupportDegree Q wY ≤ 12148866079 := cleaned_weight hi n3 hexc wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨dz⟩ := native z hz; intro i hi'; rw [← dz.fitSet]; apply dz.forcedFits i; rw [dz.orders]; exact three_mem f hi'
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨dz⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := dz.message ▸ dz.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← dz.message, ← dz.contact]; unfold B6407Table4Common.KerD45Data.F; exact dz.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← dz.fitSet, dz.fullFits, dz.message, dz.received]
    have many : A ≤ (Az z).card := dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (uniform_load f (Az z) many (forced z hzS))
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 26483440 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
  let cost := 200000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 3000 11460 (80028800 * q) 12148866079 26483440
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost

end ProximityPrize.SubmissionBinaryLower.B6418CrossDirectShear

-- ============================================================================
-- Section 2: Unconditional `64.18` `CrossDirect` Closure (`720/720` for q=1,2!)
-- ============================================================================
namespace ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418CrossDirectCuts

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def ExtR1 (x : ℕ→ℚ) : Prop := (137152119:ℚ) + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (11040:ℚ)*x 6 + (-560:ℚ)*x 7 < 0
def ExtR2 (x : ℕ→ℚ) : Prop := (142394994:ℚ) + (-1:ℚ)*x 2 + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (11040:ℚ)*x 6 + (-560:ℚ)*x 7 < 0
def ExtQ1Lo (x : ℕ→ℚ) : Prop := (-982422297385808099218762:ℚ) + (177898585300154348:ℚ)*x 2 + (482751154800452556:ℚ)*x 4 + (241367809125138856:ℚ)*x 5 + (-192309215935519136:ℚ)*x 6 + (582159056360:ℚ)*x 7 ≤ 0
def ExtQ1Hi (x : ℕ→ℚ) : Prop := (-982412198537564758411498:ℚ) + (177898567021214546:ℚ)*x 2 + (482752056481741874:ℚ)*x 4 + (241368735608200274:ℚ)*x 5 + (-192267887665847912:ℚ)*x 6 + (1533442233680:ℚ)*x 7 ≤ 0
def ExtQ2Lo (x : ℕ→ℚ) : Prop := (-1964844593772189943235870:ℚ) + (355797170419329094:ℚ)*x 2 + (965502309109797310:ℚ)*x 4 + (482735618004732010:ℚ)*x 5 + (-384618431675400568:ℚ)*x 6 + (1164318112720:ℚ)*x 7 ≤ 0
def ExtQ2Hi (x : ℕ→ℚ) : Prop := (-1964824396075703261621342:ℚ) + (355797133861449490:ℚ)*x 2 + (965504112472375946:ℚ)*x 4 + (482737470970854846:ℚ)*x 5 + (-384535775136058120:ℚ)*x 6 + (3066884467360:ℚ)*x 7 ≤ 0
def H16ExtPF (x : ℕ→ℚ) : Prop := ExtR1 x ∨ ExtR2 x ∨ ExtQ1Lo x ∨ ExtQ1Hi x ∨ ExtQ2Lo x ∨ ExtQ2Hi x

theorem H16Ext_pf_of_not_encoded {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (hw : x 2 = wf) (h4 : x 4 = n₀) (h5 : x 5 = n₁) (h6 : x 6 = n₃) (h7 : x 7 = exc)
    (no : ¬ B6412H16Total.EncodedPass wf n₀ n₁ n₃ exc) : H16ExtPF x := by
  by_contra h; apply no; unfold H16ExtPF at h; push_neg at h
  obtain ⟨h1, h2, h3, h4', h5', h6'⟩ := h
  unfold ExtR1 at h1; unfold ExtR2 at h2; unfold ExtQ1Lo at h3; unfold ExtQ1Hi at h4'; unfold ExtQ2Lo at h5'; unfold ExtQ2Hi at h6'
  rw [h4, h5, h6, h7] at h1; rw [hw, h4, h5, h6, h7] at h2 h3 h4' h5' h6'
  have hr1 : (0 : ℚ) ≤ ((137152119 - 560 * (n₀ + n₁ + exc) + 11040 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h1]
  have hr2 : (0 : ℚ) ≤ ((142394994 - wf - 560 * (n₀ + n₁ + exc) + 11040 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h2]
  refine ⟨by exact_mod_cast hr1, by exact_mod_cast hr2, ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl | rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;> linarith only [h3, h4', h5', h6']

def CD0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def CD1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def CD2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def CD3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def CD4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 71152
def CD5 (x : ℕ→ℚ) : Prop := x 2 = x 1 + 5242874
def CD6 (x : ℕ→ℚ) : Prop := x 3 = x 4 + x 5
def CD7 (x : ℕ→ℚ) : Prop := x 1 + 2 * x 3 < 421270
def CD8 (x : ℕ→ℚ) : Prop := x 8 ≤ x 1
def CD9 (x : ℕ→ℚ) : Prop := x 9 + 2 ≤ x 1
def CD10 (x : ℕ→ℚ) : Prop := 0 ≤ x 12
def CD11 (x : ℕ→ℚ) : Prop := x 10 + x 12 + 5 ≤ 2 * x 1
def CD12 (x : ℕ→ℚ) : Prop := 2 * x 13 + x 12 + 3 ≤ 2 * x 1
def CD13 (x : ℕ→ℚ) : Prop := x 13 = x 15 + 2 * x 16
def CD14 (x : ℕ→ℚ) : Prop := 524288 - x 21 - x 17 ≤ x 22
def CD15 (x : ℕ→ℚ) : Prop := 4 * x 17 + 2 * x 18 ≤ x 15
def CD16 (x : ℕ→ℚ) : Prop := x 20 = x 18 + 2 * x 16
def CD17 (x : ℕ→ℚ) : Prop := 524288 + x 15 + x 16 - x 11 / 2 ≤ x 22
def CD18 (x : ℕ→ℚ) : Prop := 3 * (1048576 + x 13 - x 11) + 18 * x 22 ≤ 18 * x 10 + 4 * x 8 + 6 * x 18 + 60 * x 3 - 72 * x 6
def CDP102 (x : ℕ→ℚ) : Prop := 3 * x 1 + 4 * x 3 ≤ 1048575
def CDP100 (x : ℕ→ℚ) : Prop := 0 ≤ x 1
def CDP101 (x : ℕ→ℚ) : Prop := x 2 ≤ 5542191
def CDP106 (x : ℕ→ℚ) : Prop := x 2 - 2 * x 6 ≤ 5518542
def CDP701 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 20971)
def CDC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def CDC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def CDF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def CDF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def CDF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def CDP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def CDP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def CDS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def CDS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def CD_R0 (x : ℕ→ℚ) : Prop := (311453619:ℚ) + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (-400:ℚ)*x 7 + (-720:ℚ)*x 23 < 0
def CD_R1 (x : ℕ→ℚ) : Prop := (311453620:ℚ) + (-1:ℚ)*x 1 + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (-400:ℚ)*x 7 + (-719:ℚ)*x 23 < 0
def CD_Q1C0 (x : ℕ→ℚ) : Prop := (-132824559302559095910:ℚ) + (493663456428008:ℚ)*x 1 + (1298347163208196:ℚ)*x 4 + (649067489557156:ℚ)*x 5 + (-577979278312236:ℚ)*x 6 + (19732806640360:ℚ)*x 7 + (-20733713985360:ℚ)*x 23 ≤ 0
def CD_Q1C1 (x : ℕ→ℚ) : Prop := (-132813866413711366150:ℚ) + (493663240437688:ℚ)*x 1 + (1298351705072726:ℚ)*x 4 + (649072315492886:ℚ)*x 5 + (-577936347998096:ℚ)*x 6 + (19704350600160:ℚ)*x 7 + (-20735886737760:ℚ)*x 23 ≤ 0
def CD_Q1C2 (x : ℕ→ℚ) : Prop := (-132821253240741587950:ℚ) + (493661067685288:ℚ)*x 1 + (1298356785392726:ℚ)*x 4 + (649077395812886:ℚ)*x 5 + (-577936347998096:ℚ)*x 6 + (19707979400160:ℚ)*x 7 + (-20731532160960:ℚ)*x 23 ≤ 0
def CD_Q2C0 (x : ℕ→ℚ) : Prop := (-265649116945927752834:ℚ) + (987326906684864:ℚ)*x 1 + (2596694310186630:ℚ)*x 4 + (1298134971000870:ℚ)*x 5 + (-1155958549399268:ℚ)*x 6 + (39465613034160:ℚ)*x 7 + (-41467427711520:ℚ)*x 23 ≤ 0
def CD_Q2C1 (x : ℕ→ℚ) : Prop := (-265627731168232293314:ℚ) + (987326474704224:ℚ)*x 1 + (2596703393915690:ℚ)*x 4 + (1298144622872330:ℚ)*x 5 + (-1155872688770988:ℚ)*x 6 + (39408700953760:ℚ)*x 7 + (-41471773216320:ℚ)*x 23 ≤ 0
def CD_Q2C2 (x : ℕ→ℚ) : Prop := (-265642504822292736914:ℚ) + (987322129199424:ℚ)*x 1 + (2596713554555690:ℚ)*x 4 + (1298154783512330:ℚ)*x 5 + (-1155872688770988:ℚ)*x 6 + (39415958553760:ℚ)*x 7 + (-41463064062720:ℚ)*x 23 ≤ 0
def CD_FailQ1 (x : ℕ→ℚ) : Prop := CD_R0 x ∨ CD_R1 x ∨ CD_Q1C0 x ∨ CD_Q1C1 x ∨ CD_Q1C2 x
def CD_FailQ2 (x : ℕ→ℚ) : Prop := CD_R0 x ∨ CD_R1 x ∨ CD_Q2C0 x ∨ CD_Q2C1 x ∨ CD_Q2C2 x

structure CrossDirectRows6418 (x : ℕ→ℚ) : Prop where
  cd0 : CD0 x
  cd1 : CD1 x
  cd2 : CD2 x
  cd3 : CD3 x
  cd4 : CD4 x
  cd5 : CD5 x
  cd6 : CD6 x
  cd7 : CD7 x
  cd8 : CD8 x
  cd9 : CD9 x
  cd10 : CD10 x
  cd11 : CD11 x
  cd12 : CD12 x
  cd13 : CD13 x
  cd14 : CD14 x
  cd15 : CD15 x
  cd16 : CD16 x
  cd17 : CD17 x
  cd18 : CD18 x
  cdp102 : CDP102 x
  cdp100 : CDP100 x
  cdp101 : CDP101 x
  cdp106 : CDP106 x
  cdp701 : CDP701 x

def CompanionUpper (x : ℕ→ℚ) : Prop := CDC1 x ∨ CDC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := CDF1 x ∨ CDF2 x ∨ CDF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := CDP1 x ∨ CDP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := CDS1 x ∨ CDS2 x

private theorem cdQ1_cut0 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD4 x) (h5 : CD6 x) (h6 : CD7 x) (h7 : CD10 x) (h8 : CDP100 x) (h9 : CDP101 x) (h10 : CDP701 x) (h11 : CD_R0 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD4 at h4; unfold CD6 at h5; unfold CD7 at h6; unfold CD10 at h7; unfold CDP100 at h8; unfold CDP101 at h9; unfold CDP701 at h10; unfold CD_R0 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cdQ1_cut1 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD4 x) (h5 : CD6 x) (h6 : CD7 x) (h7 : CD10 x) (h8 : CDP100 x) (h9 : CDP101 x) (h10 : CDP701 x) (h11 : CD_R1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD4 at h4; unfold CD6 at h5; unfold CD7 at h6; unfold CD10 at h7; unfold CDP100 at h8; unfold CDP101 at h9; unfold CDP701 at h10; unfold CD_R1 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cdQ1_cut2 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C0 x) (h17 : CDC1 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C0 at h16; unfold CDC1 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut3 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C0 x) (h17 : CDC1 x) (h18 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C0 at h16; unfold CDC1 at h17; unfold CDF2 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut4 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q1C0 x) (h18 : CDC1 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q1C0 at h17; unfold CDC1 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut5 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C0 x) (h17 : CDC2 x) (h18 : CDF1 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut6 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C0 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C0 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut7 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C0 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C0 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS2 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut8 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C0 x) (h17 : CDC2 x) (h18 : CDF2 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C0 at h16; unfold CDC2 at h17; unfold CDF2 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut9 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q1C0 x) (h18 : CDC2 x) (h19 : CDF3 x) (h20 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q1C0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; unfold CDP1 at h20; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
private theorem cdQ1_cut10 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C1 x) (h17 : CDC1 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C1 at h16; unfold CDC1 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut11 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C1 x) (h17 : CDC1 x) (h18 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C1 at h16; unfold CDC1 at h17; unfold CDF2 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut12 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q1C1 x) (h18 : CDC1 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q1C1 at h17; unfold CDC1 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut13 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C1 x) (h17 : CDC2 x) (h18 : CDF1 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut14 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C1 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C1 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut15 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C1 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C1 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS2 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut16 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C1 x) (h17 : CDC2 x) (h18 : CDF2 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C1 at h16; unfold CDC2 at h17; unfold CDF2 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut17 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q1C1 x) (h18 : CDC2 x) (h19 : CDF3 x) (h20 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q1C1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; unfold CDP1 at h20; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
private theorem cdQ1_cut18 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C2 x) (h17 : CDC1 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C2 at h16; unfold CDC1 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut19 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C2 x) (h17 : CDC1 x) (h18 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C2 at h16; unfold CDC1 at h17; unfold CDF2 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ1_cut20 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q1C2 x) (h18 : CDC1 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q1C2 at h17; unfold CDC1 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut21 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C2 x) (h17 : CDC2 x) (h18 : CDF1 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C2 at h16; unfold CDC2 at h17; unfold CDF1 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut22 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C2 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C2 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut23 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C2 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C2 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS2 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut24 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q1C2 x) (h17 : CDC2 x) (h18 : CDF2 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q1C2 at h16; unfold CDC2 at h17; unfold CDF2 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ1_cut25 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q1C2 x) (h18 : CDC2 x) (h19 : CDF3 x) (h20 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q1C2 at h17; unfold CDC2 at h18; unfold CDF3 at h19; unfold CDP1 at h20; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
theorem exclude_cross_direct_q1_6418 (x : ℕ→ℚ) (z : CrossDirectRows6418 x)
    (fp : H16ExtPF x) (sh : CD_FailQ1 x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp | fp | fp | fp | fp | fp <;> rcases sh with sh | sh | sh | sh | sh <;> rcases hc with hc | hc <;> rcases hf with hf | hf | hf <;> rcases hp with hp | hp <;> rcases hs with hs | hs
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ1_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ1_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs

private theorem cdQ2_cut0 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD4 x) (h5 : CD6 x) (h6 : CD7 x) (h7 : CD10 x) (h8 : CDP100 x) (h9 : CDP101 x) (h10 : CDP701 x) (h11 : CD_R0 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD4 at h4; unfold CD6 at h5; unfold CD7 at h6; unfold CD10 at h7; unfold CDP100 at h8; unfold CDP101 at h9; unfold CDP701 at h10; unfold CD_R0 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cdQ2_cut1 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD4 x) (h5 : CD6 x) (h6 : CD7 x) (h7 : CD10 x) (h8 : CDP100 x) (h9 : CDP101 x) (h10 : CDP701 x) (h11 : CD_R1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD4 at h4; unfold CD6 at h5; unfold CD7 at h6; unfold CD10 at h7; unfold CDP100 at h8; unfold CDP101 at h9; unfold CDP701 at h10; unfold CD_R1 at h11; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
private theorem cdQ2_cut2 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C0 x) (h17 : CDC1 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C0 at h16; unfold CDC1 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut3 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C0 x) (h17 : CDC1 x) (h18 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C0 at h16; unfold CDC1 at h17; unfold CDF2 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut4 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q2C0 x) (h18 : CDC1 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q2C0 at h17; unfold CDC1 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut5 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C0 x) (h17 : CDC2 x) (h18 : CDF1 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C0 at h16; unfold CDC2 at h17; unfold CDF1 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut6 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C0 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C0 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut7 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C0 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C0 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS2 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut8 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C0 x) (h17 : CDC2 x) (h18 : CDF2 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C0 at h16; unfold CDC2 at h17; unfold CDF2 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut9 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q2C0 x) (h18 : CDC2 x) (h19 : CDF3 x) (h20 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q2C0 at h17; unfold CDC2 at h18; unfold CDF3 at h19; unfold CDP1 at h20; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
private theorem cdQ2_cut10 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C1 x) (h17 : CDC1 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C1 at h16; unfold CDC1 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut11 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C1 x) (h17 : CDC1 x) (h18 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C1 at h16; unfold CDC1 at h17; unfold CDF2 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut12 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q2C1 x) (h18 : CDC1 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q2C1 at h17; unfold CDC1 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut13 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C1 x) (h17 : CDC2 x) (h18 : CDF1 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C1 at h16; unfold CDC2 at h17; unfold CDF1 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut14 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C1 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C1 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut15 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C1 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C1 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS2 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut16 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C1 x) (h17 : CDC2 x) (h18 : CDF2 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C1 at h16; unfold CDC2 at h17; unfold CDF2 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut17 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q2C1 x) (h18 : CDC2 x) (h19 : CDF3 x) (h20 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q2C1 at h17; unfold CDC2 at h18; unfold CDF3 at h19; unfold CDP1 at h20; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
private theorem cdQ2_cut18 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C2 x) (h17 : CDC1 x) (h18 : CDF1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C2 at h16; unfold CDC1 at h17; unfold CDF1 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut19 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C2 x) (h17 : CDC1 x) (h18 : CDF2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C2 at h16; unfold CDC1 at h17; unfold CDF2 at h18; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
private theorem cdQ2_cut20 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q2C2 x) (h18 : CDC1 x) (h19 : CDF3 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q2C2 at h17; unfold CDC1 at h18; unfold CDF3 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut21 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C2 x) (h17 : CDC2 x) (h18 : CDF1 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C2 at h16; unfold CDC2 at h17; unfold CDF1 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut22 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C2 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C2 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut23 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD12 x) (h9 : CD13 x) (h10 : CD16 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C2 x) (h17 : CDC2 x) (h18 : CDP2 x) (h19 : CDS2 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD12 at h8; unfold CD13 at h9; unfold CD16 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C2 at h16; unfold CDC2 at h17; unfold CDP2 at h18; unfold CDS2 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut24 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD10 x) (h7 : CD11 x) (h8 : CD13 x) (h9 : CD14 x) (h10 : CD15 x) (h11 : CD17 x) (h12 : CD18 x) (h13 : CDP100 x) (h14 : CDP101 x) (h15 : CDP701 x) (h16 : CD_Q2C2 x) (h17 : CDC2 x) (h18 : CDF2 x) (h19 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD10 at h6; unfold CD11 at h7; unfold CD13 at h8; unfold CD14 at h9; unfold CD15 at h10; unfold CD17 at h11; unfold CD18 at h12; unfold CDP100 at h13; unfold CDP101 at h14; unfold CDP701 at h15; unfold CD_Q2C2 at h16; unfold CDC2 at h17; unfold CDF2 at h18; unfold CDP1 at h19; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19]
private theorem cdQ2_cut25 (x : ℕ→ℚ) (h0 : CD0 x) (h1 : CD1 x) (h2 : CD2 x) (h3 : CD3 x) (h4 : CD6 x) (h5 : CD8 x) (h6 : CD9 x) (h7 : CD10 x) (h8 : CD11 x) (h9 : CD13 x) (h10 : CD14 x) (h11 : CD15 x) (h12 : CD17 x) (h13 : CD18 x) (h14 : CDP100 x) (h15 : CDP101 x) (h16 : CDP701 x) (h17 : CD_Q2C2 x) (h18 : CDC2 x) (h19 : CDF3 x) (h20 : CDP1 x) : False := by unfold CD0 at h0; unfold CD1 at h1; unfold CD2 at h2; unfold CD3 at h3; unfold CD6 at h4; unfold CD8 at h5; unfold CD9 at h6; unfold CD10 at h7; unfold CD11 at h8; unfold CD13 at h9; unfold CD14 at h10; unfold CD15 at h11; unfold CD17 at h12; unfold CD18 at h13; unfold CDP100 at h14; unfold CDP101 at h15; unfold CDP701 at h16; unfold CD_Q2C2 at h17; unfold CDC2 at h18; unfold CDF3 at h19; unfold CDP1 at h20; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
theorem exclude_cross_direct_q2_6418 (x : ℕ→ℚ) (z : CrossDirectRows6418 x)
    (fp : H16ExtPF x) (sh : CD_FailQ2 x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  rcases fp with fp | fp | fp | fp | fp | fp <;> rcases sh with sh | sh | sh | sh | sh <;> rcases hc with hc | hc <;> rcases hf with hf | hf | hf <;> rcases hp with hp | hp <;> rcases hs with hs | hs
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut0 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut1 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd4 z.cd6 z.cd7 z.cd10 z.cdp100 z.cdp101 z.cdp701 sh
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut2 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut3 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut4 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut5 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut8 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut9 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut6 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut7 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut10 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut11 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut12 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut13 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut16 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut17 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut14 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut15 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut18 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut19 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut20 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut21 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut24 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut25 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd9 z.cd10 z.cd11 z.cd13 z.cd14 z.cd15 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hf hp
  · exact cdQ2_cut22 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs
  · exact cdQ2_cut23 x z.cd0 z.cd1 z.cd2 z.cd3 z.cd6 z.cd8 z.cd10 z.cd11 z.cd12 z.cd13 z.cd16 z.cd17 z.cd18 z.cdp100 z.cdp101 z.cdp701 sh hc hp hs

theorem affine_pass_H40_of_cross_direct_6418 (q : ℕ) (hq : q = 1 ∨ q = 2)
    (x : ℕ→ℚ) (z : CrossDirectRows6418 x) (t n₀ n₁ n₃ E tau : ℤ)
    (e1 : x 1 = t) (e4 : x 4 = n₀) (e5 : x 5 = n₁) (e6 : x 6 = n₃) (e7 : x 7 = E) (e23 : x 23 = tau)
    (fp : H16ExtPF x) (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) :
    B6418CrossDirectShear.AffinePassH40 q t n₀ n₁ n₃ E tau := by
  by_contra hno
  unfold B6418CrossDirectShear.AffinePassH40 at hno
  push_neg at hno
  rcases hq with rfl | rfl
  · apply exclude_cross_direct_q1_6418 x z fp ?_ hc hf hp hs
    by_contra hok; unfold CD_FailQ1 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold CD_R0 at r0; unfold CD_R1 at r1; unfold CD_Q1C0 at c0; unfold CD_Q1C1 at c1; unfold CD_Q1C2 at c2
    rw [e4, e5, e7, e23] at r0; rw [e1, e4, e5, e7, e23] at r1; rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    have hr0 : 1048575 * (8580 + 720) + 720 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8580 + 720 - 5) + 719 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6418CrossDirectShear.encodedCorner 1 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6418CrossDirectShear.encodedCorner 1 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6418CrossDirectShear.encodedCorner 1 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega
  · apply exclude_cross_direct_q2_6418 x z fp ?_ hc hf hp hs
    by_contra hok; unfold CD_FailQ2 at hok; push_neg at hok
    obtain ⟨r0, r1, c0, c1, c2⟩ := hok
    unfold CD_R0 at r0; unfold CD_R1 at r1; unfold CD_Q2C0 at c0; unfold CD_Q2C1 at c1; unfold CD_Q2C2 at c2
    rw [e4, e5, e7, e23] at r0; rw [e1, e4, e5, e7, e23] at r1; rw [e1, e4, e5, e6, e7, e23] at c0 c1 c2
    have hr0 : 1048575 * (8580 + 720) + 720 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8580 + 720 - 5) + 719 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6418CrossDirectShear.encodedCorner 2 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6418CrossDirectShear.encodedCorner 2 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6418CrossDirectShear.encodedCorner 2 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418CrossDirectCuts

