import ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418PTH16Ext
import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BandTiltPayment6412
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreaker6418
import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerTerminalLocal6418
import ProximityPrize.SubmissionBinaryLower.BetaKernel6410Models
import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407

set_option Elab.async false
set_option linter.unusedVariables false

/-! # `64.18` Wall #2b Breaker: Uniform `GradedShear` + Order-2 Exceptional Tail (`B6418CrossDirectShear`)
Parameters: `base=3000, s=720, reg=280, v_exc=80 (d_tail=2), b3=280, J=8584, T1=2800000000, H≤40*q`.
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

private theorem sourcePrefix721 : affineMoments 1048575 720 8584 721 = ![260281,124934880,0,131003529328560,70774656719754540,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix8585 : affineMoments 1048575 720 8584 8585 = ![5926293,26486057676,0,27772615826795460,159291803317194262020,0,0,0] := by
  apply extendPairReceipt 1048575 720 8584 721 3932 0 720 0 721 0 0 (by decide) _ _ sourcePrefix721
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix9305 : affineMoments 1048575 720 8584 9305 = ![6185493,28773368316,62337840,30171032456717340,180464460693143967480,584649024700287540,557565322800,22457304240] := by
  apply extendPairReceipt 1048575 720 8584 8585 360 1 719 2 719 2 (-2) (by decide) _ _ sourcePrefix8585
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source_moments : affineMoments 1048575 720 8584 9305 = ![6185493,28773368316,62337840,30171032456717340,180464460693143967480,584649024700287540,557565322800,22457304240] := sourcePrefix9305

private theorem cofactorPrefix720 : affineMoments 1048575 719 8580 720 = ![259560,124415760,0,130459193334120,70382734803757740,0,0,0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix8580 : affineMoments 1048575 719 8580 8580 = ![5914830,26418595590,0,27701876776919640,158792986830809427270,0,0,0] := by
  apply extendPairReceipt 1048575 719 8580 720 3930 0 719 0 720 0 0 (by decide) _ _ cofactorPrefix720
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix8581 : affineMoments 1048575 719 8580 8581 = ![5915549,26424764610,0,27708345456808019,158848488104251719090,0,0,0] := by
  rw [show 8581 = 8580 + 1 by decide, momentsNext, cofactorPrefix8580]
  decide +kernel

private theorem cofactorPrefix9299 : affineMoments 1048575 719 8580 9299 = ![6174029,28704600931,62077921,30098924703202514,179941576165147230376,581918126830744186,554960932979,22332370799] := by
  apply extendPairReceipt 1048575 719 8580 8581 359 1 719 2 717 2 (-2) (by decide) _ _ cofactorPrefix8581
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix9300 : affineMoments 1048575 719 8580 9300 = ![6174030,28704610230,62078640,30098934453900720,179941666836889847970,581925137582754300,554967618960,22332887760] := by
  rw [show 9300 = 9299 + 1 by decide, momentsNext, cofactorPrefix9299]
  decide +kernel

theorem cofactor_moments : affineMoments 1048575 719 8580 9300 = ![6174030,28704610230,62078640,30098934453900720,179941666836889847970,581925137582754300,554967618960,22332887760] := cofactorPrefix9300

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true,158,1593594864,488,758,432053,1605770215,1593641217*q,0,0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3000 11464 12151382319 27099439 q (2800028800 * q)
      (4600000000000000000 * q) (priceWitness q) = true := by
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
    (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 9304 + 5 * i + 1)) = 644389400 := by
  decide +kernel

private theorem tail_debt (n T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 720 9304 T H (fun _ => 80)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 720 9304 T H (fun _ => 80) (fun _ => 2)) ≤
      n * (134320 * ((T : ℤ) + 1) + 644389400 * H) := by
  have single :
      (∑ i : Fin 80, (((testBox 720 9304 T H i.val).card : ℤ) - (auxBox 720 9304 T H 2 i.val).card)) ≤
        134320 * ((T : ℤ) + 1) + 644389400 * H := by
    have hsum : (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (9304 + 5 * (i : ℤ) + 1) * H)) =
        134320 * ((T : ℤ) + 1) + 644389400 * H := by
      have hsplit : (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (9304 + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range 80, ((720 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 9304 + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold testBox auxBox; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 ≤ 9304 + 5 * i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((720 : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 720 9304 T H (fun _ => 80)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 80, ((testBox 720 9304 T H i.val).card : ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 720 9304 T H (fun _ => 80) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 80, ((auxBox 720 9304 T H 2 i.val).card : ℤ)) := by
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
  (10062721119 : ℤ) - 560 * (n₀ + n₁) - 400 * E

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 720 : ℤ) * (T + 1) - q * (localMoment m 720) -
    ((rankKerD (m - k) 719 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 719))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 2800000000 * q
  (W + 1) * ((T + 1) * 6185493 - q * 28773368316 - h * 62337840) -
    (T + 1) * 30171032456717340 + q * 180464460693143967480 + h * 584649024700287540 -
    tau * ((T + 1) * 62337840 - q * 557565322800 - h * 22457304240)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 2800000000 * q
  (W - WF + 2) * ((T - H + 1) * 6174030 - q * 28704610230 - h * 62078640) -
    (T - H + 1) * 30098934453900720 + q * 179941666836889847970 + h * 581925137582754300 -
    tau * ((T - H + 1) * 62078640 - q * 554967618960 - h * 22332887760)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 2800000000 * q
  n₀ * localCost q T H 3000 0 +
  n₁ * localCost q T H 3000 1 +
  nₑ * localCost q T H 3080 2 +
  nᵣ * localCost q T H 3280 2 +
  n₃ * localCost q T H 3280 3 +
  nᵣ * (feeRows 3280 720 280 8584) * ((T : ℤ) + 720 * H + 1) +
  nₑ * (134320 * ((T : ℤ) + 1) + 644389400 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def encodedCorner (q : ℕ) (idx : Fin 3) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  if q = 1 then
    match idx with
    | ⟨0, _⟩ => (-4662467576754483447652:ℤ)+17287255270693650*t+45443299830496996*n₀+22717629756845956*n₁-20224262150245996*n₃+692168025750600*E-725757712948560*tau
    | ⟨1, _⟩ => (-4662457036862868962062:ℤ)+17287255054602600*t+45443304372400726*n₀+22717634582820886*n₁-20224219163483856*n₃+692139567061600*E-725759885700960*tau
    | ⟨2, _⟩ => (-4662464381284649583862:ℤ)+17287252881850200*t+45443309452720726*n₀+22717639663140886*n₁-20224219163483856*n₃+692143195861600*E-725755531124160*tau
  else
    match idx with
    | ⟨0, _⟩ => (-9324935151843831817690:ℤ)+34574510535213270*t+90886599644764230*n₀+45435259505578470*n₁-40448524293269028*n₃+1384336051254000*E-1451515425637920*tau
    | ⟨1, _⟩ => (-9324914072060602846510:ℤ)+34574510103031170*t+90886608728571690*n₀+45435269157528330*n₁-40448438319744748*n₃+1384279133876000*E-1451519771142720*tau
    | ⟨2, _⟩ => (-9324928760904164090110:ℤ)+34574505757526370*t+90886618889211690*n₀+45435279318168330*n₁-40448438319744748*n₃+1384286391476000*E-1451511061989120*tau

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
  (1048575 * (8584 + 720) + 720 * tau ≤ affineWeight n₀ n₁ E) ∧
  (1048575 * (8584 + 720 - 5) + 719 * tau ≤ affineWeight n₀ n₁ E - (t + 5242874)) ∧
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
    ((2 * (3000 * 1481386 + 280 * nr + 280 * n₃ + 80 * E) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ E := by
  have pos : 1 ≤ 2 * (3000 * 1481386 + 280 * nr + 280 * n₃ + 80 * E) := by omega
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
  unfold weight; have hA : A = 1481386 := rfl; rw [hA] at many ⊢
  exact (fun a r t e (ha : 1481386 ≤ a) =>
    (by omega : 2 * (3000 * 1481386 + 280 * r + 280 * t + 80 * e) - 1 <
      a * (2 * 3000) + r * (2 * 280) + t * (2 * 280) + e * (2 * 80)))
    Az.card (regular f).card (three f).card (excTwo f).card many

private theorem order_at (k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (3000 + r + t + e) k 720 ≤ l + 2 * r) :
    (2 * 3000 : ℤ) + 2 * (t : ℤ) + 2 * (e : ℤ) + 720 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5544499) (n3 : (three f).card ≤ 25000) (hexc : (excTwo f).card ≤ 75002)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 720 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 12151382319 := by
  have hwf := f.lower; have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt hwf; unfold weight at wt; have hA : A = 1481386 := rfl; rw [hA] at wt
  exact (fun w wf nr nt ne (h1 : wf ≤ 5544499) (h2 : nt ≤ 25000) (h3 : ne ≤ 75002) (h4 : 1048574 ≤ wf)
      (h5 : w + 2 * 280 * nr ≤ 2 * (3000 * 1481386 + 280 * nr + 280 * nt + 80 * ne) - 1 + 720 * (wf - 1048574)) =>
      (by omega : w ≤ 12151382319))
    (weightedSupportDegree Q wY) f.WF (regular f).card (three f).card (excTwo f).card hi n3 hexc hwf wt

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 75002)
    (wt : weightedSupportDegree Q wY + 2 * 280 * (regular f).card ≤ weight f + 720 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 720 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 560 else 0))
    (gapHi : G_val f.WF f.k Az < 20972) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (3000 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 27099439 := by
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
      2 * (3000 * 1481386 + 280 * ((regular f).card : ℤ) + 280 * ((three f).card : ℤ) + 80 * ((excTwo f).card : ℤ)) - 1 + 720 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (3000 * 1481386 + 280 * (regular f).card + 280 * (three f).card + 80 * (excTwo f).card) :=
      (fun r t e => (by omega : 1 ≤ 2 * (3000 * 1481386 + 280 * r + 280 * t + 80 * e))) _ _ _
    have hW : (weight f : ℤ) = 2 * (3000 * 1481386 + 280 * ((regular f).card : ℤ) + 280 * ((three f).card : ℤ) + 80 * ((excTwo f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1481386 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 20971 := by omega
  have hEC : ((excTwo f).card : ℤ) ≤ 75002 := by exact_mod_cast hexc
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) := by positivity
  change _ - _ + 2 * (3000 : ℤ) * ((Az.card : ℤ) - (1481386 : ℕ)) ≤ (27099439 : ℕ)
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

private theorem hT_aux {q H : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) : H ≤ 2800000000 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem wf_le_weight_aux {wf r t e : ℕ} (h : wf ≤ 5544499) :
    wf ≤ 2 * (3000 * 1481386 + 280 * r + 280 * t + 80 * e) - 1 := by omega

private theorem sr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hseed : h + 5 * q ≤ H) :
    q * (8584 + 720) + h * 720 ≤ 2800000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem cr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hseed : h + 5 * q ≤ H) :
    q * (8584 + 720 - 5) + h * 719 ≤ 2800000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem nr_eq_aux {a b d r e : ℕ} (h : a + b + d + r + e = 2097152) :
    (r : ℤ) = 2097152 - (a : ℤ) - (b : ℤ) - (d : ℤ) - (e : ℤ) := by omega

private theorem r1_bound_aux {q pd : ℕ} (hq : q = 1 ∨ q = 2) (hd : pd ≤ 4000) :
    q * (720 + 2 * pd) ≤ 2800000000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem r2_bound_aux {q H pd k : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q) (hd : pd ≤ 4000) :
    q * (719 + 2 * (pd - k)) ≤ 2800000000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem upper_bound_aux {q H d : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 40 * q)
    (h1 : d ≤ 2800000000 * q + 720 * H) : d ≤ 2800028800 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem card_tests_congr {a b : ℕ} (h : a = b) (s v J T : ℕ) :
    Fintype.card (B6402RegularSystem.Tests a s v J T) =
    Fintype.card (B6402RegularSystem.Tests b s v J T) := by cases h; rfl

private theorem card_graded_congr {W₁ W₂ : ℕ} (h : W₁ = W₂) (w s q T J d h₀ : ℕ) :
    Fintype.card (GradedSlots w W₁ s q T J d h₀) =
    Fintype.card (GradedSlots w W₂ s q T J d h₀) := by cases h; rfl

theorem payment_of_affine_H40 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5544499) (n3 : (three f).card ≤ 25000)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972)
    (pass : AffinePassH40 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (4600000000000000000 * q + 2097152 * (40 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 2800000000 * q
  have height : H ≤ 40 * q := window.height.le
  have hT : H ≤ T := hT_aux hq height
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  have hexc : (excTwo f).card ≤ 75002 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨part, h3⟩ := partition_counts f kcap
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (exceptionalCount f) := by
    unfold weight; have hA : A = 1481386 := rfl
    rw [hA, h3, excTwo_card_eq]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (8584 + 720) + 720 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have hWF_le : f.WF ≤ weight f := by
    unfold weight; have hA : A = 1481386 := rfl; rw [hA]
    exact wf_le_weight_aux hi
  have roomC : 1048575 * (8584 + 720 - 5) + 719 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this
    apply Int.ofNat_le.mp; push_cast [Nat.cast_sub hWF_le]; linarith only [this]
  have sr : q * (8584 + 720) + h * 720 ≤ T + 1 := sr_bound_aux hq height hseed
  have cr : q * (8584 + 720 - 5) + h * 719 ≤ T - H + 1 := cr_bound_aux hq height hseed
  have lowG : rectangleDimension 1048575 (weight f) 720 q T 8584 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 720 q T 8584 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 720 q T 8584 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 720 q T 8584 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    dsimp only [sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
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
  have budget : rectangleDimension 1048575 (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 3280 720 280 8584) * ((T : ℤ) + 720 * H + 1) +
        (exceptionalCount f : ℤ) * (134320 * ((T : ℤ) + 1) + 644389400 * H)) <
      rectangleDimension 1048575 (weight f) 720 q T 8584 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 3280 720 280 8584 (T + 720 * H)) : ℤ) =
      (feeRows 3280 720 280 8584 : ℤ) * ((T : ℤ) + 720 * H + 1) := by
    rw [B6402RegularSystem.card_tests 3280 720 280 8584 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have td := (tail_debt (excTwo f).card T H hT).trans_eq (by rw [excTwo_card_eq])
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 720 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3280 720 280 8584 (T + 720 * H)) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 720 9304 T H (fun _ => 80)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 720 q T 8584 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 719 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 720 9304 T H (fun _ => 80) (fun _ => 2)) := by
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
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 720 280 8584 (T + 720 * H))) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 720 9304 T H (fun _ => 80)) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 719 q (T - mixed q f.F) 8580 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 720 q T 8584 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 719 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 720 9304 T H (fun _ => 80) (fun _ => 2)) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 720 280 8584 (T + 720 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 3280 720 280 8584 (T + 720 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 720 280 8584 (T + 720 * H)) =
          Fintype.card (B6402RegularSystem.Tests 3280 720 280 8584 (T + 720 * H)) :=
        fun j => card_tests_congr (facts j).2.2.1 _ _ _ _
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    have gc : Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 719 q (T - mixed q f.F) 8580 d.natDegree h) =
        Fintype.card (GradedSlots wY (weight f - f.WF) 719 q (T - H) 8580 d.natDegree h) :=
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
    (J := 8584) (JB := 9304) (by decide : 1 < wY) (by decide) hT (Or.inr (by decide))
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 280 f.k (primaryDepth f) (missDepth f)
    (fun _ => 280) (fun _ => 80) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => by decide) Ln (fun _ => by decide) Lb Lf num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (40 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ 2800028800 * q :=
    upper_bound_aux hq height (sc j a)
  have qw : weightedSupportDegree Q wY ≤ 12151382319 := cleaned_weight hi n3 hexc wt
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
        2 * (3000 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 27099439 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
  let cost := 4600000000000000000 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 3000 11464 (2800028800 * q) 12151382319 27099439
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

def ExtR1 (x : ℕ→ℚ) : Prop := (134592119:ℚ) + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (11040:ℚ)*x 6 + (-560:ℚ)*x 7 < 0
def ExtR2 (x : ℕ→ℚ) : Prop := (139834994:ℚ) + (-1:ℚ)*x 2 + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (11040:ℚ)*x 6 + (-560:ℚ)*x 7 < 0
def ExtQ1Lo (x : ℕ→ℚ) : Prop := (-982579823699215850898762:ℚ) + (177898585300154348:ℚ)*x 2 + (482751154800452556:ℚ)*x 4 + (241367809125138856:ℚ)*x 5 + (-192309215935519136:ℚ)*x 6 + (582159056360:ℚ)*x 7 ≤ 0
def ExtQ1Hi (x : ℕ→ℚ) : Prop := (-982569771645058403211498:ℚ) + (177898567021214546:ℚ)*x 2 + (482752056481741874:ℚ)*x 4 + (241368735608200274:ℚ)*x 5 + (-192267887665847912:ℚ)*x 6 + (1533442233680:ℚ)*x 7 ≤ 0
def ExtQ2Lo (x : ℕ→ℚ) : Prop := (-1965159646398845193155870:ℚ) + (355797170419329094:ℚ)*x 2 + (965502309109797310:ℚ)*x 4 + (482735618004732010:ℚ)*x 5 + (-384618431675400568:ℚ)*x 6 + (1164318112720:ℚ)*x 7 ≤ 0
def ExtQ2Hi (x : ℕ→ℚ) : Prop := (-1965139542290530297781342:ℚ) + (355797133861449490:ℚ)*x 2 + (965504112472375946:ℚ)*x 4 + (482737470970854846:ℚ)*x 5 + (-384535775136058120:ℚ)*x 6 + (3066884467360:ℚ)*x 7 ≤ 0
def H16ExtPF (x : ℕ→ℚ) : Prop := ExtR1 x ∨ ExtR2 x ∨ ExtQ1Lo x ∨ ExtQ1Hi x ∨ ExtQ2Lo x ∨ ExtQ2Hi x

theorem H16Ext_pf_of_not_encoded {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (hw : x 2 = wf) (h4 : x 4 = n₀) (h5 : x 5 = n₁) (h6 : x 6 = n₃) (h7 : x 7 = exc)
    (no : ¬ B6412H16Total.EncodedPass wf n₀ n₁ n₃ exc) : H16ExtPF x := by
  by_contra h; apply no; unfold H16ExtPF at h; push_neg at h
  obtain ⟨h1, h2, h3, h4', h5', h6'⟩ := h
  unfold ExtR1 at h1; unfold ExtR2 at h2; unfold ExtQ1Lo at h3; unfold ExtQ1Hi at h4'; unfold ExtQ2Lo at h5'; unfold ExtQ2Hi at h6'
  rw [h4, h5, h6, h7] at h1; rw [hw, h4, h5, h6, h7] at h2 h3 h4' h5' h6'
  have hr1 : (0 : ℚ) ≤ ((134592119 - 560 * (n₀ + n₁ + exc) + 11040 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h1]
  have hr2 : (0 : ℚ) ≤ ((139834994 - wf - 560 * (n₀ + n₁ + exc) + 11040 * n₃ : ℤ) : ℚ) := by push_cast; linarith only [h2]
  refine ⟨by exact_mod_cast hr1, by exact_mod_cast hr2, ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl | rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;> linarith only [h3, h4', h5', h6']

def CD0 (x : ℕ→ℚ) : Prop := 0 ≤ x 4
def CD1 (x : ℕ→ℚ) : Prop := 0 ≤ x 5
def CD2 (x : ℕ→ℚ) : Prop := 0 ≤ x 6
def CD3 (x : ℕ→ℚ) : Prop := 0 ≤ x 7
def CD4 (x : ℕ→ℚ) : Prop := x 7 + 3 * x 6 ≤ 75002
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
def CDP101 (x : ℕ→ℚ) : Prop := x 2 ≤ 5544499
def CDP106 (x : ℕ→ℚ) : Prop := x 2 - 2 * x 6 ≤ 5518542
def CDP701 (x : ℕ→ℚ) : Prop := 3 * x 23 ≤ x 1 + 2 * (x 4 + x 5 + x 6 + x 7 + 20971)
def CDP702 (x : ℕ→ℚ) : Prop := 3 * (1048576 + x 13 - x 11) + 18 * x 22 + 6 * x 23 ≤ 18 * x 10 + 4 * x 8 + 6 * x 18 + 60 * x 3 - 72 * x 6 + 2 * x 1 + 4 * (x 3 + x 6 + x 7)
def CDC1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 13 + x 1 - 4
def CDC2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 13 + 2 * x 12 - 2
def CDF1 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 1 - x 8 - 4
def CDF2 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ 4 * x 12 - 4
def CDF3 (x : ℕ→ℚ) : Prop := 4 * x 21 ≤ x 9 - x 8 + 2 * x 12 - 2
def CDP1 (x : ℕ→ℚ) : Prop := x 11 ≤ x 10
def CDP2 (x : ℕ→ℚ) : Prop := x 11 ≤ 2 * x 8 + 4 * x 14
def CDS1 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ x 1 / 2 - 1
def CDS2 (x : ℕ→ℚ) : Prop := x 8 + x 14 + x 20 - x 15 - x 16 ≤ (x 8 + x 1 - x 13) / 2 - x 12 / 4 - 7 / 4
def CD_R0 (x : ℕ→ℚ) : Prop := (306779319:ℚ) + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (-400:ℚ)*x 7 + (-720:ℚ)*x 23 < 0
def CD_R1 (x : ℕ→ℚ) : Prop := (306779320:ℚ) + (-1:ℚ)*x 1 + (-560:ℚ)*x 4 + (-560:ℚ)*x 5 + (-400:ℚ)*x 7 + (-719:ℚ)*x 23 < 0
def CD_Q1C0 (x : ℕ→ℚ) : Prop := (-4662467576754483447652:ℚ) + (17287255270693650:ℚ)*x 1 + (45443299830496996:ℚ)*x 4 + (22717629756845956:ℚ)*x 5 + (-20224262150245996:ℚ)*x 6 + (692168025750600:ℚ)*x 7 + (-725757712948560:ℚ)*x 23 ≤ 0
def CD_Q1C1 (x : ℕ→ℚ) : Prop := (-4662457036862868962062:ℚ) + (17287255054602600:ℚ)*x 1 + (45443304372400726:ℚ)*x 4 + (22717634582820886:ℚ)*x 5 + (-20224219163483856:ℚ)*x 6 + (692139567061600:ℚ)*x 7 + (-725759885700960:ℚ)*x 23 ≤ 0
def CD_Q1C2 (x : ℕ→ℚ) : Prop := (-4662464381284649583862:ℚ) + (17287252881850200:ℚ)*x 1 + (45443309452720726:ℚ)*x 4 + (22717639663140886:ℚ)*x 5 + (-20224219163483856:ℚ)*x 6 + (692143195861600:ℚ)*x 7 + (-725755531124160:ℚ)*x 23 ≤ 0
def CD_Q2C0 (x : ℕ→ℚ) : Prop := (-9324935151843831817690:ℚ) + (34574510535213270:ℚ)*x 1 + (90886599644764230:ℚ)*x 4 + (45435259505578470:ℚ)*x 5 + (-40448524293269028:ℚ)*x 6 + (1384336051254000:ℚ)*x 7 + (-1451515425637920:ℚ)*x 23 ≤ 0
def CD_Q2C1 (x : ℕ→ℚ) : Prop := (-9324914072060602846510:ℚ) + (34574510103031170:ℚ)*x 1 + (90886608728571690:ℚ)*x 4 + (45435269157528330:ℚ)*x 5 + (-40448438319744748:ℚ)*x 6 + (1384279133876000:ℚ)*x 7 + (-1451519771142720:ℚ)*x 23 ≤ 0
def CD_Q2C2 (x : ℕ→ℚ) : Prop := (-9324928760904164090110:ℚ) + (34574505757526370:ℚ)*x 1 + (90886618889211690:ℚ)*x 4 + (45435279318168330:ℚ)*x 5 + (-40448438319744748:ℚ)*x 6 + (1384286391476000:ℚ)*x 7 + (-1451511061989120:ℚ)*x 23 ≤ 0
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
  cdp702 : CDP702 x

def CompanionUpper (x : ℕ→ℚ) : Prop := CDC1 x ∨ CDC2 x
def FourthUpper (x : ℕ→ℚ) : Prop := CDF1 x ∨ CDF2 x ∨ CDF3 x
def PolarUpper (x : ℕ→ℚ) : Prop := CDP1 x ∨ CDP2 x
def SecondPlaneUpper (x : ℕ→ℚ) : Prop := CDS1 x ∨ CDS2 x

private theorem physical_plane6419 (x : ℕ→ℚ) (z : CrossDirectRows6418 x)
    (hc : CompanionUpper x) (hf : FourthUpper x) (hp : PolarUpper x) (hs : SecondPlaneUpper x) :
    18 * x 10 + 4 * x 8 + 6 * x 18 - 3 * (1048576 + x 13 - x 11) - 18 * x 22 ≤ 46 * x 1 - 12583035 := by
  have h8 := z.cd8
  unfold CD8 at h8
  have h9 := z.cd9
  unfold CD9 at h9
  have h10 := z.cd10
  unfold CD10 at h10
  have h11 := z.cd11
  unfold CD11 at h11
  have h12 := z.cd12
  unfold CD12 at h12
  have h13 := z.cd13
  unfold CD13 at h13
  have h14 := z.cd14
  unfold CD14 at h14
  have h15 := z.cd15
  unfold CD15 at h15
  have h16 := z.cd16
  unfold CD16 at h16
  have h17 := z.cd17
  unfold CD17 at h17
  rcases hc with hC1 | hC2 <;> rcases hf with hF1 | hF2 | hF3
  · unfold CDC1 at hC1; unfold CDF1 at hF1
    linarith only [h8, h10, h11, h13, h14, h15, h17, hC1, hF1]
  · unfold CDC1 at hC1; unfold CDF2 at hF2
    linarith only [h8, h10, h11, h13, h14, h15, h17, hC1, hF2]
  · unfold CDC1 at hC1; unfold CDF3 at hF3
    linarith only [h8, h9, h10, h11, h13, h14, h15, h17, hC1, hF3]
  · unfold CDC2 at hC2; unfold CDF1 at hF1
    linarith only [h8, h10, h11, h12, h13, h14, h15, h17, hC2, hF1]
  · rcases hp with hP1 | hP2
    · unfold CDC2 at hC2; unfold CDF2 at hF2; unfold CDP1 at hP1
      linarith only [h8, h10, h11, h13, h14, h15, h17, hC2, hF2, hP1]
    · rcases hs with hS1 | hS2
      · unfold CDC2 at hC2; unfold CDP2 at hP2; unfold CDS1 at hS1
        linarith only [h8, h11, h12, h13, h16, h17, hC2, hP2, hS1]
      · unfold CDC2 at hC2; unfold CDP2 at hP2; unfold CDS2 at hS2
        linarith only [h8, h11, h12, h13, h16, h17, hC2, hP2, hS2]
  · unfold CDC2 at hC2; unfold CDF3 at hF3
    linarith only [h8, h9, h10, h11, h12, h13, h14, h15, h17, hC2, hF3]

private theorem exclude_cross_direct_q1_6418 (x : ℕ→ℚ) (z : CrossDirectRows6418 x)
    (_fp : H16ExtPF x) (bad : CD_FailQ1 x) (hc : CompanionUpper x) (hf : FourthUpper x)
    (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  have h0 := z.cd0
  unfold CD0 at h0
  have h1 := z.cd1
  unfold CD1 at h1
  have h2 := z.cd2
  unfold CD2 at h2
  have h3 := z.cd3
  unfold CD3 at h3
  have h4 := z.cd4
  unfold CD4 at h4
  have h6 := z.cd6
  unfold CD6 at h6
  have h7 := z.cd7
  unfold CD7 at h7
  have h18 := z.cd18
  unfold CD18 at h18
  have hp100 := z.cdp100
  unfold CDP100 at hp100
  have hp101 := z.cdp101
  unfold CDP101 at hp101
  have hp701 := z.cdp701
  unfold CDP701 at hp701
  have hp702 := z.cdp702
  unfold CDP702 at hp702
  have ph := physical_plane6419 x z hc hf hp hs
  have lo : 12583035 ≤ 46*x 1 + 60*x 3 - 72*x 6 := by linarith only [ph, h18]
  have price : 12583035 + 6*x 23 ≤ 48*x 1 + 64*x 3 - 68*x 6 + 4*x 7 := by linarith only [ph, hp702]
  rcases bad with bad | bad | bad | bad | bad
  · unfold CD_R0 at bad
    linarith only [bad, h0, h1, h2, h3, h4, h6, h7, hp100, hp101, hp701, lo, price]
  · unfold CD_R1 at bad
    linarith only [bad, h0, h1, h2, h3, h4, h6, h7, hp100, hp101, hp701, lo, price]
  · unfold CD_Q1C0 at bad
    linarith only [bad, h0, h1, h2, h3, h6, lo, price]
  · unfold CD_Q1C1 at bad
    linarith only [bad, h0, h1, h2, h3, h6, lo, price]
  · unfold CD_Q1C2 at bad
    linarith only [bad, h0, h1, h2, h3, h6, lo, price]

private theorem exclude_cross_direct_q2_6418 (x : ℕ→ℚ) (z : CrossDirectRows6418 x)
    (_fp : H16ExtPF x) (bad : CD_FailQ2 x) (hc : CompanionUpper x) (hf : FourthUpper x)
    (hp : PolarUpper x) (hs : SecondPlaneUpper x) : False := by
  have h0 := z.cd0
  unfold CD0 at h0
  have h1 := z.cd1
  unfold CD1 at h1
  have h2 := z.cd2
  unfold CD2 at h2
  have h3 := z.cd3
  unfold CD3 at h3
  have h4 := z.cd4
  unfold CD4 at h4
  have h6 := z.cd6
  unfold CD6 at h6
  have h7 := z.cd7
  unfold CD7 at h7
  have h18 := z.cd18
  unfold CD18 at h18
  have hp100 := z.cdp100
  unfold CDP100 at hp100
  have hp101 := z.cdp101
  unfold CDP101 at hp101
  have hp701 := z.cdp701
  unfold CDP701 at hp701
  have hp702 := z.cdp702
  unfold CDP702 at hp702
  have ph := physical_plane6419 x z hc hf hp hs
  have lo : 12583035 ≤ 46*x 1 + 60*x 3 - 72*x 6 := by linarith only [ph, h18]
  have price : 12583035 + 6*x 23 ≤ 48*x 1 + 64*x 3 - 68*x 6 + 4*x 7 := by linarith only [ph, hp702]
  rcases bad with bad | bad | bad | bad | bad
  · unfold CD_R0 at bad
    linarith only [bad, h0, h1, h2, h3, h4, h6, h7, hp100, hp101, hp701, lo, price]
  · unfold CD_R1 at bad
    linarith only [bad, h0, h1, h2, h3, h4, h6, h7, hp100, hp101, hp701, lo, price]
  · unfold CD_Q2C0 at bad
    linarith only [bad, h0, h1, h2, h3, h6, lo, price]
  · unfold CD_Q2C1 at bad
    linarith only [bad, h0, h1, h2, h3, h6, lo, price]
  · unfold CD_Q2C2 at bad
    linarith only [bad, h0, h1, h2, h3, h6, lo, price]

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
    have hr0 : 1048575 * (8584 + 720) + 720 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8584 + 720 - 5) + 719 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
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
    have hr0 : 1048575 * (8584 + 720) + 720 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r0])
    have hr1 : 1048575 * (8584 + 720 - 5) + 719 * tau ≤ B6418CrossDirectShear.affineWeight n₀ n₁ E - (t + 5242874) := by
      unfold B6418CrossDirectShear.affineWeight; exact (Int.cast_le (R := ℚ)).mp (by push_cast; linarith only [r1])
    have hc0 : 0 < B6418CrossDirectShear.encodedCorner 2 ⟨0, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c0]
    have hc1 : 0 < B6418CrossDirectShear.encodedCorner 2 ⟨1, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c1]
    have hc2 : 0 < B6418CrossDirectShear.encodedCorner 2 ⟨2, by decide⟩ t n₀ n₁ n₃ E tau := by
      apply (Int.cast_pos (R := ℚ)).mp; dsimp only [B6418CrossDirectShear.encodedCorner]; push_cast; linarith only [c2]
    have hle := hno hr0 hr1 hc0 hc1; omega

end ProximityPrize.SubmissionBinaryLower.BandCaseBreaker6418CrossDirectCuts

